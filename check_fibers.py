"""Check the finite digit reductions and two small injective three-color certificates.

Run with Python 3.10+. Replaying existing certificates uses the supplied DRAT checker.
The optional --generate mode also requires python-sat. The fibre lemma is proved in the paper.
"""
import argparse
import cmath
import gzip
import math
import random
import subprocess
import tempfile
from itertools import combinations, product
from pathlib import Path


HERE = Path(__file__).resolve().parent


def nonempty_sums(row):
    return [sum(entries) for length in range(1, len(row) + 1)
            for entries in combinations(row, length)]


def order_at(x, prime):
    assert x != 0
    e = 0
    while x % prime == 0:
        x //= prime
        e += 1
    return e


def check_fourier():
    rng = random.Random(20261203)
    comparisons = 0
    for q in (3, 4, 5, 7, 8, 11, 16):
        chars = [[cmath.exp(2j * math.pi * k * x / q) for x in range(q)] for k in range(q)]
        for _ in range(25):
            A = {s for s in range(q) if rng.randrange(2)}
            B = {s for s in range(q) if rng.randrange(2)}
            ah = [sum(ch[x].conjugate() for x in A) / q for ch in chars]
            bh = [sum(ch[x].conjugate() for x in B) / q for ch in chars]
            base = sum((u-v) % q in A for u in B for v in B) / q**2
            for z in range(q):
                direct = sum((z+u-v) % q in A for u in B for v in B) / q**2
                transformed = sum(a * ch[z] * abs(b)**2 for a, b, ch in zip(ah, bh, chars))
                mu = len(B)/q
                shift_bound = mu * max(abs(a * (ch[z]-1)) for a, ch in zip(ah, chars))
                assert abs(transformed - direct) < 1e-10
                assert abs(base - direct) <= shift_bound + 1e-10
                comparisons += 1
    print(f'{comparisons} finite Fourier identities and shift bounds checked')


def ternary_supports(q, exceptional):
    modulus = q*q
    vertices = [x for x in range(modulus) if x % q not in exceptional]
    ix = {x: i for i, x in enumerate(vertices)}
    direct = set()
    via_digits = set()
    for x, z in product(vertices, repeat=2):
        y = ((1 + 2*q)*z - q*x) % modulus
        if y in ix and len({x, y, z}) == 3:
            direct.add(tuple(sorted(ix[n] for n in (x, y, z))))
    for t in range(q):
        if t in exceptional:
            continue
        for u, v in product(range(q), repeat=2):
            s = (2*t + u-v) % q
            if s in exceptional or u == v:
                continue
            z, y = t+q*u, t+q*v
            for b in range(q):
                x = s+q*b
                if x != z and x != y:
                    via_digits.add(tuple(sorted(ix[n] for n in (x, y, z))))
    assert direct == via_digits
    return vertices, sorted(direct)


def check_examples():
    for m in range(2, 13):
        q = 2**m
        row = (q, 1, -1-2*q)
        depth = max(order_at(s, 2) for s in nonempty_sums(row))
        assert depth == m+1 and 2**(2*m-depth) == q//2
    for p in (3, 5, 7, 11, 13, 17, 19):
        assert all(s % (p*p) for s in nonempty_sums((p, 1, -1-2*p)))
    for q, E in ((3, {0}), (4, {0, 2}), (5, {0}), (7, {0}), (8, {0, 4})):
        vertices, edges = ternary_supports(q, E)
        print(f'q={q}, eligible vertices={len(vertices)}, injective supports={len(edges)}')


def check_pressure_family():
    rng = random.Random(72)
    trials = 0
    for H in (2, 3, 4, 8):
        c = 4*H**2 + 3
        B = H*(c+1)
        L = math.lcm(*range(1, B+1))**H
        row = (L, c*L, -L-1, 1-(c+1)*L)
        sums = nonempty_sums(row)
        prime = next(n for n in range(c+3, B+1)
                     if all(n % d for d in range(2, math.isqrt(n)+1)))
        for p in (2, prime):
            h = order_at(L, p)
            q = p**h
            M = L//q
            K, J = M*(c+1), M*(c+2)
            if p == 2:
                alpha = order_at(c+1, 2)
                assert max(order_at(s, 2) for s in sums) == h+alpha
                assert math.gcd(K, q) == 2**alpha <= 8
                forbidden_divisor = q//(2**alpha)
            else:
                assert math.gcd(K, q) == 1 and all(s % (q*q) for s in sums)
                forbidden_divisor = p
            for _ in range(60):
                def low_digit():
                    while True:
                        d = rng.randrange(q)
                        if d % forbidden_divisor:
                            return d
                s, t = low_digit(), low_digit()
                while (K*s-J*t) % q == 0:
                    t = low_digit()
                v = rng.randrange(q)
                u = (v + K*s - J*t) % q
                disallowed = {u, v} if s == t else set()
                b1 = rng.randrange(q)
                while b1 in disallowed:
                    b1 = rng.randrange(q)
                b2 = rng.randrange(q)
                while b2 == b1 or b2 in disallowed:
                    b2 = rng.randrange(q)
                x1, x2 = s + q*b1, s + q*b2
                z, w = t+q*u, t+q*v
                assert len({x1, x2, z, w}) == 4
                assert all(x % forbidden_divisor for x in (x1, x2, z, w))
                assert sum(a*x for a, x in zip(row, (x1, x2, z, w))) % (q*q) == 0
                # Off by one high digit must fail, independently of any integer wrap.
                assert (L*x1+c*L*x2-(L+1)*(t+q*((u+1) % q))+(1-(c+1)*L)*w) % (q*q)
                trials += 1
    print(f'{trials} square-modulus four-coordinate constructions and perturbed controls checked')


def check_intersections():
    q = 7
    C, B1, B2 = {0, 1, 4, 6}, {2, 3, 6}, {0, 1, 2, 4}
    total = 0
    for x, y in product(range(q), repeat=2):
        D = C & {(x+b) % q for b in B1} & {(y+b) % q for b in B2}
        total += len(D)
    assert total == len(C)*len(B1)*len(B2)
    print('Independent translation averaging checked exactly')


def dimacs(q, E):
    vertices, edges = ternary_supports(q, E)
    k = 3
    fml = [[k*i+j+1 for j in range(k)] for i in range(len(vertices))]
    for e in edges:
        for j in range(k):
            fml.append([-(k*i+j+1) for i in e])
    return k*len(vertices), fml


def check_certificates(checker, generate):
    for q, E in ((5, {0}), (8, {0, 4})):
        nvars, formula = dimacs(q, E)
        certificate = HERE / f'grid-q{q}-three-colors.drat.gz'
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            cnf, derivation = tmp/'input.cnf', tmp/'refutation.drat'
            with cnf.open('w') as f:
                f.write(f'p cnf {nvars} {len(formula)}\n')
                for clause in formula:
                    f.write(' '.join(map(str, clause))+' 0\n')
            if generate:
                from pysat.solvers import Solver
                with Solver(name='g4', bootstrap_with=formula, with_proof=True) as solver:
                    assert solver.solve() is False
                    proof = ('\n'.join(solver.get_proof())+'\n').encode()
                derivation.write_bytes(proof)
            else:
                derivation.write_bytes(gzip.decompress(certificate.read_bytes()))
            checked = subprocess.run([checker, str(cnf), str(derivation)],
                                     capture_output=True, text=True)
            assert checked.returncode == 0 and 's VERIFIED' in checked.stdout, checked.stdout[-500:]
            if generate:
                certificate.write_bytes(gzip.compress(derivation.read_bytes(), mtime=0))
            print(f'q={q}, variables={nvars}, clauses={len(formula)}, DRAT VERIFIED')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--checker', help='Path to drat-trim for replay of the small cases')
    parser.add_argument('--generate', action='store_true', help='Recreate and verify both proofs')
    args = parser.parse_args()
    if args.generate and not args.checker:
        parser.error('--generate requires --checker')
    check_fourier()
    check_intersections()
    check_examples()
    check_pressure_family()
    if args.checker:
        check_certificates(args.checker, args.generate)
