"""Independent checks of the all-unit row, including the exceptional shifts in the lift."""
from itertools import combinations
from math import gcd
from random import Random


def row(q):
    return (1+4*q, -1-3*q, 1, -1-2*q)


def eligible(q, dyadic, x):
    return x % (q//2 if dyadic else q) != 0


def lift(q, x, y, z, e, f):
    n = q*q
    return tuple(t % n for t in (x+q*e, x+q*f, y+q*f, z+q*e))


def check_coefficients():
    for q in range(8, 512):
        a = row(q)
        n = q*q
        assert len({v % n for v in a}) == 4 and all(gcd(v, n) == 1 for v in a)
        sums = [sum(subset) for k in range(1, 5) for subset in combinations(a, k)]
        assert all(s % n for s in sums)
        if q & (q-1) == 0:
            assert max(abs(s) & -abs(s) for s in sums) == 2*q
    print("504 moduli: unit coefficients, distinct residues and all 15 subsums checked")


def check_shifts():
    # Enumerate all eligible triples modulo 64, including the case of three equal low digits.
    q, n = 8, 64
    a = row(q)
    triples = evaluations = 0
    for x in range(n):
        for z in range(n):
            y = ((1+2*q)*z - q*x) % n
            if len({x,y,z}) != 3 or not all(eligible(q, True, u) for u in (x,y,z)):
                continue
            triples += 1
            for e in range(q):
                bad = 0
                for f in range(q):
                    v = lift(q,x,y,z,e,f)
                    bad += len(set(v)) < 4
                    assert sum(b*t for b,t in zip(a,v)) % n == 0
                    assert all(eligible(q,True,t) for t in v)
                    evaluations += 1
                assert bad <= 4
    print(f"{triples} ordered ternary solutions modulo 64; {evaluations} shifts exhaustively checked")


def check_words():
    # Plant equal words in an otherwise free colouring, including overlapping word positions.
    rng = Random(20261203)
    trials = 0
    for q, dyadic in ((11,False),(13,False),(16,True),(17,False),(32,True),(37,False)):
        n = q*q
        a = row(q)
        for R in range(1,min(q//5,4)+1):
            L = 5*R
            for _ in range(100):
                while True:
                    x, z = rng.randrange(n), rng.randrange(n)
                    y = ((1+2*q)*z - q*x) % n
                    if len({x,y,z}) == 3 and all(eligible(q,dyadic,u) for u in (x,y,z)):
                        break
                parent = list(range(n))

                def root(i):
                    while i != parent[i]:
                        parent[i] = parent[parent[i]]
                        i = parent[i]
                    return i

                for j in range(L):
                    pos = [(u+q*j) % n for u in (x,y,z)]
                    for t in pos[1:]:
                        parent[root(t)] = root(pos[0])
                raw = [rng.randrange(R) for _ in range(n)]
                color = [raw[root(i)] for i in range(n)]
                word = [color[(x+q*j) % n] for j in range(L)]
                assert all([color[(v+q*j) % n] for j in range(L)] == word for v in (y,z))
                common = max(range(R), key=word.count)
                positions = [j for j in range(L) if word[j] == common]
                assert len(positions) >= 5
                for e in positions:
                    choices = [lift(q,x,y,z,e,f) for f in positions]
                    assert all(len({color[t] for t in v}) == 1 for v in choices)
                    good = [v for v in choices if len(set(v)) == 4]
                    assert len(good) >= len(positions)-4
                    assert all(sum(b*t for b,t in zip(a,v)) % n == 0 for v in good)
                trials += 1
    print(f"{trials} planted colour-word trials checked with 1–4 colours, including wraparound")


if __name__ == '__main__':
    check_coefficients()
    check_shifts()
    check_words()
