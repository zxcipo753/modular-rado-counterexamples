"""Check the four-point identity and coordinate separation over small prime squares."""
from itertools import combinations
from math import gcd


def check_prime(p):
    powers = []
    value = 1
    while value < p:
        powers.append(value)
        value *= 2
    modulus = p * p
    row = (1, 1, -1-p)
    assert all(gcd(v, modulus) == 1 for v in row)
    assert all(sum(s) % modulus for k in range(1, 4) for s in combinations(row, k))

    def face(a, b, c, e):
        return c-b + p*(e-a)

    count = 0
    for a, b, m, c, e in combinations(powers, 5):
        x, y, z = face(a,b,m,c), face(b,m,c,e), face(a,b,c,e)
        assert x + y - (1+p)*z == -(p*p)*(e-a)
        assert 0 < x % p < y % p < z % p
        assert all(gcd(w, modulus) == 1 for w in (x,y,z))
        count += 1
    return count


if __name__ == "__main__":
    primes = (37, 67, 127, 257, 521, 1031)
    count = sum(check_prime(p) for p in primes)
    print(f"{count} ordered five-element subsets checked over {len(primes)} prime squares")
