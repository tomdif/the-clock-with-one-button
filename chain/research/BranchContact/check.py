"""Independent finite checks of the certificate and the translation algebra.

Only the implications of the proven bounds are evaluated. The code never
returns a made-up value of a Gaussian three-input price.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod

if not __debug__:
    raise SystemExit("Run Python without -O.")


def primes_through(m):
    return [p for p in range(2, m + 1) if all(p % q for q in range(2, p))]


def order(n, p):
    assert n > 0 and p > 1
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def certificate(n, p, k):
    # An independent test using divisibility, without order().
    return n % (p**k) == 0 and n % (p**(k + 1)) != 0


def scalar_trials():
    count = 0
    for x, y, z, k, v in product(range(-3, 4), range(-3, 4), range(-3, 4),
                                  range(-4, 5), range(6)):
        # Original labels. The last determinant has valuation v.
        a, b, c = max(x+k, y+k), max(z, y+k-v), max(z, x+k-v)
        d = max(z, x+k-v, y+k-v)
        e = max(x+k+z, y+k+z, x+y+2*k-v)
        assert a+b+c-d-e == 0
        count += 1
    print(f"Scalar comparisons: {count}")


def bounds():
    s = Q(1, 20)
    hi, lo, t = 26*s/125, 2*s*s, Q(77, 10000)
    for signs in product((-1, 1), repeat=5):
        a, b, c, d, e = signs
        err = Q(a+b+c-d-e, 2000)
        assert lo + err < t < hi + err
    print("All 32 error corners pass. Miss ceiling 0.0075, threshold 0.0077, hit floor 0.0079.")


def finite():
    primes = primes_through(128)
    tested, links = 0, 0
    for a, b in product(range(-64, 65), repeat=2):
        if a == b:
            continue
        n = abs(b-a)
        depths = []
        for p in primes:
            k = order(n, p)
            assert [j for j in range(8) if certificate(n, p, j)] == [k]
            assert gcd(n, p**(k+1)) == p**k
            depths.append(k)
            tested += 1
        assert prod(p**j for p, j in zip(primes, depths)) == n
        linked = all(j == 0 for j in depths)
        assert linked == (n == 1)
        links += int(linked)
    assert links == 256
    print(f"Ordered pairs of unequal slopes: {129*128}, prime profiles: {tested}, directed neighbors: {links}")
    counts = []
    for q in [2, 3, 5, 7]:
        count = sum(all(certificate(b-a, p, 0) for p in primes_through(q))
                    for a in range(10) for b in range(a+1, 10))
        counts.append(count)
    assert counts == [25, 17, 12, 9]
    print(f"Links on the ten-point board after each additional prime: {counts}")


if __name__ == "__main__":
    bounds()
    scalar_trials()
    finite()
