#!/usr/bin/env python3
"""Rational certificate for the stretch on S^3 at amplitude = width = 1/8.

Run with python3 certify.py. No imported numerical values and no grid search.
See Proof.md for the geometric reduction. All interval endpoints are strict.
"""
from fractions import Fraction as Q
from math import comb
import json


def require(statement):
    if not statement:
        raise ArithmeticError("certificate failed")


def atan_bounds(x):
    # Alternating series for positive x < 1. Odd last index is a lower bound.
    require(0 < x < 1)
    partial = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(20))
    return partial, partial + x**41 / 41


def pi_bounds():
    # Machin identity, tan(4 atan(1/5) - atan(1/239)) = 1 in the first quadrant.
    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    lo, hi = 16*a-4*d, 16*b-4*c
    scale = 10**23
    return Q(int(lo*scale), scale), Q(int(hi*scale)+1, scale)


def sin_bounds(degrees):
    lo, hi = pi_bounds()
    a, b = Q(degrees)*lo/180, Q(degrees)*hi/180
    require(0 < a < b < 1)
    # Monotone sine on this interval, then alternating Taylor bounds.
    def lower(t):
        return t - t**3/6 + t**5/120 - t**7/5040
    return lower(a), lower(b) + b**9/362880


# Polynomials are power series in increasing order, with rational coefficients.
def add(*ps):
    n = max(map(len, ps))
    return [sum((p[i] for p in ps if i < len(p)), Q(0)) for i in range(n)]


def scale(c, p):
    return [c*v for v in p]


def mul(*ps):
    out = [Q(1)]
    for p in ps:
        tmp = [Q(0)] * (len(out)+len(p)-1)
        for j, a in enumerate(out):
            for i, b in enumerate(p):
                tmp[i+j] += a*b
        out = tmp
    return out


def at(p, x):
    t = Q(0)
    for a in reversed(p):
        t = t*x+a
    return t


def comparison(k):
    x, y = [0, 1], [0, 4, -4]
    def affine(m, w):
        return add([1], scale(m, w))
    p = mul(affine(72, x), affine(64, y))
    q = mul(affine(72, y), affine(64, x))
    a, b = add(p, q), add(p, scale(-1, q))
    return add(scale(4*k, mul(add(y, [-k]), a, a)), scale(-1, mul(y, y, b, b)))


def bernstein(p, left, right):
    # Substitute x = left + (right-left)t, then convert powers to Bernstein form.
    n = len(p)-1
    coeffs = [sum(p[j]*comb(j, i)*left**(j-i) for j in range(i, n+1))
              * (right-left)**i for i in range(n+1)]
    return [sum(coeffs[i]*Q(comb(k, i), comb(n, i)) for i in range(k+1))
            for k in range(n+1)]


def positive(coeffs, depth=0):
    # Every Bernstein basis polynomial is nonnegative, and the basis sums to one.
    if min(coeffs) > 0:
        return 1, depth
    require(depth < 80 and min(coeffs[0], coeffs[-1]) > 0)
    # Exact de Casteljau subdivision at t = 1/2.
    left, right = [], []
    while coeffs:
        left.append(coeffs[0])
        right.append(coeffs[-1])
        coeffs = [(a+b)/2 for a, b in zip(coeffs, coeffs[1:])]
    a, d = positive(left, depth+1)
    b, e = positive(right[::-1], depth+1)
    return a+b, max(d, e)


def main():
    lo, hi = map(Q, ("0.252505299942", "0.252505299943"))
    rlo, rhi = map(Q, ("3.323357673986", "3.323357673987"))
    require(sin_bounds(rlo)[1] < Q(4, 69) < sin_bounds(rhi)[0])
    # Lower certificate for the actual maximum via a concrete latitude.
    x0 = Q("0.023518255")
    k_hi = sin_bounds(lo/2)[1]**2
    require(4*x0*(1-x0) > 2*k_hi)
    require(at(comparison(k_hi), x0) < 0)
    # Upper certificate covers every x. The omitted endpoints satisfy y/2 < k.
    edge = Q(2, 10**6)
    k_lo = sin_bounds(hi/2)[0]**2
    require(2*edge < k_lo)
    poly = comparison(k_lo)
    coeff = bernstein(poly, edge, 1-edge)
    require(coeff[0] == at(poly, edge) and coeff[-1] == at(poly, 1-edge))
    leaves, depth = positive(coeff)
    require(Q("13.16153")*hi < rlo)
    require(Q("13.16154")*lo > rhi)
    def fixed(q):
        a, b = divmod(q*10**12, 1)
        require(b == 0)
        return '0.'+str(a).zfill(12) if a < 10**12 else str(a//10**12)+'.'+str(a%10**12).zfill(12)
    print(json.dumps({
        "case": "S^3, stretch amplitude and width both 1/8",
        "open_interval_doubling_error_degrees": [fixed(lo), fixed(hi)],
        "open_interval_best_rigid_error_degrees": [fixed(rlo), fixed(rhi)],
        "open_interval_ratio": ["13.16153", "13.16154"],
        "witness_r_squared": str(x0),
        "uniform_certificate": {"type": "rational Bernstein subdivision",
                                 "degree": len(poly)-1, "leaves": leaves, "maximum_depth": depth,
                                 "endpoint_strip_width": str(edge)}
    }, indent=2))


if __name__ == "__main__":
    main()
