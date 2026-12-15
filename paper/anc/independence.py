"""Certified samples of the profile, determinant and endpoint bounds.

All intervals are closed. Function values and natural logs are stored as
integer bounds in units of 1/S. Determinants keep all products unrounded.
"""
from fractions import Fraction as Q
from math import gcd

BITS = 384
S = 1 << BITS
TERMS = 132


def ceildiv(n, m):
    return -((-n)//m)


def mul(a, b):
    candidates = [x*y for x in a for y in b]
    return min(candidates), max(candidates)


def neg(a):
    return -a[1], -a[0]


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(n, pair):
    return mul((n, n), pair)


def log_unit(n, m):
    """Enclose S*ln(n/m) for 1 <= n/m <= 2 by the atanh series."""
    assert 0 < m <= n <= 2*m
    z = S*(n-m)
    lo, hi = z//(n+m), ceildiv(z, n+m)
    square_lo, square_hi = lo*lo//S, ceildiv(hi*hi, S)
    total_lo = total_hi = 0
    for j in range(1, 2*TERMS, 2):
        total_lo += (2*lo)//j
        total_hi += ceildiv(2*hi, j)
        lo, hi = lo*square_lo//S, ceildiv(hi*square_hi, S)
    # z_unscaled <= 1/3. Remaining sum <= 2*(1/3)^(2T+1)/(1-1/9).
    assert 3*S < 3**(2*TERMS+1)
    return total_lo, total_hi+1


LN2 = log_unit(2, 1)


def log_ratio(n, m):
    """Natural log with exact range reduction, in units 1/S."""
    assert n > 0 and m > 0
    if n < m:
        return neg(log_ratio(m, n))
    k = max(0, n.bit_length()-m.bit_length()-1)
    while n >= m << (k+1):
        k += 1
    return plus(scale(k, LN2), log_unit(n, m << k))


def root(j, h, a, b):
    """d=j/h, p=1+a/b, r=x^b. Return consecutive grid points bracketing x."""
    def sign(u):
        return h*(u**b*S**a+u**a*S**b)-j*(S**(a+b)+u**(a+b))
    lo, hi = 0, S
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sign(mid) <= 0:
            lo = mid
        else:
            hi = mid
    assert sign(lo) <= 0 < sign(hi)
    return lo, hi


def profile(j, h, a, b):
    assert 0 < j < h and 0 < a < b
    g = gcd(a, b)
    a, b = a//g, b//g
    lo, hi = root(j, h, a, b)

    def term(power, sign):
        # Log of 1 +/- x^power. Sort endpoints before applying log.
        m = S**power
        left, right = sorted((m+sign*lo**power, m+sign*hi**power))
        return log_ratio(left, m)[0], log_ratio(right, m)[1]

    # h(a+b) * (A-1) * ln 2.
    numerator = plus(scale(2*b*h, term(a+b, 1)),
                     plus(scale(-(h+j)*(a+b), term(b, 1)),
                          scale(-(h-j)*(a+b), term(b, -1))))
    denom = scale(h*(a+b), LN2)
    ratios = [Q(S*x, y) for x in numerator for y in denom]
    return S+min(ratios).__floor__(), S+max(ratios).__ceil__()


def determinant(matrix):
    """Laplace expansion along the last row for every subset of columns."""
    n = len(matrix)
    minors = {0: (1, 1)}
    for mask in range(1, 1 << n):
        row = mask.bit_count()-1
        result, sign = (0, 0), 1
        for col in reversed(range(n)):
            bit = 1 << col
            if mask & bit:
                term = mul(matrix[row][col], minors[mask ^ bit])
                result = plus(result, term if sign == 1 else neg(term))
                sign = -sign
        minors[mask] = result
    return minors[(1 << n)-1]


def det_checks():
    assert determinant([[(1, 1), (2, 2)], [(3, 3), (4, 4)]]) == (-2, -2)
    for k in range(1, 9):
        h = k+2
        matrix = [[profile(j, h, i, h) for j in range(1, h)]
                  for i in range(1, h)]
        lo, hi = determinant(matrix)
        assert lo > 0 or hi < 0
        bits = min(abs(lo), abs(hi)).bit_length()-1-BITS*(k+1)
        print(f"k={k}: sign {'+' if lo > 0 else '-'}, |det| >= 2^({bits})")
        # A repeated row must no longer give a nonsingularity certificate.
        matrix[-1] = matrix[0]
        lo, hi = determinant(matrix)
        assert lo <= 0 <= hi


def endpoint_checks():
    for j in (1, 2, 4):
        d = Q(j, 5)
        for b in (2, 5, 10, 20, 40, 64):
            lo, hi = profile(j, 5, 1, b)
            assert hi < S
            left, right = mul((S-hi, S-lo), LN2)
            xi = d**b
            integral = d*xi/(b+1)
            lower = integral-xi**2/(2*(1-xi**2))
            upper = integral/(1-xi**2)
            assert lower <= Q(left, 2*S*S) <= Q(right, 2*S*S) <= upper
    print("18 endpoint enclosures passed. All repeated-row controls contained zero.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    det_checks()
    endpoint_checks()
