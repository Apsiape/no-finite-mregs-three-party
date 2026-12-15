"""Partial transpose eigenvalues and balanced crossing counts over the rationals."""
from math import comb
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter


def check():
    # Antisymmetric state. Eigenvalues of partial transposes on Phi, Phi-perp.
    for d in [2, 3, 4, 8, 16, 64, 256, 1024]:
        a = [Q(-1, d), Q(1, d*(d-1))]
        b = [Q(1, d), Q(1, d*(d+1))]
        assert all(abs(x) <= Q(d+1,d-1)*y for x, y in zip(a,b))
        assert a[0]+(d*d-1)*a[1] == b[0]+(d*d-1)*b[1] == 1
    for d in [2, 4, 8, 12]:
        count = Counter()
        for block in combinations(range(d),d//2):
            sides = set(block)
            for i, j in combinations(range(d),2):
                count[i,j] += (i in sides) != (j in sides)
        assert set(count.values()) == {2*comb(d-2,d//2-1)}

if __name__ == "__main__":
    check()
    print("Eigenvalue and crossing checks passed.")
