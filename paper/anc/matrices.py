"""Rational tests of the witness, swap compression and oriented amplitudes."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def psd_rank(matrix):
    # Rational Schur complements, skipping only identically zero rows.
    m = [list(map(Fraction,row)) for row in matrix]
    size = len(m)
    assert all(m[i][j] == m[j][i] for i in range(size) for j in range(size))
    rank = 0
    for i,row in enumerate(m):
        assert row[i] >= 0
        if not row[i]:
            assert not any(row[i:])
            continue
        rank += 1
        for j in range(i+1, size):
            if m[j][i]:
                factor = m[j][i]/row[i]
                for k in range(i, size):
                    m[j][k] -= factor*row[k]
    return rank


def antisymmetric(d):
    # Build each state from actual vectors, then transpose B indices.
    space = list(product(range(d), repeat=2))
    a = Counter()
    b = Counter()
    for i,j in combinations(range(d),2):
        for x,y in product([(i,j),(j,i)], repeat=2):
            a[x,y] += 1 if x == y else -1
            b[x,y] += 1
    for i in range(d):
        b[(i,i),(i,i)] += 2
    assert sum(a[x,x] for x in space) == d*(d-1)
    assert sum(b[x,x] for x in space) == d*(d+1)
    def matrix(weight_b, weight_a):
        return [[weight_b*b[(i,l),(k,j)] + weight_a*a[(i,l),(k,j)]
                 for k,l in space] for i,j in space]
    # Multiply sigma_+^Gamma +/- (d-1)/(d+1) alpha^Gamma by d(d+1).
    assert psd_rank(matrix(1, 1)) == d*d
    assert psd_rank(matrix(1, -1)) == 1
    # R = (1+1/d) sigma_+ + alpha/d. Multiply R^Gamma +/- alpha^Gamma
    # by d^2(d-1), obtaining (d-1) b^Gamma + (1 +/- d) a^Gamma.
    assert psd_rank(matrix(d-1, 1+d)) == d*d-1
    assert psd_rank(matrix(d-1, 1-d)) == 1


def check_swap_identity():
    # Exact group-algebra check on the four slots (A,B,A',B').
    # The unnormalized two-pair and four-slot antisymmetrizers are p and alt.
    def parity(u):
        return (-1)**sum(u[i] > u[j] for i,j in combinations(range(4),2))

    def mul(x,y):
        z = Counter()
        for u,v in product(x,y):
            z[tuple(u[i] for i in v)] += x[u]*y[v]
        return z

    alt = {u:parity(u) for u in permutations(range(4))}
    p = {u:alt[u] for u in alt if set(u[:2]) == {0,1}}
    flip_a = {(2,1,0,3):1}
    flip_pair = {(2,3,0,1):1}
    compressed = mul(mul(p,flip_a),p)
    swapped = mul(flip_pair,p)
    # 4 P F_A P = P + F_pair P - 6 Alt_4, with P=p/4 and Alt_4=alt/24.
    assert all(compressed[u] == p.get(u,0)+swapped[u]-alt[u] for u in alt)


def partition_protocol(d):
    # Check the two orientations and the corrected amplitudes on every branch.
    pairs = list(combinations(range(d),2))
    hits = Counter()
    for subset in combinations(range(d),d//2):
        side = set(subset)
        for first in (side, set(range(d))-side):
            terms = Counter()
            for i,j in pairs:
                if (i in side) == (j in side):
                    continue
                hits[i,j] += 1
                u,v = (i,j) if i in first else (j,i)
                phase = 1 if u < v else -1
                for x,y,amp in ((i,j,1),(j,i,-1)):
                    if x in first:
                        terms[x,y,u,v] += amp*phase
            assert terms == Counter((i,j,i,j) for i in first
                                    for j in set(range(d))-first)
    # Twice the number of crossing subsets because both orientations counted.
    assert min(hits.values()) == max(hits.values()) == 4*comb(d-2,d//2-1)



if __name__ == "__main__":
    for d in range(2, 10):
        antisymmetric(d)
    check_swap_identity()
    for d in range(4, 11, 2):
        partition_protocol(d)
    print("Partial transposes, 24 permutations and oriented amplitudes passed.")
