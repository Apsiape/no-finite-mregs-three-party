"""Exhaustive finite checks of protocol.py and exact numerical inequalities."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
rules = runpy.run_path(str(HERE/"protocol.py"))
if not __debug__:
    raise RuntimeError("Run without -O")


def check_bases(d):
    bases = list(rules["local_bases"](d))
    assert len(bases) == 1+d*(d-1)
    seen = set()
    for n,basis in enumerate(bases):
        assert len(basis) == d and all(len(v)==len(dict(v)) for v in basis)
        vs = [dict(v) for v in basis]
        for i,u in enumerate(vs):
            assert 1 <= len(u) <= 2 and set(u) <= set(range(d))
            if not n:
                assert u == {i:1}
            for v in vs[:i]:
                assert sum(a.conjugate()*v.get(j,0) for j,a in u.items()) == 0
        if n:
            j,k = [a for a in range(d) if vs[a] != {a:1}]
            phase = vs[j][k]
            assert vs[j] == {j:1,k:phase} and vs[k] == {j:1,k:-phase}
            seen.add((j,k,phase))
    assert seen == {(j,k,p) for j,k in combinations(range(d),2) for p in (1,1j)}


def check_split(d, route):
    labels = set(range(d))
    pairs = list(combinations(range(d), 2))
    seen = set()
    totals = Counter()
    for side, denominator in rules["outcomes"](d):
        assert side <= labels and len(side) == d//2 and side not in seen
        assert denominator == 2*comb(d-2,d//2-1)
        seen.add(side)
        for inside in (True, False):
            left = side if inside else labels-side
            amplitudes = Counter()
            for i, j in pairs:
                result = route(side, i, j, inside)
                if not ({i, j} & left and {i, j} - left):
                    assert result is None
                    continue
                if inside:
                    totals[i, j] += F(1, denominator)
                a, b, phase = result
                for u, v, sign in ((i, j, 1), (j, i, -1)):
                    if u in left:
                        amplitudes[u, v, a, b] += sign*phase
            assert amplitudes == Counter((u, v, u, v) for u in left for v in labels-left)
    assert len(seen) == comb(d, d//2)
    assert totals == Counter(pairs)


def check_axes(accept):
    # Matrix entries are Gaussian integers of magnitude at most 12.
    # Python complex arithmetic is exact on these small integers.
    axes = [((0, 1), (1, 0)), ((0, -1j), (1j, 0)), ((1, 0), (0, -1))]
    bits = list(product(range(2), repeat=2))
    for name, vec in (("Phi+", [1, 0, 0, 1]), ("Psi+", [0, 1, 1, 0])):
        for k, pauli in enumerate(axes):
            for a,b in product((-1, 1), repeat=2):
                p8 = 0
                for r,(i,j) in enumerate(bits):
                    for s,(u,v) in enumerate(bits):
                        p8 += vec[r]*vec[s]*((i == u)+a*pauli[i][u])*((j == v)+b*pauli[j][v])
                assert p8 in (0, 4) and accept(name,k,a,b) == (p8 == 4)
        for r,(i,j) in enumerate(bits):
            for s,(u,v) in enumerate(bits):
                effect = sum(((i == u)+a*p[i][u])*((j == v)+b*p[j][v])
                             for k,p in enumerate(axes) for a,b in product((-1,1),repeat=2)
                             if accept(name,k,a,b))
                assert effect == 4*((r == s) + vec[r]*vec[s])


def check_w():
    # In the basis 00, Psi+, 11 the product amplitudes are (2, 2z, z^2)/3.
    # Represent z^k as the coefficients of 1 and z for a primitive cube root z.
    powers = ((1, 0), (0, 1), (-1, -1))
    weights = (F(2, 3), F(2, 3), F(1, 3))
    for i, j in product(range(3), repeat=2):
        for component in (0, 1):
            total = sum(powers[(i-j)*m % 3][component] for m in range(3))
            value = weights[i]*weights[j]*total/3
            assert value == ((F(4, 9), F(4, 9), F(1, 9))[i]
                             if i == j and component == 0 else 0)
    # Acceptance probabilities from the effect tested in check_axes.
    def probability(overlap):
        return (1+2*overlap)/3
    assert probability(F(1, 2)) == F(2, 3)
    assert probability(F(1)) == 1
    assert probability(F(2, 3)) == F(7, 9)


def check_constants():
    assert F(27,16) < F(7,6)**14 * F(2,3)**4
    assert F(3,2)**6 > 2
    assert F(85,83)**12 < F(4,3) <= F(84,82)**12
    assert (1+F(2,83))**12 < F(4,3) <= (1+F(2,82))**12
    assert F(4,3)**5 > 4
    assert F(31,32)*F(1,5)-F(1,16) > F(1,8)
    assert F(1,63)+F(3,1023) < F(1,8)
    for d in range(3, 513):
        neg = F(-1,d)
        pos = F(1,d*(d*d-1))
        assert neg+(d*d-1)*pos == 0
        assert -neg+(d*d-1)*pos == F(2,d)
        assert F(1,d*(d+1))+2*F(1,d*d-1)/d == F(1,d*(d-1))


def unsigned(side, i, j, inside):
    item = rules["route"](side, i, j, inside)
    return None if item is None else (item[0], item[1], 1)


def wrong_y(name, axis, a, b):
    return rules["accept"](name, axis, a, -b if axis == 1 else b)


def must_reject(check, *args):
    try:
        check(*args)
    except AssertionError:
        return
    raise AssertionError("broken rule accepted")


if __name__ == "__main__":
    for d in range(1, 17):
        check_bases(d)
    for d in range(2, 15, 2):
        check_split(d, rules["route"])
    check_axes(rules["accept"])
    check_w()
    check_constants()
    must_reject(check_split, 4, unsigned)
    must_reject(check_axes, wrong_y)
    print("All finite rules passed. Missing phase and reversed Y sign rejected.")
