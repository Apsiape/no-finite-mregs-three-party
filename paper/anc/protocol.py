"""Local measurement rules. Labels start at 0. All amplitudes use a common scale."""
from itertools import combinations
from math import comb

# Signs of XX, YY and ZZ respectively. Pick the same uniform axis at both sites.
SIGNS = {"Phi+": (1, -1, 1), "Psi+": (1, 1, -1)}


def accept(bell, axis, a, b):
    return a * b == SIGNS[bell][axis]


def local_bases(d):
    """Uniform basis choice for local tomography. Normalize each sparse vector.

    A basis consists of d tuples of (label, amplitude) pairs. Keep the basis
    index and the vector index as the classical outcome.
    """
    if d < 1:
        raise ValueError("positive dimension required")
    standard = [((j, 1),) for j in range(d)]
    yield standard
    for j,k in combinations(range(d), 2):
        for phase in (1, 1j):
            vectors = standard.copy()
            vectors[j] = ((j, 1), (k, phase))
            vectors[k] = ((j, 1), (k, -phase))
            yield vectors


def outcomes(d):
    """Balanced subsets. Each surviving coefficient is divided by sqrt(denominator)."""
    if d < 2 or d % 2:
        raise ValueError("positive even dimension required")
    denominator = 2 * comb(d-2, d//2-1)
    for side in combinations(range(d), d//2):
        yield frozenset(side), denominator


def route(side, i, j, inside):
    """C's conditional isometry after A announces membership. Input i < j.

    Return None on a zero Kraus coefficient and (A label, B label, phase)
    otherwise. The phase multiplies the coefficient of the surviving term.
    """
    if (i in side) == (j in side):
        return None
    if (i in side) == inside:
        return i, j, 1
    return j, i, -1
