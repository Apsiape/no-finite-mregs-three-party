"""Algebra behind the exact increment. Only integer polynomials and fractions."""
from fractions import Fraction as Q
from itertools import product


class Poly:
    """Sparse integer polynomial in r and v, with v standing for r**(p-1)."""

    def __init__(self, terms):
        self.terms = {m: c for m, c in terms.items() if c}

    @staticmethod
    def lift(n):
        return n if isinstance(n, Poly) else Poly({(0, 0): n})

    def __add__(self, other):
        t = self.terms.copy()
        for m, c in self.lift(other).terms.items():
            t[m] = t.get(m, 0) + c
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        t = {}
        for (i, j), c in self.terms.items():
            for (k, l), d in self.lift(other).terms.items():
                m = (i+k, j+l)
                t[m] = t.get(m, 0) + c*d
        return Poly(t)

    __rmul__ = __mul__

    def __eq__(self, other):
        return self.terms == self.lift(other).terms


def scalar(off_sign):
    r = Poly({(1, 0): 1})
    v = Poly({(0, 1): 1})
    # H times (1-r^2)/c_p, so entries are polynomials.
    den = 1-r*r
    a, b = 1-r*v, off_sign*(v-r)
    for sign in (-1, 1):
        # tau*y=lambda, with the powers of 1+r*v cancelled.
        assert (1+sign*r)*(1+sign*v) == 1+r*v+sign*(r+v)
        # Eigenvalues of the scaled H and the swapped-vector mixture.
        assert a+sign*b == (1-sign*r)*(1+sign*v)
        assert 1+r*r+sign*2*r == (1+sign*r)*(1+sign*r)
    # H (1,r) = c_p (1,v), derivative zero, L_p(r)=1.
    assert a+b*r == den and b+a*r == v*den
    assert b*(1-r*v) == a*(v-r)
    assert a*(1+r*r)+2*b*r == den*(1+r*v)
    # Cleared numerator of L_p'(s), with free s and v=s**(p-1).
    # It is linear in the two entries of H. Test both coefficients
    # independently of the stationary-point relations above.
    s = r
    for diag, off in ((1, 0), (0, 1)):
        assert ((diag*s+off)*(1+s*v)-v*(diag*(1+s*s)+2*off*s)
                == off*(1-s*v)-diag*(v-s))
    # Cross entropy derivative, after multiplying by the denominator.
    for d in (0, 1):  # affine in d
        assert v*den-(d-r)*(1+r*v) == r+v-d*(1+r*v)


def gram():
    # Reuse the indeterminates as sqrt(y_+) and sqrt(y_-).
    u, v = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    twice_R = ((u+v, u-v), (u-v, u+v))
    for i, j in product(range(2), repeat=2):
        lhs = sum(row[i]*row[j] for row in twice_R)
        rhs = 2*(u*u+(-1)**(i+j)*v*v)
        assert lhs == rhs


def family():
    # Formal amplitudes sqrt((1+d)/2) and sqrt((1-d)/2). Omit 1/sqrt(2).
    u, v = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    x = {(a, a, c): (u if c == 0 else (-1)**a*v)
         for a, c in product(range(2), repeat=2)}
    rohrlich = {(a, b, b): (-1)**(a*b)*(u, v)[a]
                for a, b in product(range(2), repeat=2)}
    for a, b, c in product(range(2), repeat=3):
        assert x.get((c, b, a), 0) == rohrlich.get((a, b, c), 0)
    # At r=1, tau_+^3 = 2^3/2^4 for p=3/2.
    p = Q(3, 2)
    tau_plus_cubed = Q(4, 2)**3 / 2**int(3*2/p)
    assert tau_plus_cubed == Q(1, 2)
    ab = Q(1, 3)  # -log2(tau_+)
    assert ab + 1 + 1 == 1 + 2/p == Q(7, 3)


def example():
    r, v = Q(1, 4), Q(1, 2)
    assert v*v == r and (r+v)/(1+r*v) == Q(2, 3)
    # Exponentiate 3(A-1), eliminating logarithms.
    assert (1+r*v)**4/((1+r)**5*(1-r)) == Q(3**7, 5**5)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    scalar(1)
    gram()
    family()
    example()
    try:
        scalar(-1)
    except AssertionError:
        print("Reversed off-diagonal sign rejected.")
    else:
        raise AssertionError("broken sign was accepted")
    print("Both Bell signs, stationary identities and all four Gram entries passed.")
    print("p=3/2, d=2/3: 2^(3(A-1)) = 2187/3125.")
    print("All eight swapped amplitudes matched. At p=3/2 the Bell sum is 7/3.")
