"""Exact arithmetic checks for the collinear mixed-crossing exclusion tile."""

from math import comb

import sympy as sp


s = sp.sqrt(2)
h, energy, u, v = sp.symbols("h energy u v", real=True)
lo_a = sp.Rational(1, 2)
hi_a = lo_a + sp.Rational(1, 50_000)
lo_b, hi_b = sp.Rational(187, 250), sp.Rational(188, 250)


def nonnegative(value):
    """Compare a constant in Q(sqrt(2)) exactly."""
    value = sp.expand(value)
    irrational = value.coeff(s)
    rational = sp.expand(value - irrational * s)
    assert rational.is_Rational and irrational.is_Rational
    if rational >= 0 and irrational >= 0:
        return True
    if rational < 0 and irrational <= 0:
        return False
    if irrational > 0:
        return 2 * irrational**2 >= rational**2
    return rational**2 >= 2 * irrational**2


def box_positive(expression, xlo, xhi, elo=None, ehi=None):
    """Use power coefficients in a nonnegative half-line and Bernstein on boxes."""
    substitutions = {h: xlo + (xhi - xlo) * u}
    if elo is not None:
        substitutions[energy] = elo + v if ehi is None else elo + (ehi - elo) * v
    polynomial = sp.Poly(sp.expand(expression.subs(substitutions)), u, v)
    if polynomial.is_zero:
        return
    n, m = polynomial.degree(u), polynomial.degree(v)
    for j in range(m + 1):
        for i in range(n + 1):
            k_values = [j] if ehi is None else range(j + 1)
            coefficient = sum(
                polynomial.coeff_monomial(u**k * v**ell)
                * sp.Rational(comb(i, k), comb(n, k))
                * (1 if ehi is None else sp.Rational(comb(j, ell), comb(m, ell)))
                for k in range(i + 1)
                for ell in k_values
            )
            assert nonnegative(coefficient), (expression, i, j, coefficient)


L1 = s * energy - 2 * h
L2 = -s * energy / 2 - 2 * h
L3 = 7 * s * energy / 4 - 4 * h
c1 = L1
c3 = (L1**3 + 3 * L1 * L2 + L3) / 6
sigma = c3 - c1 / 10
epsilon = 207 * c1 + 400 * c3

box_positive(sigma.subs(energy, 0) - sp.Rational(1, 10), lo_a, hi_a)
box_positive(sigma + sp.Rational(2, 25), lo_a, hi_a, lo_b, hi_b)
box_positive(sigma, lo_a, hi_a, lo_b + 2)
print("sigma: identity >= 1/10, light leading coefficient >= -2/25, higher >= 0")

box_positive(epsilon.subs(energy, 0) + 290, lo_b, hi_b)
box_positive(epsilon.subs(energy, h) - 5, lo_b, hi_b)
box_positive(epsilon.subs(energy, h + 2) - 5, lo_b, hi_b)
box_positive(epsilon - 5, lo_b, hi_b, 3)
print("epsilon: identity >= -290, every nonidentity coefficient >= 5")

assert nonnegative(lo_b - s * hi_a - sp.Rational(1, 25))
assert nonnegative(3 - 2 * s - sp.Rational(1, 6))
assert nonnegative(1 - 4 * (3 - 2 * s))
assert hi_a < 1 and 24 * hi_a < 13 and hi_b < 1
assert 2 * lo_a - 4 * (hi_b - lo_a)**2 > sp.Rational(7, 10)
assert 25 * 59 < 39**2

lower = (
    sp.Rational(5, 4)
    * sp.Rational(2, 3)
    * sp.Rational(1, 36)
    * sp.Rational(49, 100)
    / (13 * (hi_a - lo_a))
)
assert lower > 39
print(f"mixed: descendant contributes > {lower} > 39, full norm < 39")
print(f"excluded closed tile: a=[{lo_a}, {hi_a}], b=[{lo_b}, {hi_b}]")

assert nonnegative(s / 25 - sp.Rational(1, 18))
assert 350 * sp.Rational(1, 10) - 27 * hi_a - sp.Rational(290, 15) - 1 > 0
assert lower / sp.Rational(5, 4) > 350 * sp.Rational(2, 25)
print("linear coupled dual: even determinant, identity margin, shared primary check passed")

strip_a = sp.Rational(13, 25)
strip_b_lo, strip_b_hi = sp.Rational(7, 5), sp.Rational(143, 100)
box_positive(sigma.subs(energy, 0) - sp.Rational(1, 10), lo_a, strip_a)
box_positive(sigma + 1, lo_a, strip_a, strip_b_lo, strip_b_hi)
box_positive(sigma, lo_a, strip_a, 3)
assert nonnegative(2 * strip_b_lo - 3 * s * strip_a)
assert 4 * (strip_b_lo - strip_a)**2 - 2 * strip_a > 2
assert 24 * strip_a < 13
constant = sp.Rational(1, 10) * sp.Rational(2, 3) * sp.Rational(1, 36) * 4 / 13
assert constant == sp.Rational(1, 1755)
print("near b=1.41: A_epsilon(r_*) > 1/[3*1755^2*(a-1/2)^2] for a>1/2")
