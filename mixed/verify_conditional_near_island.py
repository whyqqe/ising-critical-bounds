"""Exact verifier for the near-b-Ising mixed tile assuming |lambda_eee| <= 31/20."""

from math import comb

import sympy as sp


Q = sp.Rational
s = sp.sqrt(2)
h, energy, u, v = sp.symbols("h energy u v", real=True)
a_lo, a_hi = Q(101, 200), Q(2021, 4000)
b_lo, b_hi = Q(353, 250), Q(1413, 1000)
g_max = Q(31, 20)


def nonnegative(value):
    value = sp.expand(value)
    irr = value.coeff(s)
    rat = sp.expand(value - irr*s)
    assert rat.is_Rational and irr.is_Rational
    if rat >= 0 and irr >= 0:
        return True
    if rat < 0 and irr <= 0:
        return False
    if irr > 0:
        return 2*irr**2 >= rat**2
    return rat**2 >= 2*irr**2


def verify_box(expr, e_lo=None, e_hi=None):
    substitutions = {h: a_lo + (a_hi-a_lo)*u}
    if e_lo is not None:
        substitutions[energy] = e_lo + v if e_hi is None else e_lo + (e_hi-e_lo)*v
    poly = sp.Poly(sp.expand(expr.subs(substitutions)), u, v)
    if not poly:
        return
    n, m = poly.degree(u), poly.degree(v)
    for i in range(n+1):
        for j in range(m+1):
            v_powers = (j,) if e_hi is None else range(j+1)
            bernstein = sum(
                poly.coeff_monomial(u**k*v**ell) * Q(comb(i, k), comb(n, k))
                * (1 if e_hi is None else Q(comb(j, ell), comb(m, ell)))
                for k in range(i+1)
                for ell in v_powers
            )
            assert nonnegative(bernstein), (i, j, bernstein)


L1 = s*energy - 2*h
L2 = -s*energy/2 - 2*h
L3 = 7*s*energy/4 - 4*h
P = (L1**3 + 3*L1*L2 + L3)/6 - Q(9, 20)*L1
verify_box(P.subs(energy, 0) - Q(456, 1000))
verify_box(P + Q(1031, 1000), b_lo, b_hi)
verify_box(P, 3)
print("sigma polynomial: identity >= 456/1000, light primary >= -1031/1000, tail >= 0")

r = 3 - 2*s
r_lo = Q(17157, 100000)
k_base_lo, k_base_hi = Q(68629, 100000), Q(68630, 100000)
ka_lo, kb_lo, kb_hi = Q(8267, 10000), Q(5874, 10000), Q(5878, 10000)
assert nonnegative(r-r_lo)
assert nonnegative(4*r-k_base_lo) and nonnegative(k_base_hi-4*r)
assert k_base_hi < 1


def compare_power(base, exponent, bound, direction):
    """Compare base**(p/q) and bound by clearing denominators exactly."""
    left = int(base.p)**int(exponent.p) * int(bound.q)**int(exponent.q)
    right = int(base.q)**int(exponent.p) * int(bound.p)**int(exponent.q)
    assert (left-right)*direction > 0


assert a_hi < Q(5054, 10000)
compare_power(k_base_lo, Q(5054, 10000), ka_lo, 1)
compare_power(k_base_lo, b_hi, kb_lo, 1)
compare_power(k_base_hi, b_lo, kb_hi, -1)

lambda2_lo = Q(3, 4)
assert Q(456, 1000) > Q(1031, 1000)*kb_hi*lambda2_lo
assert b_lo > 1 and a_hi > Q(1, 2)
mu_sigma_hi, mu_epsilon_hi = Q(7146, 10000), Q(19983, 10000)
assert nonnegative(mu_sigma_hi-s*a_hi)
assert nonnegative(mu_epsilon_hi-s*b_hi)
assert 0 < mu_sigma_hi < b_lo < mu_epsilon_hi < 3

# The positive residual weights exclude the identity and the epsilon primary.
r_sigma = (mu_sigma_hi-(b_lo-mu_sigma_hi)*lambda2_lo*kb_lo)/(3-mu_sigma_hi)
r_epsilon = (
    mu_epsilon_hi + (mu_epsilon_hi-b_lo)*g_max**2*kb_hi
)/(3-mu_epsilon_hi)
assert r_sigma < Q(179, 1000) and r_epsilon < Q(283, 100)
assert Q(179, 1000)*Q(283, 100) < Q(712, 1000)**2
assert 1 + g_max**2*kb_hi + Q(283, 100) < Q(21, 4)

# Positive contributions of the primary and level-one and both level-two
# descendants in the mixed channel.
difference = b_lo-a_hi
d_min = Q(2278, 1000)
assert 4*difference**2-2*a_hi > d_min
odd_multiplier = ka_lo * (
    1 + r_lo*2*difference**2/a_hi
    + r_lo**2*d_min**2/(24*a_hi*(a_hi-Q(1, 2)))
    + r_lo**2*4*(a_lo+difference**2)**2/(3*a_hi*(a_hi+1))
)
s_min = Q(167, 50)
assert odd_multiplier > s_min
lambda_lo = Q(866, 1000)
assert lambda_lo**2 < lambda2_lo
coefficient = s_min-g_max*kb_hi/lambda_lo
assert coefficient > 0
assert coefficient*lambda2_lo > 1 + Q(712, 1000)

print("lambda_squared > 3/4, residual product < (712/1000)^2 and A_epsilon < 21/4")
print("odd multiplier > 167/50; mixed crossing contradicts the residual bound")
print(f"excluded: a=[{a_lo},{a_hi}], b=[{b_lo},{b_hi}], |lambda_eee| <= {g_max}")
