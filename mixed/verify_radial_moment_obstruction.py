"""Exact unbounded ray in the three-row radial moment relaxation."""

import sympy as sp


s = sp.sqrt(2)
b = sp.Rational(7063, 5000)


def rows(energy, casimir):
    L1 = s*energy-2*b
    L2 = -s*energy/2-2*b
    L3 = 7*s*energy/4-4*b
    B0 = -b-s*energy/4+sp.Rational(casimir, 2)
    B1 = -2*b+7*s*energy/8-sp.Rational(casimir, 2)
    return sp.Matrix([L1, (L1**3+3*L1*L2+L3)/6, L1*B0+B1])


def sign(value):
    value = sp.expand(sp.radsimp(value))
    irrational = value.coeff(s)
    rational = sp.expand(value-irrational*s)
    assert irrational.is_Rational and rational.is_Rational
    if rational >= 0 and irrational >= 0:
        return 0 if rational == irrational == 0 else 1
    if rational <= 0 and irrational <= 0:
        return -1
    comparison = sp.sign(rational**2-2*irrational**2)
    return sp.sign(rational)*comparison


def positive_solution(states, source):
    matrix = sp.Matrix.hstack(*(rows(*state) for state in states))
    solution = [sp.radsimp(value) for value in matrix.inv()*(-source)]
    assert all(sign(value) > 0 for value in solution)
    assert all(sp.simplify(value) == 0 for value in matrix*sp.Matrix(solution)+source)
    return solution


ray_states = [(3, 6), (4, 0), (4, 6)]
base_states = [(5, 0), (5, 6), (6, 6)]
ray = positive_solution(ray_states, rows(b, 0))
base = positive_solution(base_states, rows(0, 0))
print("homogeneous ray weights (besides weight 1 at E=b):", [v.evalf(8) for v in ray])
print("normalized base weights (besides identity):", [v.evalf(8) for v in base])
print("Both are exactly positive and solve all three rows in Q(sqrt(2)).")
