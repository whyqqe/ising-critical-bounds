"""Exact certificate for a mixed-crossing tile with b strictly greater than 2a."""

from math import comb

from sympy import QQ, sqrt
from sympy.polys.rings import ring


field = QQ.algebraic_field(sqrt(2))
s = field.from_sympy(sqrt(2))
R, h, energy = ring("h,energy", field)
a_lo, a_hi = QQ(1, 2), QQ(500001, 1_000_000)
b_lo, b_hi = QQ(109999999, 100_000_000), QQ(110000001, 100_000_000)


def nonnegative(value):
    coefficients = value.to_list()
    if not coefficients:
        return True
    if len(coefficients) == 1:
        return coefficients[0] >= 0
    irrational, rational = coefficients
    if rational >= 0 and irrational >= 0:
        return True
    if rational < 0 and irrational <= 0:
        return False
    if irrational >= 0:
        return 2 * irrational**2 >= rational**2
    return rational**2 >= 2 * irrational**2


def h_bernstein_rows(poly, h_lo, h_hi):
    h_shifted = poly.compose(h, h_lo + (h_hi - h_lo) * h)
    if not h_shifted:
        return [[field.zero]]
    n, m = h_shifted.degree(h), h_shifted.degree(energy)
    return [
        [sum(
            h_shifted.get((k, j), field.zero) * QQ(comb(i, k), comb(n, k))
            for k in range(i + 1)
        ) for j in range(m + 1)]
        for i in range(n + 1)
    ]


def energy_positive(rows, e_lo, e_hi=None):
    degree = len(rows[0]) - 1
    width = 1 if e_hi is None else e_hi - e_lo
    for row in rows:
        shifted = [
            sum(row[k] * (comb(k, j) * e_lo**(k-j) * width**j)
                for k in range(j, degree + 1))
            for j in range(degree + 1)
        ]
        if e_hi is None:
            if not all(map(nonnegative, shifted)):
                return False
        elif not all(
            nonnegative(sum(
                shifted[k] * QQ(comb(j, k), comb(degree, k))
                for k in range(j + 1)
            ))
            for j in range(degree + 1)
        ):
            return False
    return True


def poly_positive(poly, h_lo, h_hi, e_lo=QQ(0), e_hi=None):
    return energy_positive(h_bernstein_rows(poly, h_lo, h_hi), e_lo, e_hi)


def bisect_certify(rows, start, end, depth=0):
    if energy_positive(rows, start, end):
        return 1
    assert depth < 14, (start, end)
    midpoint = (start + end) / 2
    return bisect_certify(rows, start, midpoint, depth+1) + bisect_certify(
        rows, midpoint, end, depth+1
    )


def derivative_coefficients(order):
    log_r = []
    for j in range(order):
        factor = sum(QQ((-1)**(j-k) * comb(2*k, k), 4**k) for k in range(j+1))
        log_r.append((energy * s) * factor - 2 * h)
    coeffs = [R.one]
    for n in range(order):
        coeffs.append(
            sum(coeffs[n-j] * log_r[j] for j in range(n+1)) / field(n+1)
        )
    return coeffs


c = derivative_coefficients(15)
P = c[3] - c[1] * QQ(1, 10)
Q = sum(
    coefficient * c[degree] * QQ(1, 10_000_000)
    for degree, coefficient in zip(
        range(1, 16, 2),
        [217815081, 251618088, -469959598, 1863001758, -3775014821,
         4588025669, -2682207288, 651542861],
    )
)

assert poly_positive(P.compose(energy, 0) - QQ(1, 10), a_lo, a_hi)
assert poly_positive(P + QQ(1, 2), a_lo, a_hi, b_lo, b_hi)
assert poly_positive(P, a_lo, a_hi, 3)
print("sigma: identity >= 1/10, light primary >= -1/2, higher energies >= 0")

assert poly_positive(Q.compose(energy, 0) + 51, b_lo, b_hi)
assert poly_positive(Q.compose(energy, h) - QQ(1, 2), b_lo, b_hi)
q_rows = h_bernstein_rows(Q - QQ(1, 2), b_lo, b_hi)
assert energy_positive(q_rows, QQ(20))
pieces = bisect_certify(q_rows, QQ(3), QQ(20))
print("epsilon: identity >= -51, every nonidentity energy >= 1/2 in the functional")
print(f"energy interval [3,20] certified in {pieces} closed pieces")

assert b_lo > 2 * a_hi and a_hi < 1 and 24 * a_hi < 13
assert nonnegative(field(2 * b_lo) - s * field(3 * a_hi))
assert nonnegative(field(QQ(17, 6)) - 2 * s)
assert nonnegative(8 * s - 11)
assert 4 * (b_lo - a_hi)**2 - 2 * a_hi > QQ(2, 5)
assert 3 * 103 < 18**2
descendant_lower = (
    QQ(1, 5) * QQ(2, 3) * QQ(1, 36) * QQ(4, 25) / (13 * (a_hi - a_lo))
)
assert descendant_lower > 18
print(f"mixed: descendant contributes > {descendant_lower} > 18, full norm < 18")
print(f"excluded closed tile: a=[{a_lo}, {a_hi}], b=[{b_lo}, {b_hi}]")

assert nonnegative(s * field(b_lo) - field(2 * a_hi + QQ(1, 2)))
assert 160 * QQ(1, 10) - 12 * a_hi - QQ(51, 6) - 1 > 0
assert descendant_lower / QQ(1, 5) > 160 * QQ(1, 2)
print("linear coupled dual: even determinant, identity margin, shared primary check passed")
