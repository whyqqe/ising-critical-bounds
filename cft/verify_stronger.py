"""Exact test of the order-seven scalar-gap functional (requires SymPy)."""

from fractions import Fraction
from math import comb
from itertools import product

import sympy as sp

a, energy, angular, spin, exponent, angle = sp.symbols("a e m j t theta")
offset, excess, shifted_spin = sp.symbols("x v w")
RADIAL_SCALE_LOWER = Fraction(707, 500)
GAP = Fraction(9, 5)
COEFFICIENTS = (
    -7835530, -39026866, 100000000, 41865393, -31660904, -100000000,
    -17411499, -1222113, 20237470, 50336144,
)
EXTERNAL_BOXES = tuple(Fraction(k, 1000) for k in range(0, 21))
ENERGY_BOXES = tuple(map(Fraction, (0, "1/8", "1/4", "1/2", 1, 2, 4, 8, 16)))
SPIN_BOXES = tuple(map(Fraction, (0, "1/4", "1/2", 1, 2, 4, 8, 16)))


def angular_moment(k: int) -> sp.Expr:
    if k == 0:
        return sp.Integer(1)
    eigenvalue = spin * (spin + 1)
    cosine_minus_one = sum(
        (-1)**r * angle**(2*r) / sp.factorial(2*r) for r in range(1, k+1)
    )
    return sp.expand((-2)**k * sp.factorial(2*k) * sum(
        sp.prod(eigenvalue - r*(r+1) for r in range(s))
        / (2**s * sp.factorial(s)**2)
        * sp.expand(cosine_minus_one**s).coeff(angle, 2*k)
        for s in range(1, k+1)
    ))


def action() -> sp.Expr:
    order = 7
    log_derivative = [
        (-1)**i * (-a + exponent * sum(
            (-1)**k * sp.Rational(comb(2*k, k), 4**k)
            for k in range(i+1)
        ))
        for i in range(order)
    ]
    series = [sp.Integer(1)]
    for i in range(order):
        series.append(sp.expand(sum(
            series[k] * log_derivative[i-k] for k in range(i+1)
        ) / (i+1)))

    left = [sp.expand(p.subs(exponent, (energy+angular)/2)) for p in series]
    right = [sp.expand(p.subs(exponent, (energy-angular)/2)) for p in series]
    indices = [(i, n-i) for n in range(1, order+1, 2) for i in range(n//2+1)]
    weighted = sp.Poly(sum(
        coeff * (left[i]*right[j] + left[j]*right[i]) / 200000000
        for coeff, (i,j) in zip(COEFFICIENTS, indices, strict=True)
    ), angular)
    moments = [angular_moment(k) for k in range(4)]
    assert all(k % 2 == 0 for (k,), _ in weighted.terms())
    return sp.expand(sum(coef * moments[k//2] for (k,), coef in weighted.terms()))


def patches(points: tuple[Fraction, ...], tail: bool):
    ends = points[1:] + ((None,) if tail else ())
    return tuple(zip(points, ends))


def transform(degree: int, interval: tuple[Fraction, Fraction | None]):
    start, end = interval
    if end is None:
        return [
            [comb(j,i)*start**(j-i) if j>=i else Fraction()
             for j in range(degree+1)]
            for i in range(degree+1)
        ]
    width = end - start
    return [
        [sum(
            Fraction(comb(i,k), comb(degree,k)) * comb(j,k)
            * start**(j-k) * width**k
            for k in range(min(i,j)+1)
        ) for j in range(degree+1)]
        for i in range(degree+1)
    ]


def check_region(name: str, expression: sp.Expr, variables: tuple, domains: tuple):
    coefficients = sp.Poly(expression, *variables)
    degrees = [int(coefficients.degree(x)) for x in variables]
    shape = [range(d+1) for d in degrees]
    original = {
        key: Fraction(int(value.p), int(value.q)) for key, value in coefficients.terms()
    }
    counts = 0
    transforms = [tuple(transform(d, box) for box in boxes)
                  for d, boxes in zip(degrees, domains, strict=True)]
    tensors = {(): original}
    for axis, matrices in enumerate(transforms):
        updated = {}
        for indices, tensor in tensors.items():
            for patch, matrix in enumerate(matrices):
                out = {}
                for key, value in tensor.items():
                    j = key[axis]
                    for i, row in enumerate(matrix):
                        multiplier = row[j]
                        if multiplier:
                            destination = key[:axis] + (i,) + key[axis+1:]
                            out[destination] = out.get(destination, Fraction()) + multiplier * value
                updated[indices+(patch,)] = {k: v for k, v in out.items() if v}
        tensors = updated
    for indices, tensor in tensors.items():
        for key in product(*shape):
            value = tensor.get(key, Fraction())
            assert value > 0 if name == "identity" else value >= 0, (
                name, indices, key, value
            )
            counts += 1
    print(f"{name}: {len(tensors)} boxes, {counts} exact coefficients")


def main() -> None:
    assert RADIAL_SCALE_LOWER**2 < 2
    polynomial = action()
    scale = sp.Rational(RADIAL_SCALE_LOWER)
    shifted_external = polynomial.subs(a, sp.Rational(1, 2) + offset)
    external_domain = patches(EXTERNAL_BOXES, tail=False)
    energy_domain = patches(ENERGY_BOXES, tail=True)
    spin_domain = patches(SPIN_BOXES, tail=True)
    check_region(
        "identity", shifted_external.subs({energy: 0, spin: 0}),
        (offset,), (external_domain,),
    )
    check_region(
        "scalar-spin states", shifted_external.subs({energy: excess+scale*GAP, spin: 0}),
        (offset, excess), (external_domain, energy_domain),
    )
    check_region(
        "positive-spin states", shifted_external.subs({
            energy: excess+scale*(shifted_spin+3), spin: shifted_spin+2,
        }),
        (offset, excess, shifted_spin), (external_domain, energy_domain, spin_domain),
    )
    print(f"Verified strict scalar bound Delta < {GAP}.")


if __name__ == "__main__":
    main()
