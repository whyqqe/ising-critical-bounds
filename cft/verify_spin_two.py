"""Exact scalar-gap certificate retaining level two of low spin-0 and spin-2 blocks."""

from fractions import Fraction
from math import comb

import sympy as sp

from verify_stronger import (
    ENERGY_BOXES,
    RADIAL_SCALE_LOWER,
    SPIN_BOXES,
    a,
    angular,
    angular_moment,
    check_region,
    energy,
    excess,
    exponent,
    offset,
    patches,
    shifted_spin,
    spin,
)

GAP = Fraction(37, 25)
COEFFICIENTS = (
    -4113099, -49271992, 100000000, 32066352, 8718829, -100000000,
    -8603647, -16454134, 7662309, 46238720,
)
EXTERNAL_START = Fraction("0.5181")
EXTERNAL_END = Fraction("0.5182")
SQRT_TWO_LOWER = Fraction("1.41421356237")
SQRT_TWO_UPPER = Fraction("1.41421356238")


def action() -> sp.Expr:
    order = 7
    log_series = [
        (-1)**i * (-a + exponent * sum(
            (-1)**k * sp.Rational(comb(2*k, k), 4**k) for k in range(i+1)
        ))
        for i in range(order)
    ]
    coefficients = [sp.Integer(1)]
    for i in range(order):
        coefficients.append(sp.expand(sum(
            coefficients[k] * log_series[i-k] for k in range(i+1)
        ) / (i+1)))
    left = [sp.expand(p.subs(exponent, (energy+angular)/2)) for p in coefficients]
    right = [sp.expand(p.subs(exponent, (energy-angular)/2)) for p in coefficients]
    indices = [(i,n-i) for n in range(1,order+1,2) for i in range(n//2+1)]
    weighted = sp.Poly(sum(
        weight * (left[i]*right[j] + left[j]*right[i]) / 200000000
        for weight, (i,j) in zip(COEFFICIENTS, indices, strict=True)
    ), angular)
    moments = [angular_moment(k) for k in range(4)]
    assert all(k % 2 == 0 for (k,), _ in weighted.terms())
    return sp.expand(sum(coef * moments[k//2] for (k,),coef in weighted.terms()))


def equal_intervals(width: Fraction, n: int):
    return patches(tuple(width*k/n for k in range(n+1)), tail=False)


def main() -> None:
    assert RADIAL_SCALE_LOWER**2 < 2
    assert SQRT_TWO_LOWER**2 < 2 < SQRT_TWO_UPPER**2
    scale = sp.Rational(RADIAL_SCALE_LOWER)
    polynomial = action().subs(a, sp.Rational(EXTERNAL_START)+offset)
    ext = equal_intervals(EXTERNAL_END-EXTERNAL_START, 8)
    ev = patches(ENERGY_BOXES, tail=True)
    sj = patches(SPIN_BOXES, tail=True)
    check_region("identity", polynomial.subs({energy: 0, spin: 0}),
                 (offset,), (ext,))
    check_region("high spin zero", polynomial.subs({energy: excess+3*scale, spin: 0}),
                 (offset, excess), (ext, ev))
    check_region("high spin two", polynomial.subs({energy: excess+5*scale, spin: 2}),
                 (offset, excess), (ext, ev))
    check_region("spin four and higher", polynomial.subs({
        energy: excess+scale*(shifted_spin+5), spin: shifted_spin+4,
    }), (offset, excess, shifted_spin), (ext, ev, sj))

    delta, root = sp.symbols("delta root")
    t = root + sp.Rational(SQRT_TWO_LOWER)
    root_domain = ((Fraction(0), SQRT_TWO_UPPER-SQRT_TWO_LOWER),)
    rho_squared = (3-2*t)**2

    def p(dimension, angular_momentum):
        return polynomial.subs({energy: t*dimension, spin: angular_momentum})

    d = sp.Rational(GAP)+delta
    half = d-sp.Rational(1,2)
    scalar = (6*half*(d+1)*p(d,0)
              + rho_squared*d*(d+1)*p(d+2,0)
              + 8*rho_squared*d*half*p(d+2,2))
    check_region("grouped low scalar primaries", scalar, (offset, delta, root),
                 (ext, equal_intervals(3-GAP,32), root_domain))

    d = 3+delta
    half = d-sp.Rational(1,2)
    tensor = (210*(d-2)*half*(d+3)*p(d,2)
              + 56*rho_squared*(d-3)*half*(d+3)*p(d+2,0)
              + 5*rho_squared*(23*d-24)*(d-2)*(d+3)*p(d+2,2)
              + 144*rho_squared*(d+2)*(d-2)*half*p(d+2,4))
    check_region("grouped low spin-two primaries", tensor, (offset, delta, root),
                 (ext, equal_intervals(Fraction(2),32), root_domain))
    print(f"Verified strict scalar bound Delta < {GAP} including low spin-two descendants.")


if __name__ == "__main__":
    main()
