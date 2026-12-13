"""Exact certificate including the level-two descendants of low scalars."""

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

GAP = Fraction(31, 20)
COEFFICIENTS = (
    -6001088, -42749754, 100000000, 42158821, -24819794, -100000000,
    -16639809, -3847931, 21917822, 45210250,
)
EXTERNAL_START = Fraction(259, 500)
EXTERNAL_END = Fraction(519, 1000)
SQRT_TWO_LOWER = Fraction(141421356237, 10**11)
SQRT_TWO_UPPER = Fraction(141421356238, 10**11)


def grouped_action() -> sp.Expr:
    order = 7
    log_series = [
        (-1)**i * (-a + exponent * sum(
            (-1)**k * sp.Rational(comb(2*k, k), 4**k) for k in range(i+1)
        ))
        for i in range(order)
    ]
    power_series = [sp.Integer(1)]
    for i in range(order):
        power_series.append(sp.expand(sum(
            power_series[k] * log_series[i-k] for k in range(i+1)
        ) / (i+1)))
    left = [sp.expand(p.subs(exponent, (energy+angular)/2)) for p in power_series]
    right = [sp.expand(p.subs(exponent, (energy-angular)/2)) for p in power_series]
    indices = [(i, n-i) for n in range(1, order+1, 2) for i in range(n//2+1)]
    weighted = sp.Poly(sum(
        coeff * (left[i]*right[j] + left[j]*right[i]) / 200000000
        for coeff, (i,j) in zip(COEFFICIENTS, indices, strict=True)
    ), angular)
    moments = [angular_moment(k) for k in range(4)]
    assert all(k % 2 == 0 for (k,), _ in weighted.terms())
    return sp.expand(sum(coef * moments[k//2] for (k,), coef in weighted.terms()))


def main() -> None:
    assert RADIAL_SCALE_LOWER**2 < 2
    assert SQRT_TWO_LOWER**2 < 2 < SQRT_TWO_UPPER**2
    scale = sp.Rational(RADIAL_SCALE_LOWER)
    polynomial = grouped_action().subs(a, sp.Rational(EXTERNAL_START)+offset)
    interval = EXTERNAL_END - EXTERNAL_START
    external_domain = patches(tuple(interval*k/8 for k in range(9)), tail=False)
    energy_domain = patches(ENERGY_BOXES, tail=True)
    spin_domain = patches(SPIN_BOXES, tail=True)
    check_region("identity", polynomial.subs({energy: 0, spin: 0}),
                 (offset,), (external_domain,))
    check_region("high zero-spin states", polynomial.subs({energy: excess+3*scale, spin: 0}),
                 (offset, excess), (external_domain, energy_domain))
    check_region("positive-spin states", polynomial.subs({
        energy: excess+scale*(shifted_spin+3), spin: shifted_spin+2,
    }), (offset, excess, shifted_spin), (external_domain, energy_domain, spin_domain))

    delta, root = sp.symbols("delta root")
    dimension = sp.Rational(GAP) + delta
    root_shift = root + sp.Rational(SQRT_TWO_LOWER)
    rho_squared = (3-2*root_shift)**2
    twice_delta_minus_one = 2*dimension-1
    grouped = (
        3*twice_delta_minus_one*(dimension+1)
        * polynomial.subs({energy: root_shift*dimension, spin: 0})
        + rho_squared*dimension*(dimension+1)
        * polynomial.subs({energy: root_shift*(dimension+2), spin: 0})
        + 4*rho_squared*dimension*twice_delta_minus_one
        * polynomial.subs({energy: root_shift*(dimension+2), spin: 2})
    )
    grouped_interval = 3-GAP
    dimension_domain = patches(tuple(grouped_interval*k/32 for k in range(33)), tail=False)
    root_domain = ((Fraction(0), SQRT_TWO_UPPER-SQRT_TWO_LOWER),)
    check_region("grouped low scalar primaries", grouped, (offset, delta, root),
                 (external_domain, dimension_domain, root_domain))
    print(f"Verified strict scalar bound Delta < {GAP} including low descendants.")


if __name__ == "__main__":
    main()
