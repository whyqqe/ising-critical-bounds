"""Exact order-nine certificate for the scalar gap 147/100."""

from fractions import Fraction
from math import comb

from verify_spin_two import (
    ENERGY_BOXES,
    EXTERNAL_END,
    EXTERNAL_START,
    RADIAL_SCALE_LOWER,
    SPIN_BOXES,
    SQRT_TWO_LOWER,
    SQRT_TWO_UPPER,
    a,
    angular,
    angular_moment,
    check_region,
    energy,
    equal_intervals,
    excess,
    exponent,
    offset,
    patches,
    shifted_spin,
    sp,
    spin,
)

GAP = Fraction(147, 100)
COEFFICIENTS = (
    -3579946, -39142905, 81486417, 16182555, 38653792, -100000000,
    7970323, -42223258, -18618066, 67204969,
    -7608852, 14805576, 15048878, -44663229, 28717835,
)


def action() -> sp.Expr:
    order = 9
    log_series = [
        (-1)**i * (-a + exponent * sum(
            (-1)**k * sp.Rational(comb(2*k,k), 4**k) for k in range(i+1)
        ))
        for i in range(order)
    ]
    series = [sp.Integer(1)]
    for i in range(order):
        series.append(sp.expand(sum(series[k]*log_series[i-k] for k in range(i+1))/(i+1)))
    left = [sp.expand(p.subs(exponent,(energy+angular)/2)) for p in series]
    right = [sp.expand(p.subs(exponent,(energy-angular)/2)) for p in series]
    indices = [(i,n-i) for n in range(1,order+1,2) for i in range(n//2+1)]
    weighted = sp.Poly(sum(
        weight*(left[i]*right[j]+left[j]*right[i])/200000000
        for weight,(i,j) in zip(COEFFICIENTS,indices,strict=True)
    ), angular)
    moments = [angular_moment(k) for k in range(5)]
    assert all(k%2 == 0 for (k,),_ in weighted.terms())
    return sp.expand(sum(coef*moments[k//2] for (k,),coef in weighted.terms()))


def main() -> None:
    assert RADIAL_SCALE_LOWER**2 < 2
    assert SQRT_TWO_LOWER**2 < 2 < SQRT_TWO_UPPER**2
    scale = sp.Rational(RADIAL_SCALE_LOWER)
    polynomial = action().subs(a,sp.Rational(EXTERNAL_START)+offset)
    external_intervals = equal_intervals(EXTERNAL_END-EXTERNAL_START,8)
    energy_intervals = patches(ENERGY_BOXES,tail=True)
    spin_intervals = patches(SPIN_BOXES,tail=True)
    check_region("identity",polynomial.subs({energy:0,spin:0}),
                 (offset,),(external_intervals,))
    for angular_momentum,energy_lower in [(0,3),(2,5)]:
        check_region(f"high spin {angular_momentum}",polynomial.subs({
            energy:excess+energy_lower*scale,spin:angular_momentum,
        }), (offset,excess),(external_intervals,energy_intervals))
    check_region("spin four and higher",polynomial.subs({
        energy:excess+scale*(shifted_spin+5),spin:shifted_spin+4,
    }), (offset,excess,shifted_spin),(external_intervals,energy_intervals,spin_intervals))

    delta,root = sp.symbols("delta root")
    t = root+sp.Rational(SQRT_TWO_LOWER)
    root_domain = ((Fraction(0),SQRT_TWO_UPPER-SQRT_TWO_LOWER),)
    rho_squared = (3-2*t)**2

    def p(dimension,angular_momentum):
        return polynomial.subs({energy:t*dimension,spin:angular_momentum})

    d = sp.Rational(GAP)+delta
    half = d-sp.Rational(1,2)
    scalar = (6*half*(d+1)*p(d,0)
              + rho_squared*d*(d+1)*p(d+2,0)
              + 8*rho_squared*d*half*p(d+2,2))
    check_region("grouped low scalar primaries",scalar,(offset,delta,root),
                 (external_intervals,equal_intervals(3-GAP,32),root_domain))

    d = 3+delta
    half = d-sp.Rational(1,2)
    tensor = (210*(d-2)*half*(d+3)*p(d,2)
              + 56*rho_squared*(d-3)*half*(d+3)*p(d+2,0)
              + 5*rho_squared*(23*d-24)*(d-2)*(d+3)*p(d+2,2)
              + 144*rho_squared*(d+2)*(d-2)*half*p(d+2,4))
    check_region("grouped low spin-two primaries",tensor,(offset,delta,root),
                 (external_intervals,equal_intervals(Fraction(2),32),root_domain))
    print(f"Verified strict scalar bound Delta < {GAP}, using order nine.")


if __name__ == "__main__":
    main()
