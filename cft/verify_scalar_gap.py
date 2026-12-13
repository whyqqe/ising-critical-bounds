"""Check the finite arithmetic for the scalar-gap proof using exact fractions."""

from fractions import Fraction


def main() -> None:
    deficit = Fraction(1, 25)
    sqrt_two_lower = Fraction(707, 500)
    sqrt_two_upper = Fraction(283, 200)
    radial_base_lower = Fraction(17, 25)

    assert sqrt_two_lower**2 < 2 < sqrt_two_upper**2
    assert 12 - 8 * sqrt_two_upper == radial_base_lower > Fraction(2, 3)

    derivative_factor_lower = sqrt_two_lower * (2 - deficit) - 1
    assert derivative_factor_lower * radial_base_lower**2 > Fraction(40, 49)
    assert Fraction(8, 15) + Fraction(10, 7) < 2

    # Antiderivative of (1-y/4)/(1+y/2)^3 after u = 1 + y/2.
    def primitive(u: Fraction) -> Fraction:
        return -Fraction(3, 2) / u**2 + 1 / u

    assert primitive(Fraction(3, 2)) - primitive(Fraction(1)) == Fraction(1, 2)
    assert Fraction(2, 9) * Fraction(1, 4) == Fraction(1, 18)

    pi_upper = Fraction(22, 7)
    stress_action_lower = Fraction(19, 18) * 2 / pi_upper**2
    possible_negative_action = Fraction(49, 10) * deficit * (1 + 2 * deficit)
    assert possible_negative_action == Fraction(1323, 6250) < stress_action_lower
    assert 2 * Fraction(13, 25) + 1 - deficit == 2

    print("All rational inequalities in the scalar-gap proof passed.")


if __name__ == "__main__":
    main()
