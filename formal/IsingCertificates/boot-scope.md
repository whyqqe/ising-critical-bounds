# Lean scope for the order-nine scalar gap

`Bootstrap.lean` uses Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. It formalizes the grouped algebra for the (147/100) certificate in [the radial bootstrap paper](../../papers/RadialBootstrap.pdf).

- `orderNineAction` constructs the action using the radial Taylor recurrence, the 15 integer weights, and the spin moments through degree eight. `orderNine_vacuum_positive` proves its vacuum action is strictly positive throughout ([5181/10000,5182/10000]).
- `scalarNumerator_eq` and `tensorNumerator_eq` verify the positive denominator clearing for the two groups. The spin-two spin-zero descendant coefficient vanishes at the conservation threshold (d=3).
- `radial_remainder_domains` derives the three remainder support inequalities from the stated even-level and even-spin hypotheses, the primary and descendant spin bounds, and the assumed scalar gap. The rational scale and square-root enclosure are proved in Lean.
- `bernstein_tensor_nonneg` and `bernstein_sum_lower_bound` justify the sign argument once a Bernstein representation and its coefficient signs are supplied. `bernstein_monomial` proves the normalized binomial change of basis used in the verifier.
- `orderNine_grouped_crossing_contradiction` gives the contradiction for this action once the five nonvacuum sign regions and the grouped, evaluated crossing identity are supplied.

The five nonvacuum sign regions in `NonvacuumSigns` remain proof inputs. The companion exact Python script reconstructs their polynomials and checks the rational signs. Its computations are outside the Lean kernel. The analytic CFT construction of a normally convergent radial expansion, the Casimir derivation of the retained descendant coefficients, the Legendre-moment identification, and the derivation and regrouping of the crossed Taylor identity are also outside this module. Here the evaluated grouped crossing identity is an explicit `HasSum` hypothesis, and the support conditions for radial states are explicit premises. Hence the module supplies a conditional grouped crossing contradiction rather than a standalone Lean theorem about unitary three-dimensional CFTs.

