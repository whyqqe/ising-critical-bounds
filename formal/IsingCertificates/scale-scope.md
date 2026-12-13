# Lean formalization of the critical-scale argument

`Scales.lean` formalizes the three-dimensional susceptibility argument in the [critical-scale section](../../papers/CubicIsing.pdf). `X R` is the scalar truncated susceptibility and `g R` the axial two-point function. The model-specific input is a parameter `h : Inputs X g K n₀`.

- `axial_at_two_scales` derives `g k ≤ K² ρ(s)/k` for `1 ≤ s ≤ k`.
- `split_axial_sum` partitions the finite axial sum at `s` and a real cutoff `t ≥ s`. The middle group uses the floor of `t`, and the tail uses the second moment assumption.
- `two_scale_product` chooses `t = sqrt(X R / ρ(s))` and derives `R² ≤ 64 K⁴ (X R) (s + sqrt(ρ(s) (X R)))` for `1 ≤ s ≤ R` and `R ≥ n₀`.
- `two_scale_min` derives the lower bound with the minimum of `R²/(128 K⁴ s)` and the cube root of `R⁴/((128 K⁴)² ρ(s))`.
- `susceptibility_ratio_tendsto` proves `X R / R^(4/3) → +∞`. Its two branches use a uniform positive lower bound for `ρ(s)`, or choose one `s` with `ρ(s)` sufficiently small for the desired eventual lower bound.

The `Inputs` fields correspond to positivity and monotonicity of susceptibility, nonnegative axial correlations, the pointwise infrared bound, the sliding-scale susceptibility bound, the axial mass comparison, the second axial moment comparison, and the Duminil-Copin–Panis lower-bound inequality. The two comparisons in inequality (2) of the supplement are explicit inputs. Instantiating `Inputs` for the infinite-volume critical model requires lattice counting, the Gibbs state and the cited Ising theorems.

`Density.lean` proves the scalar density argument in §3. `witness_of_dyadic_convolution` proves the dyadic witness condition from the geometric convolution in inequality (7). `prefix_density` gives the interval-count estimate by strong induction. `density_of_witness` constructs the intervals using the two slope inequalities and the upper envelope for the logarithmic susceptibility. `density_of_dyadic_convolution` gives an explicit finite-prefix estimate for every `0 < δ < 2/3`, with a finite error from the indices below the convolution threshold. The convolution, slope inequalities and upper envelope are hypotheses of this result. The Ising-specific passage from spatial and axial correlations to these scalar dyadic inputs remains to be formalized.

The pointwise logarithmic improvement, the bubble-diagram bounds, and the Binder conclusions remain to be formalized.

See the repository README for build instructions.

The audited declarations use the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
