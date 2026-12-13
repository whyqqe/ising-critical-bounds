# Cubic Ising critical-coupling formalization

`Lattice.lean` formalizes parts of the 13 December 2026 addenda **Disordered endpoint with 94 sites and 156 bonds** and **The ordered endpoint from a joint three-site decomposition**. [Cubic Ising paper](../../papers/CubicIsing.pdf)

| Lean theorem | Verified statement |
| --- | --- |
| `strict_lower_comparison` | The coupling of the certified high-temperature weight strictly exceeds 0.2164875024. |
| `chord_rate_comparison`, `shape_geometric_factor` | The exact comparison of powers in the shape-count argument and the strict geometric factor for the stated weight. |
| `extended_panel_lower_bound`, `normalized_panel_formula`, `downward_grid_rounding` | The enhanced quadrature lower bound from convexity and monotonicity, its integer-grid scaling, and the direction of rounding. |
| `lower_rows_check` | The 73 reduced edge rows and 12 distinct vertex rows from the extended-prism calculation have the reported minimum edge slack and vertex gain. |
| `two_column_decomposition`, `directed_block_update`, `directed_sweeps_sound` | The two-column cone formula, both directed block updates with componentwise rounding, and soundness of a finite successful sweep against the fixed mass vector. |
| `cluster_class_arithmetic`, `cluster_residual_le` | The printed class caps, directed comparisons and physical error give a residual upper bound of −1.782 × 10⁻⁶ whenever the class and source-odds hypotheses hold. |
| `cluster_magnetization_sq_lower` | The residual bound implies the stated squared-magnetization margin given the infrared and plus-state comparisons. |
| `strict_upper_comparison` | The ordered coupling log(2321/1467)/2 is strictly below 0.2293893141. |
| `conditional_critical_interval` | Given the stated high-temperature and ordered-side inputs for the plus-state magnetization, its threshold lies strictly between the two reported decimals. |

## Inputs still supplied by the paper and certificate programs

- The reduced edge and vertex rows come from `critical/verify_extended.py`. The 94-site contraction, its 112-panel enumeration, and the reduction from all occupation masks to those rows are external to the Lean module.
- The ordered theorem takes the class caps and source inequalities as hypotheses. The physical residual rows, the three-site cone's derivation from the lattice geometry, the finite-energy source odds, and the sweep over 3,670,016 field expectations are external inputs. The module checks the final class dual with the printed rounded odds, zero-mode mass, and physical error.
- The susceptibility criterion and shape-count certificate for the high-temperature side, the infrared inequality, the infinite-volume plus-state comparison, and the identification of the input magnetization with the three-dimensional Ising model are mathematical inputs to the conditional theorem.
