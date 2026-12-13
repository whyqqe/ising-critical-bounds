# Cubic Ising bounds and radial bootstrap certificates

Hanyong Wang · 13 December 2026 · Research preprints

1. [Two-sided bounds for the simple cubic Ising critical coupling and estimates at criticality](papers/CubicIsing.pdf) ([LaTeX](papers/CubicIsing.tex), English). The interval is **0.2164875024 < Kc < 0.2293893141** with each bond counted once. Both endpoints use external results of Zhongpu Qiu. Independent critical-scale results include divergence of the box susceptibility divided by R^(4/3). The fourth-cumulant application uses Huang's single-bubble inequality.
2. [Radial certificates for scalar gaps and mixed crossing in three dimensions](papers/RadialBootstrap.pdf) ([LaTeX](papers/RadialBootstrap.tex), English). Under the stated conformal hypotheses a real scalar of dimension in [0.5181, 0.5182] couples to a nonidentity scalar below 1.47. A different mixed-channel rectangle requires an additional three-point coupling restriction for exclusion.

These results do not determine the exact critical point or prove conformal invariance of the lattice scaling limit. The papers and computations have not undergone independent peer review. AI assistants contributed to mathematical development, writing, implementation and formalization.

## Reproduction

Use Python 3.12 with NumPy and SymPy, leaving assertions enabled. From the repository root run

~~~sh
python -B critical/run.py
python -B critical/check_graph.py
python -B cft/verify_spin_two_147.py
python -B mixed/verify_wider_near_island.py
~~~

The first command replays both endpoints. See [critical calculation](critical/README.md) for the input provenance, optional SciPy regeneration and role of external lemmas. The [Qiu data and routines](critical/qdata/LICENSE) retain their original MIT terms. Scripts in cft and mixed include intermediate tests and supplemental calculations. The .log files are example transcripts. The mathematical claims are specified in the papers.

Compile both LaTeX sources twice with pdfLaTeX in papers.

## Lean 4

In formal, run `lake update`, `lake exe cache get` and `lake build`. The development uses Lean 4.33.1 and a pinned mathlib revision. See the scope notes in [IsingCertificates](formal/IsingCertificates) before using the results. These are partial formal proofs. The physics inputs, full numerical checks and analytic passage from CFT correlators to crossing data are external.
