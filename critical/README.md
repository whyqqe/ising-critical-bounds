# Certified arithmetic for a candidate cubic Ising enclosure

Hanyong Wang · Technical note · 13 December 2026

The two-sided claim, conditional on the published or preprint inputs identified in [the base proof](Proof.md), is

\[
0.2164875024<K_c<0.2293893141,\quad
 K_c=\beta_cJ,\quad J>0.
\]

The model is the zero-field nearest-neighbour ferromagnet on the simple cubic lattice. The energy counts each undirected bond once. The [Left to Solve task](https://lefttosolve.com/physics/p/cubic-lattice-ising-critical-point) asks for improvement of either decimal endpoint of [Qiu's interval](https://arxiv.org/abs/2611.31872). The proposed new interval improves both and reduces the displayed width by about 0.5313%. There is no platform acceptance, external review or assertion that no other group has obtained a better interval.

## Read in order

1. [Proof.md](Proof.md) gives the common theory, the 52-site lower estimate, source-odds inequality and initial bridge certificate. It proves the intermediate bounds 0.2164684404 and 0.2293900835.
2. [Extended-lower.md](Extended-lower.md) gives the improved 94-site lower estimate with the corrected treatment of the outer central edge. It replaces the local graph, panel bound, and charges of Section 1 of the base proof.
3. [cluster/Proof.md](cluster/Proof.md) gives the improved three-site upper estimate. It retains the source estimate of Section 2.2, with all data recomputed at the new coupling. It does not use the intermediate upper endpoint or the bridge certificate.

## Replay

Use Python 3.12 and NumPy, with assertions enabled. From the directory containing this README, run

```powershell
python -B run.py
python -B check_graph.py
```

The last line of standard output of run.py is the JSON interval. Diagnostics go to standard error. The two endpoint verifiers run in a fresh temporary directory without network access. The shape transfer lemma of Qiu is invoked as a mathematical input. The upper verifier recomputes the 3,670,016 conditional means using 80-bit fixed-point error bounds, verifies all local vector updates and checks the final rational combination. The 120 physical rows are supplied as hash-bound data. The separate check_graph.py recomputes the cubic local graph by variable elimination at three sample weights for all 123 symmetry representatives. These tests supplement the proof, which covers every integration node.

The optional reconstruction of the physical input requires SciPy as well. Run

```powershell
python -B rebuild.py
python -B rebuild.py --first
```

The first command reproduces the two files for the improved endpoint from the included Qiu code at \(r=2321/1467\) and compares them byte for byte. The second checks the initial \(443/280\) version. These scripts use temporary files. Do not run generate.py directly in this directory unless you intend to replace the local inputs. For the older endpoint pair use verify_lower.py and verify_upper.py separately. The latter creates caps.npz. Temporary tensor tables need not be distributed. The --cached option on a field verifier is for diagnostics only.

Local versions used for the research run were Python 3.12.7, NumPy 1.26.4 and SciPy 1.17.1. This run was not in the platform sandbox. See replay.log and rebuild.log for the latest local results.

## Dependencies and provenance

* The external mathematical and computational inputs are from Zhongpu Qiu, [arXiv:2611.31872v1](https://arxiv.org/pdf/2611.31872v1), especially Sections 2–7. We rely on those statements and on their scope. The 16-step shape transfer comparison is not re-enumerated here.
* The source and data in qdata are a subset of [Qiu's repository, commit 48988e69d5c3886df5563d9d11387dd3f0163446](https://github.com/whyihaveyou/ising3d-critical-interval/tree/48988e69d5c3886df5563d9d11387dd3f0163446), copyright Zhongpu Qiu, under the [included MIT license](qdata/LICENSE). Only the upper-side Python dependencies and data are included. Third-party code retains its authorship and terms. Other experiments and operating modes in that repository are not part of this verification.
* The two pairs of physical.json and owners.bin are generated from that source with the specified new ratios. Their use depends on the physical generator's row construction and error bounds. Matching the digests verifies provenance and integrity only. The counting, monotonicity and positivity arguments require mathematical review. The code does not constitute a Lean formalization.
