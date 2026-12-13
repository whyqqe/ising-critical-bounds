import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Critical-coupling estimates for the cubic Ising model

This file proves the real endpoint comparisons, the improved lower quadrature,
and the soundness of the upper cone and class inequalities. The connections to
the infinite-volume model and the large enumerations have explicit hypotheses.
-/

set_option autoImplicit false

namespace IsingCritical

open scoped BigOperators
open Finset Real

/-- The coupling with high-temperature weight `x`, for `0 ≤ x < 1`. -/
noncomputable def coupling (x : ℝ) : ℝ :=
  Real.log ((1 + x) / (1 - x)) / 2

noncomputable def seriesTerm (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

noncomputable def seriesPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, seriesTerm x k

theorem hasSum_coupling {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    HasSum (seriesTerm x) (coupling x) := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one
    (show |x| < 1 by simpa only [abs_of_nonneg hx] using hx1)).div_const 2
  rw [coupling, Real.log_div (by linarith) (by linarith)]
  have heq : (fun k : ℕ ↦ 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) / 2) =
      seriesTerm x := by
    funext k
    unfold seriesTerm
    ring
  simpa only [heq] using h

theorem seriesPartial_le_coupling {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    seriesPartial x n ≤ coupling x := by
  have h := hasSum_coupling hx hx1
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum (range n) (fun k _ ↦ by unfold seriesTerm; positivity)

theorem coupling_le_seriesPartial_add_tail {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (n : ℕ) :
    coupling x ≤ seriesPartial x n + x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2)) := by
  have hs := hasSum_coupling hx hx1
  have hx2 : x ^ 2 < 1 := by nlinarith
  have geometric := summable_geometric_of_lt_one (sq_nonneg x) hx2
  have shifted := (summable_nat_add_iff n).2 hs.summable
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add n]
  apply add_le_add_right
  let a := x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)
  calc
    ∑' k : ℕ, seriesTerm x (k + n) ≤ ∑' k : ℕ, a * (x ^ 2) ^ k := by
      refine shifted.tsum_le_tsum (fun k ↦ ?_) (geometric.mul_left a)
      unfold seriesTerm a
      push_cast
      have he : 2 * (k + n) + 1 = (2 * n + 1) + 2 * k := by omega
      rw [he, pow_add, pow_mul, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = _ := by
      rw [geometric.tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) hx2]
      unfold a
      have hn : 0 < (2 : ℝ) * (n : ℝ) + 1 := by positivity
      field_simp

def shapeRate : ℚ := 1182583 / 250000
def lowerWeight : ℚ := 213166 / 10 ^ 6
def lowerEndpoint : ℚ := 2164875024 / 10 ^ 10
def upperEndpoint : ℚ := 2293893141 / 10 ^ 10
def upperRatio : ℚ := 2321 / 1467
def extendedGain : ℚ := 8674812960 / 10 ^ 12
def extendedPrice : ℚ := 1427875103 / 10 ^ 12
def effectiveGain : ℚ := extendedGain - (249 / 1000) * extendedPrice
def certifiedWeight : ℚ :=
  (1 + effectiveGain + effectiveGain ^ 2 / 2 + effectiveGain ^ 3 / 6) / shapeRate
def upperWeight : ℚ := (upperRatio - 1) / (upperRatio + 1)

def rationalSeries (x : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range n, x ^ (2 * k + 1) / (2 * (k : ℚ) + 1)

theorem rationalSeries_cast (x : ℚ) (n : ℕ) :
    (rationalSeries x n : ℝ) = seriesPartial (x : ℝ) n := by
  simp [rationalSeries, seriesPartial, seriesTerm, Rat.cast_sum]

theorem certifiedWeight_comparisons :
    0 < effectiveGain ∧ 0 < lowerWeight ∧ lowerWeight < certifiedWeight ∧ certifiedWeight < 1 := by
  norm_num [effectiveGain, extendedGain, extendedPrice, lowerWeight, certifiedWeight, shapeRate]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chord_rate_comparison : (5 / shapeRate) ^ 1000 < (5 / 4 : ℚ) ^ 249 := by
  change (5 / shapeRate) ^ (250 * 4) < (5 / 4 : ℚ) ^ 249
  rw [pow_mul]
  norm_num [shapeRate]

theorem shape_geometric_factor :
    (certifiedWeight : ℝ) * (shapeRate : ℝ) * Real.exp (-(effectiveGain : ℝ)) < 1 := by
  let g : ℝ := (effectiveGain : ℝ)
  have hg : 0 < g := by
    change 0 < (effectiveGain : ℝ)
    exact_mod_cast certifiedWeight_comparisons.1
  have hseries := Real.sum_le_exp_of_nonneg hg.le 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hseries
  have hfour : 0 < g ^ 4 / 24 := by positivity
  have hpoly : 1 + g + g ^ 2 / 2 + g ^ 3 / 6 < Real.exp g := by linarith
  have hshape : (shapeRate : ℝ) ≠ 0 := by norm_num [shapeRate]
  have heq : (certifiedWeight : ℝ) * (shapeRate : ℝ) =
      1 + g + g ^ 2 / 2 + g ^ 3 / 6 := by
    push_cast [certifiedWeight]
    field_simp
    dsimp [g]
    ring
  change (certifiedWeight : ℝ) * (shapeRate : ℝ) * Real.exp (-g) < 1
  rw [heq, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos g), one_mul]
  exact hpoly

theorem strict_lower_comparison : (lowerEndpoint : ℝ) < coupling (certifiedWeight : ℝ) := by
  have hr : lowerEndpoint < rationalSeries certifiedWeight 18 := by
    norm_num [rationalSeries, Finset.sum_range_succ, lowerEndpoint, certifiedWeight,
      effectiveGain, extendedGain, extendedPrice, shapeRate]
  calc
    (lowerEndpoint : ℝ) < (rationalSeries certifiedWeight 18 : ℝ) := by exact_mod_cast hr
    _ = seriesPartial (certifiedWeight : ℝ) 18 := rationalSeries_cast _ _
    _ ≤ coupling (certifiedWeight : ℝ) :=
      seriesPartial_le_coupling (by exact_mod_cast
        (certifiedWeight_comparisons.2.1.trans certifiedWeight_comparisons.2.2.1).le)
        (by exact_mod_cast certifiedWeight_comparisons.2.2.2) _

theorem strict_upper_comparison : (Real.log (upperRatio : ℝ)) / 2 < (upperEndpoint : ℝ) := by
  have hx : 0 ≤ upperWeight ∧ upperWeight < 1 := by norm_num [upperWeight, upperRatio]
  have hr : rationalSeries upperWeight 18 + upperWeight ^ 37 / (37 * (1 - upperWeight ^ 2))
      < upperEndpoint := by
    norm_num [rationalSeries, Finset.sum_range_succ, upperWeight, upperRatio, upperEndpoint]
  have hrat : (1 + (upperWeight : ℝ)) / (1 - (upperWeight : ℝ)) = (upperRatio : ℝ) := by
    norm_num [upperWeight, upperRatio]
  calc
    (Real.log (upperRatio : ℝ)) / 2 = coupling (upperWeight : ℝ) := by rw [coupling, hrat]
    _ ≤ seriesPartial (upperWeight : ℝ) 18 +
        (upperWeight : ℝ) ^ 37 / (37 * (1 - (upperWeight : ℝ) ^ 2)) := by
      have h := coupling_le_seriesPartial_add_tail
        (show 0 ≤ (upperWeight : ℝ) by exact_mod_cast hx.1)
        (show (upperWeight : ℝ) < 1 by exact_mod_cast hx.2) 18
      norm_num at h
      exact h
    _ < (upperEndpoint : ℝ) := by
      rw [← rationalSeries_cast]
      exact_mod_cast hr

section Quadrature

open Set MeasureTheory intervalIntegral

/-- Reflection around the midpoint gives the integrated midpoint lower bound. -/
theorem midpoint_integral_le {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hc : ConvexOn ℝ (Icc a b) f) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
  let reflected := fun x : ℝ ↦ a + b - x
  have hmap : MapsTo reflected (Icc a b) (Icc a b) := by
    intro x hx
    exact ⟨by dsimp [reflected]; linarith [hx.2], by dsimp [reflected]; linarith [hx.1]⟩
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) hab
  have hj : IntervalIntegrable (fun x ↦ f (reflected x)) volume a b :=
    (hf.comp (by fun_prop : ContinuousOn reflected (Icc a b))
      hmap).intervalIntegrable_of_Icc (μ := volume) hab
  have hreflect : (∫ x in a..b, f (reflected x)) = ∫ x in a..b, f x := by
    unfold reflected
    rw [integral_comp_sub_left, show a + b - b = a by ring, show a + b - a = b by ring]
  have hpoint : ∀ x ∈ Icc a b, 2 * f ((a + b) / 2) ≤ f x + f (reflected x) := by
    intro x hx
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h := hc.2 hx (hmap hx) hh hh (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    simp only [smul_eq_mul] at h
    rw [show (1 : ℝ) / 2 * x + (1 / 2) * reflected x = (a + b) / 2 by dsimp [reflected]; ring] at h
    linarith
  have h := integral_mono_on hab (intervalIntegrable_const)
    (show IntervalIntegrable (fun x ↦ f x + f (reflected x)) volume a b from hi.add hj) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hj, hreflect,
    show (b - a) * (2 * f ((a + b) / 2)) = 2 * ((b - a) * f ((a + b) / 2)) by ring] at h
  linarith

theorem reciprocal_lower_tangent {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    1 / B + (B - r) / B ^ 2 ≤ 1 / r := by
  have h :
      1 / r - (1 / B + (B - r) / B ^ 2) = (B - r) ^ 2 / (r * B ^ 2) := by
    field_simp
    ring
  have hn : 0 ≤ (B - r) ^ 2 / (r * B ^ 2) := by positivity
  linarith

/-- The enhanced-prism lower rule on one integration panel.
The two functions are the two-source numerator and the common denominator. -/
theorem extended_panel_lower_bound {a b : ℝ} {N R : ℝ → ℝ} (hab : a < b)
    (hcN : ContinuousOn N (Icc a b)) (hcR : ContinuousOn R (Icc a b))
    (hvN : ConvexOn ℝ (Icc a b) N) (hvR : ConvexOn ℝ (Icc a b) R)
    (hnN : MonotoneOn N (Icc a b)) (hnR : MonotoneOn R (Icc a b))
    (haN : 0 ≤ N a) (haR : 0 < R a) :
    (b - a) * (N ((a + b) / 2) / R b + N a * (R b - R a) / (2 * R b ^ 2))
      ≤ ∫ s in a..b, N s / R s := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hd : 0 < b - a := sub_pos.mpr hab
  have hbR : 0 < R b := haR.trans_le (hnR ha hb hab.le)
  let c := N a * (R b - R a) / ((b - a) * R b ^ 2)
  have hpoint s (hs : s ∈ Icc a b) : N s / R b + c * (b - s) ≤ N s / R s := by
    have hn : N a ≤ N s := hnN ha hs hs.1
    have hR : R s ≤ R b := hnR hs hb hs.2
    have hsR : 0 < R s := haR.trans_le (hnR ha hs hs.1)
    have hdnonneg : 0 ≤ (R b - R s) / R b ^ 2 := by positivity
    let w := (b - s) / (b - a)
    have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hs.2) hd.le
    have hw' : 0 ≤ 1 - w := sub_nonneg.mpr ((div_le_one hd).2 (by linarith [hs.1]))
    have hsec := hvR.2 ha hb hw hw' (by ring : w + (1 - w) = 1)
    simp only [smul_eq_mul] at hsec
    have hsv : w * a + (1 - w) * b = s := by
      dsimp [w]
      field_simp
      ring
    rw [hsv] at hsec
    have hcor : c * (b - s) ≤ N a * ((R b - R s) / R b ^ 2) := by
      calc
        c * (b - s) = N a * (w * (R b - R a) / R b ^ 2) := by
          dsimp [c, w]
          field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ haN
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          linarith
    calc
      N s / R b + c * (b - s) ≤ N s / R b + N a * ((R b - R s) / R b ^ 2) :=
        add_le_add_right hcor _
      _ ≤ N s / R b + N s * ((R b - R s) / R b ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hn hdnonneg) _
      _ = N s * (1 / R b + (R b - R s) / R b ^ 2) := by ring
      _ ≤ N s * (1 / R s) :=
        mul_le_mul_of_nonneg_left (reciprocal_lower_tangent hsR hbR) (haN.trans hn)
      _ = N s / R s := by ring
  have hiN := hcN.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hiDiff : IntervalIntegrable (fun x : ℝ ↦ b - x) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hiR : ContinuousOn (fun s ↦ N s / R s) (Icc a b) :=
    hcN.div hcR (fun s hs ↦ (haR.trans_le (hnR ha hs hs.1)).ne')
  have integral_lower := integral_mono_on hab.le ((hiN.div_const (R b)).add (hiDiff.const_mul c))
    (hiR.intervalIntegrable_of_Icc hab.le) hpoint
  have hiConst : IntervalIntegrable (fun _ : ℝ ↦ b) volume a b := intervalIntegrable_const
  have hiId : IntervalIntegrable (fun x : ℝ ↦ x) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_add (hiN.div_const (R b)) (hiDiff.const_mul c),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hiConst hiId,
    intervalIntegral.integral_const, smul_eq_mul, integral_id] at integral_lower
  have hmid := div_le_div_of_nonneg_right (midpoint_integral_le hab.le hcN hvN) hbR.le
  calc
    _ = (b - a) * N ((a + b) / 2) / R b + c * ((b - a) * b - (b ^ 2 - a ^ 2) / 2) := by
      dsimp [c]
      field_simp; ring
    _ ≤ _ := (add_le_add_left hmid _).trans integral_lower

theorem normalized_panel_formula {d step nmid nleft right left : ℝ}
    (hd : 0 < d) (hright : 0 < right) :
    2 * step / d * (nmid / (right / d) +
      nleft * (right / d - left / d) / (2 * (right / d) ^ 2)) =
      step * (2 * nmid * right + nleft * (right - left)) / right ^ 2 := by
  field_simp

theorem downward_grid_rounding {scale value : ℝ} (hs : 0 < scale) :
    (⌊scale * value⌋ : ℝ) / scale ≤ value := by
  apply (div_le_iff₀ hs).2
  simpa only [mul_comm] using Int.floor_le (scale * value)

end Quadrature

section LowerDischarging

/-- Half-edge charges in units of 10⁻¹². Entries 0 through 9 are for path bonds,
and 10 through 19 are for chords. The last entry is the chord price. -/
def halfEdgeCharges : Array ℤ := #[0, 4337407481, 2806040634, 1376398724, 0,
  4337407481, 3540660800, 2175523307, 797854375, 40471476, 0, 0,
  3062733194, 2161883674, 1527423581, 0, 2328113028, 2961008257,
  2775840564, 2148467502, 1427875103]

/-- The 73 reduced edge rows from `verify_extended.py`. A row contains the
half-edge types, the chord indicator, and the minimum cost net of shape charges. -/
def lowerEdgeRows : List (ℕ × ℕ × ℕ × ℤ) := [
    (1, 1, 0, 8674815962), (1, 2, 0, 7143449115), (1, 3, 0, 5713807205),
    (1, 4, 0, 4482727779), (1, 5, 0, 9459465252), (1, 6, 0, 7893770913),
    (1, 7, 0, 6512931788), (1, 8, 0, 5135262857), (1, 9, 0, 4377879957),
    (2, 2, 0, 5717581897), (12, 12, 1, 5812388800), (2, 3, 0, 4503690623),
    (12, 13, 1, 5047736998), (2, 4, 0, 3744644568), (12, 14, 1, 4288690943),
    (2, 5, 0, 7881473893), (2, 6, 0, 6509947008), (12, 16, 1, 7053993383),
    (2, 7, 0, 5137682075), (12, 17, 1, 5681728450), (2, 8, 0, 4397431227),
    (12, 18, 1, 4941477602), (2, 9, 0, 3661619196), (12, 19, 1, 4205665571),
    (3, 3, 0, 3746000077), (13, 13, 1, 4290046452), (3, 4, 0, 3077545506),
    (13, 14, 1, 3621591881), (3, 5, 0, 6485852336), (3, 6, 0, 5132864062),
    (13, 16, 1, 5676910437), (3, 7, 0, 4396897763), (13, 17, 1, 4940944138),
    (3, 8, 0, 3662704086), (13, 18, 1, 4206750461), (3, 9, 0, 3013992526),
    (13, 19, 1, 3558038901), (4, 4, 0, 2412278391), (14, 14, 1, 2956324766),
    (4, 5, 0, 5093661075), (4, 6, 0, 4376032957), (14, 16, 1, 4920079332),
    (4, 7, 0, 3661207150), (14, 17, 1, 4205253525), (4, 8, 0, 3014343475),
    (14, 18, 1, 3558389850), (4, 9, 0, 2368158669), (14, 19, 1, 2912205044),
    (5, 5, 0, 10112191759), (5, 6, 0, 8589841055), (5, 7, 0, 7073396593),
    (5, 8, 0, 5730265680), (5, 9, 0, 4387202150), (6, 6, 0, 7081322600),
    (16, 16, 1, 8208880875), (6, 7, 0, 5751064109), (16, 17, 1, 6878622384),
    (6, 8, 0, 4423940520), (16, 18, 1, 5551498795), (6, 9, 0, 3690698695),
    (16, 19, 1, 4818256970), (7, 7, 0, 4427408709), (17, 17, 1, 5554966984),
    (7, 8, 0, 3710178247), (17, 18, 1, 4837736522), (7, 9, 0, 2996928270),
    (17, 19, 1, 4124486545), (8, 8, 0, 2998155927), (18, 18, 1, 4125714202),
    (8, 9, 0, 2368876189), (18, 19, 1, 3496434464), (9, 9, 0, 1741503127),
    (19, 19, 1, 2869061402)]

/-- The distinct local vertex rows after merging equal permutations. -/
def lowerVertexRows : List (List ℕ) := [
    [1, 1], [2, 2, 12], [2, 6, 16],
    [3, 3, 17, 17], [3, 7, 13, 17], [4, 8, 18, 18, 18],
    [5, 5], [6, 6, 12], [7, 7, 13, 13],
    [7, 7, 17, 17], [8, 8, 14, 18, 18], [9, 9, 19, 19, 19, 19]]

def edgeSlack (row : ℕ × ℕ × ℕ × ℤ) : ℤ :=
  let (i, j, chord, cost) := row
  cost + (chord : ℤ) * halfEdgeCharges[20]! - halfEdgeCharges[i]! - halfEdgeCharges[j]!

def vertexCharge (row : List ℕ) : ℤ := (row.map (fun i ↦ halfEdgeCharges[i]!)).sum

/-- All stored coefficients meet the reported minimum slacks and vertex gain. -/
theorem lower_rows_check :
    (lowerEdgeRows.all fun r ↦ decide (1000 ≤ edgeSlack r)) = true ∧
    (lowerVertexRows.all fun r ↦ decide (8674812960 ≤ vertexCharge r)) = true ∧
    (lowerEdgeRows.any fun r ↦ decide (edgeSlack r = 1000)) = true ∧
    (lowerVertexRows.any fun r ↦ decide (vertexCharge r = 8674812960)) = true := by
  decide

theorem lower_edge_slack (row : ℕ × ℕ × ℕ × ℤ) (hr : row ∈ lowerEdgeRows) :
    1000 ≤ edgeSlack row :=
  of_decide_eq_true ((List.all_eq_true.mp lower_rows_check.1) row hr)

theorem lower_vertex_gain (row : List ℕ) (hr : row ∈ lowerVertexRows) :
    8674812960 ≤ vertexCharge row :=
  of_decide_eq_true ((List.all_eq_true.mp lower_rows_check.2.1) row hr)

end LowerDischarging

section OrderedCertificate

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The two opposite columns `(1,s)` and `(s,1)` span exactly the specified
two-coordinate ratio cone when `0 ≤ s < 1`. -/
theorem two_column_decomposition {s a b : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (ha : s * b ≤ a) (hb : s * a ≤ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ a = u + s * v ∧ b = s * u + v := by
  have hd : 0 < 1 - s ^ 2 := by nlinarith
  refine ⟨(a - s * b) / (1 - s ^ 2), (b - s * a) / (1 - s ^ 2),
    div_nonneg (sub_nonneg.mpr ha) hd.le, div_nonneg (sub_nonneg.mpr hb) hd.le, ?_, ?_⟩
  all_goals field_simp; ring

/-- The linear functional of an unnormalized vector of field-label masses. -/
noncomputable def dot (y z : I → ℝ) : ℝ := ∑ i, y i * z i

/-- A fixed label vector lies in the cone generated by the rows of `matrix`. -/
def InRowCone (matrix : J → I → ℝ) (y : I → ℝ) : Prop :=
  ∃ c : J → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ i, y i = ∑ j, c j * matrix j i

theorem dot_mono {y z w : I → ℝ} (hy : ∀ i, 0 ≤ y i) (h : ∀ i, z i ≤ w i) :
    dot y z ≤ dot y w :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hy i)

theorem dot_nonpos_of_rowCone {matrix : J → I → ℝ} {y z : I → ℝ}
    (hc : InRowCone matrix y) (hr : ∀ j, dot (matrix j) z ≤ 0) :
    dot y z ≤ 0 := by
  obtain ⟨c, hn, hy⟩ := hc
  unfold dot at hr ⊢
  simp_rw [hy, sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum]
  exact sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hn j) (hr j)

/-- Rounding the denominator with the endpoint determined by the sign
preserves an upper bound on the varying coefficient. -/
theorem upper_coefficient {delta d D : ℝ} (hl : d - 1 ≤ D) (hh : D ≤ d + 2) :
    delta * D ≤ delta * (if 0 < delta then d + 2 else d - 1) := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hh h.le
  · exact mul_le_mul_of_nonpos_left hl (le_of_not_gt h)

/-- Using upper entries on positive parts and lower entries on negative parts
is sound for both branches of the directed block update. -/
theorem directed_row_update {matrix lo hi P N : I → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP : ∀ i, 0 ≤ P i) (hN : ∀ i, 0 ≤ N i)
    (hl : ∀ i, lo i ≤ matrix i) (hh : ∀ i, matrix i ≤ hi i)
    (hratio : b * dot hi P ≤ a * dot lo N) :
    dot matrix (fun i ↦ P i - (a / b) * N i) ≤ 0 ∧
      dot matrix (fun i ↦ (b / a) * P i - N i) ≤ 0 := by
  have hp : dot matrix P ≤ dot hi P :=
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hh i) (hP i)
  have hn : dot lo N ≤ dot matrix N :=
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hl i) (hN i)
  have h : b * dot matrix P ≤ a * dot matrix N :=
    (mul_le_mul_of_nonneg_left hp hb.le).trans
      (hratio.trans (mul_le_mul_of_nonneg_left hn ha.le))
  constructor
  · have h' : dot matrix P ≤ (a / b) * dot matrix N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm _ b]
      exact h
    unfold dot at h' ⊢
    simp_rw [mul_sub, ← mul_left_comm (a / b), sum_sub_distrib, ← mul_sum, sub_nonpos]
    exact h'
  · have h' : (b / a) * dot matrix P ≤ dot matrix N := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha, mul_comm _ a]
      exact h
    unfold dot at h' ⊢
    simp_rw [mul_sub, ← mul_left_comm (b / a), sum_sub_distrib, ← mul_sum, sub_nonpos]
    exact h'

/-- The ceiling or floor is taken componentwise in a fixed cone, so the
printed update bounds the previous objective against the same mass vector. -/
theorem directed_block_update {matrix lo hi : J → I → ℝ} {y P N : I → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : InRowCone matrix y)
    (hy : ∀ i, 0 ≤ y i) (hP : ∀ i, 0 ≤ P i) (hN : ∀ i, 0 ≤ N i)
    (hl : ∀ j i, lo j i ≤ matrix j i) (hh : ∀ j i, matrix j i ≤ hi j i)
    (hr : ∀ j, b * dot (hi j) P ≤ a * dot (lo j) N) :
    dot y (fun i ↦ P i - N i) ≤ dot y (fun i ↦
      if a ≤ b then -N i + (⌈(a / b) * N i⌉ : ℝ)
      else P i - (⌊(b / a) * P i⌋ : ℝ)) := by
  have hrow j := directed_row_update ha hb hP hN (hl j) (hh j) (hr j)
  have subDot (f g : I → ℝ) :
      dot y (fun i ↦ f i - g i) = dot y f - dot y g := by
    simp [dot, mul_sub, sum_sub_distrib]
  by_cases hab : a ≤ b
  · have hs := dot_nonpos_of_rowCone hc (fun j ↦ (hrow j).1)
    rw [subDot, sub_nonpos] at hs
    simp only [if_pos hab]
    calc
      dot y (fun i ↦ P i - N i) ≤ dot y (fun i ↦ (a / b) * N i - N i) := by
        rw [subDot, subDot]
        exact sub_le_sub_right hs _
      _ ≤ _ := by
        apply dot_mono hy
        intro i
        have hceil := Int.le_ceil ((a / b) * N i)
        linarith
  · have hs := dot_nonpos_of_rowCone hc (fun j ↦ (hrow j).2)
    rw [subDot, sub_nonpos] at hs
    simp only [if_neg hab]
    calc
      dot y (fun i ↦ P i - N i) ≤ dot y (fun i ↦ P i - (b / a) * P i) := by
        rw [subDot, subDot]
        exact sub_le_sub_left hs _
      _ ≤ _ := by
        apply dot_mono hy
        intro i
        have hfloor := Int.floor_le ((b / a) * P i)
        linarith

/-- A finite sequence of updates suffices once all final coefficients
are nonpositive. -/
theorem directed_sweeps_sound {y : I → ℝ} (z : ℕ → I → ℝ) (n : ℕ)
    (hy : ∀ i, 0 ≤ y i) (hstep : ∀ j < n, dot y (z j) ≤ dot y (z (j + 1)))
    (hfinal : ∀ i, z n i ≤ 0) : dot y (z 0) ≤ 0 := by
  have hchain : ∀ k ≤ n, dot y (z 0) ≤ dot y (z k) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hstep k (by omega))
  exact (hchain n le_rfl).trans
    (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy i) (hfinal i))

/-- A nonnegative linear combination of valid source-class rows certifies a
bound on the mean of the class caps. -/
theorem class_dual_bound {p caps : I → ℝ} {rows : J → I → ℝ} {mult : J → ℝ} {bound : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (hmult : ∀ j, 0 ≤ mult j)
    (hrows : ∀ j, 0 ≤ dot p (rows j))
    (hcap : ∀ i, caps i + ∑ j, mult j * rows j i ≤ bound) :
    dot p caps ≤ bound := by
  have hnonnegative : 0 ≤ ∑ j, mult j * dot p (rows j) :=
    sum_nonneg fun j _ ↦ mul_nonneg (hmult j) (hrows j)
  have heq : (∑ j, mult j * dot p (rows j)) =
      ∑ i, p i * ∑ j, mult j * rows j i := by
    simp_rw [dot, mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm]
  calc
    dot p caps ≤ dot p caps + ∑ j, mult j * dot p (rows j) := le_add_of_nonneg_right hnonnegative
    _ = dot p (fun i ↦ caps i + ∑ j, mult j * rows j i) := by
      rw [heq]
      simp [dot, mul_add, sum_add_distrib]
    _ ≤ dot p (fun _ ↦ bound) := dot_mono hp hcap
    _ = bound := by rw [dot, ← sum_mul, hmass, one_mul]

end OrderedCertificate

section ClusterDual

/-- The class IDs are ordered exactly as in the cluster addendum. -/
def cornerClassIds : Array ℕ := #[0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105]

def cornerClassSizes : Array ℕ := #[2, 16, 24, 24, 48, 6, 16, 8, 8, 48, 24, 24, 6, 2]

def clusterCaps : Array ℤ := #[17739915, -35843144, -9099041, -20903339,
  -2451234, -4391626, -18124335, -16660671, -16950732, -2351914, -1180760,
  -17462366, -2581075, -34957706]

def clusterOdds : Array ℕ := #[81375005635, 83840671746, 86414446420, 89098697266]

structure DirectedClassComparison where
  source : Fin 14
  target : Fin 14
  agreements : Fin 4
  multiplier : ℕ

/-- The 13 comparisons with a nonzero multiplier, with compact class indices. -/
def clusterComparisons : Array DirectedClassComparison := #[
  ⟨0, 1, 0, 479811910⟩, ⟨2, 1, 2, 65159459⟩, ⟨3, 6, 0, 266869701⟩,
  ⟨4, 5, 2, 15655155⟩, ⟨4, 7, 1, 119025901⟩, ⟨4, 11, 0, 376318382⟩,
  ⟨6, 13, 0, 66350545⟩, ⟨9, 8, 2, 121346389⟩, ⟨9, 2, 3, 181229300⟩,
  ⟨9, 3, 2, 480618257⟩, ⟨9, 12, 1, 4791849⟩, ⟨10, 9, 1, 95902556⟩,
  ⟨10, 4, 2, 74057381⟩]

def clusterComparison (j : Fin 13) : DirectedClassComparison :=
  clusterComparisons[j.val]'(by exact j.isLt)

def classCoefficient (j : Fin 13) (i : Fin 14) : ℚ :=
  let e := clusterComparison j
  (if i.val = e.target.val then 1 / (cornerClassSizes[i.val]! : ℚ) else 0) -
  (if i.val = e.source.val then (clusterOdds[e.agreements.val]! : ℚ) /
    (10 ^ 12 * (cornerClassSizes[i.val]! : ℚ)) else 0)

def classCap (i : Fin 14) : ℚ := (clusterCaps[i.val]! : ℚ) / 10 ^ 12

def classMultiplier (j : Fin 13) : ℚ := ((clusterComparison j).multiplier : ℚ) / 10 ^ 12

def physicalError : ℚ :=
  78725621621704388589316255642395019472672386363409007813492129596031418115289537017606090915491369 /
  1452074157428140216870310613323404474018400566325036162913019608182291992386994176000000000000000000000000000000

def zeroModeMass : ℚ := 8943787728743670589 / 8943788333028500000
def residualUpper : ℚ := -1782 / 10 ^ 9
def squaredMagnetizationLower : ℚ := 178 / 10 ^ 8

theorem class_size_total : cornerClassSizes.toList.sum = 2 ^ 8 := by decide

theorem checked_field_count : 14 * 2 ^ 18 = (3670016 : ℕ) := by decide

set_option maxHeartbeats 2000000 in
theorem cluster_class_arithmetic (i : Fin 14) :
    classCap i + ∑ j, classMultiplier j * classCoefficient j i ≤ residualUpper - physicalError := by
  fin_cases i <;>
    norm_num [classCap, classMultiplier, classCoefficient, clusterComparison, clusterComparisons,
      clusterCaps, cornerClassSizes, clusterOdds, residualUpper, physicalError,
      Fin.sum_univ_succ]

/-- The frozen ordered certificate bounds the residual from the class cap and
source-odds hypotheses on any probability vector of class masses. -/
theorem cluster_residual_le (p : Fin 14 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmass : ∑ i, p i = 1) (residual : ℝ)
    (hcap : residual ≤ dot p (fun i ↦ (classCap i : ℝ)) + (physicalError : ℝ))
    (hsource : ∀ j, 0 ≤ dot p (fun i ↦ (classCoefficient j i : ℝ))) :
    residual ≤ (residualUpper : ℝ) := by
  have h := class_dual_bound hp hmass
    (caps := fun i ↦ (classCap i : ℝ))
    (mult := fun j ↦ (classMultiplier j : ℝ))
    (bound := (residualUpper : ℝ) - (physicalError : ℝ))
    (fun j ↦ by
      rw [classMultiplier, Rat.cast_div]
      positivity)
    hsource
    (fun i ↦ by
      have hi := cluster_class_arithmetic i
      exact_mod_cast hi)
  linarith

/-- Once the infrared and plus-state comparisons are supplied, the verified
residual bound gives the strict squared-magnetization margin. -/
theorem cluster_magnetization_sq_lower {m q residual : ℝ}
    (hr : residual ≤ (residualUpper : ℝ))
    (hir : 0 ≤ residual + (zeroModeMass : ℝ) * q) (hq : q ≤ m ^ 2) :
    (squaredMagnetizationLower : ℝ) < m ^ 2 := by
  have hpos : 0 < (zeroModeMass : ℝ) := by norm_num [zeroModeMass]
  have hmargin : (residualUpper : ℝ) + (zeroModeMass : ℝ) *
      (squaredMagnetizationLower : ℝ) < 0 := by
    norm_num [residualUpper, zeroModeMass, squaredMagnetizationLower]
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left (hq.trans h) hpos.le
  linarith

end ClusterDual

/-- The threshold definition used for the plus-state magnetization. -/
noncomputable def criticalCoupling (magnetization : ℝ → ℝ) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ 0 < magnetization K}

theorem criticalCoupling_le_of_ordered {magnetization : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hpos : 0 < magnetization K) :
    criticalCoupling magnetization ≤ K := by
  apply csInf_le
  · exact ⟨0, fun _ hx ↦ hx.1⟩
  · exact ⟨hK, hpos⟩

/-- Conditional critical interval. The high-temperature infinite-volume bound
and the ordered-side infrared and plus-state comparisons are supplied by the
caller. The field caps and source-class comparisons are supplied at the level
where the ordered program uses them. -/
theorem conditional_critical_interval
    (magnetization : ℝ → ℝ) (p : Fin 14 → ℝ) (q residual : ℝ)
    (hlower : coupling (certifiedWeight : ℝ) ≤ criticalCoupling magnetization)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (hcap : residual ≤ dot p (fun i ↦ (classCap i : ℝ)) + (physicalError : ℝ))
    (hsource : ∀ j, 0 ≤ dot p (fun i ↦ (classCoefficient j i : ℝ)))
    (hir : 0 ≤ residual + (zeroModeMass : ℝ) * q)
    (hmag : let K := Real.log (upperRatio : ℝ) / 2
      0 ≤ magnetization K ∧ q ≤ (magnetization K) ^ 2) :
    (lowerEndpoint : ℝ) < criticalCoupling magnetization ∧
      criticalCoupling magnetization < (upperEndpoint : ℝ) := by
  refine ⟨strict_lower_comparison.trans_le hlower, ?_⟩
  have hsq := cluster_magnetization_sq_lower
    (cluster_residual_le p hp hmass residual hcap hsource) hir hmag.2
  have hd : 0 < (squaredMagnetizationLower : ℝ) := by norm_num [squaredMagnetizationLower]
  have hpos : 0 < magnetization (Real.log (upperRatio : ℝ) / 2) := by
    by_contra! h
    have hz := le_antisymm h hmag.1
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    exact (not_lt_of_ge hd.le) hsq
  have hK : 0 ≤ Real.log (upperRatio : ℝ) / 2 :=
    div_nonneg (Real.log_nonneg (by norm_num [upperRatio])) (by norm_num)
  exact (criticalCoupling_le_of_ordered hK hpos).trans_lt strict_upper_comparison

#print axioms lower_rows_check
#print axioms extended_panel_lower_bound
#print axioms directed_block_update
#print axioms cluster_class_arithmetic
#print axioms conditional_critical_interval

end IsingCritical
