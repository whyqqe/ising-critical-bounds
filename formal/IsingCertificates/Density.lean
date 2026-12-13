import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Ising.Scales

open scoped BigOperators

/-- Greedily strip a terminal interval whenever the rightmost index is bad.
The finite prefix error covers the indices where witnesses are unavailable. -/
theorem prefix_density (P : ℕ → Prop) [DecidablePred P] {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (j₀ : ℕ)
    (hcover : ∀ j, j₀ ≤ j → ¬P j → ∃ a ≤ j,
      δ * ((j + 1 - a : ℕ) : ℝ) ≤ (((Finset.Ico a (j + 1)).filter P).card : ℝ)) :
    ∀ N : ℕ, δ * (N : ℝ) ≤ (((Finset.range N).filter P).card : ℝ) + δ * j₀ := by
  have hpartition (a N : ℕ) (haN : a ≤ N) :
      ((Finset.range N).filter P).card =
        ((Finset.range a).filter P).card + ((Finset.Ico a N).filter P).card := by
    have heq : Finset.range N = Finset.range a ∪ Finset.Ico a N := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [heq, Finset.filter_union, Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro i hi h'i
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have h'i' := (Finset.mem_Ico.mp (Finset.mem_filter.mp h'i).1).1
    omega
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N ≤ j₀
    · have hcast : (N : ℝ) ≤ j₀ := by exact_mod_cast hN
      have hnonneg : 0 ≤ (((Finset.range N).filter P).card : ℝ) := by positivity
      linarith only [mul_le_mul_of_nonneg_left hcast hδ, hnonneg]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have hlarge : j₀ ≤ j := by omega
      suffices ∃ a ≤ j,
          δ * ((j + 1 - a : ℕ) : ℝ) ≤ (((Finset.Ico a (j + 1)).filter P).card : ℝ) by
        obtain ⟨a, haj, hlocal⟩ := this
        have hNa : a ≤ j + 1 := by omega
        have hcount := hpartition a (j + 1) hNa
        have hprev := ih a (by omega)
        have hsize : ((j + 1 - a : ℕ) : ℝ) + a = ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + 1 - a + a = j + 1)
        rw [hcount, Nat.cast_add, ← hsize, mul_add]
        linarith only [hprev, hlocal]
      by_cases hj : P j
      · refine ⟨j, le_rfl, ?_⟩
        have hfilter : ({j} : Finset ℕ).filter P = {j} :=
          Finset.filter_eq_self.mpr (by simpa)
        simpa [Nat.Ico_succ_singleton, hfilter] using hδ₁
      · exact hcover j hlarge hj

/-- Quantitative density from the witnesses obtained from the dyadic convolution.
The hypotheses are the two slope bounds and the infrared upper envelope for
`log₂(X (2^j) / 2^(3j/2))`, with a common nonnegative additive error. -/
theorem density_of_witness (y : ℕ → ℝ) {θ C Q : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 1 / 2)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (j₀ : ℕ)
    (hupper : ∀ i j : ℕ, i ≤ j → y j ≤ y i + ((j : ℝ) - i) / 2 + C)
    (hlower : ∀ i j : ℕ, i ≤ j → y i - 3 * ((j : ℝ) - i) / 2 ≤ y j)
    (henvelope : ∀ j : ℕ, y j ≤ (j : ℝ) / 2 + C)
    (hwitness : ∀ j : ℕ, j₀ ≤ j → ∃ k ≤ j + 2,
      -Q ≤ y j + y k - θ * ((j : ℝ) - k)) :
    ∀ N : ℕ,
      let δ := (2 * θ + 2 * θ / 3) / (1 + 2 * θ)
      δ * (N : ℝ) ≤ (((Finset.range N).filter (fun j => -(Q + C + 3) ≤ y j)).card : ℝ) + δ * j₀ := by
  let δ := (2 * θ + 2 * θ / 3) / (1 + 2 * θ)
  have hden : 0 < 1 + 2 * θ := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ hden).mpr
    linarith
  refine prefix_density (fun j => -(Q + C + 3) ≤ y j) hδ hδ₁ j₀ ?_
  intro j hj hjbad
  have hjlt := lt_of_not_ge hjbad
  obtain ⟨k, hkj₂, hwy⟩ := hwitness j hj
  have hkj : k < j := by
    by_contra! hjk
    have hslope := hupper j k hjk
    have hb' : (k : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast hkj₂
    have hb : (k : ℝ) - j ≤ 2 := by linarith only [hb']
    have hmul := mul_le_mul_of_nonneg_left hb hθ.le
    linarith only [hslope, hb, hmul, hjlt, hwy, hθ₂, hC, hQ]
  let d : ℝ := (j : ℝ) - k
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hkj)
  have hy : C + 3 + θ * d ≤ y k := by dsimp [d]; linarith only [hwy, hjlt]
  let l := ⌊2 * θ * d⌋₊
  let r := ⌊2 * θ * d / 3⌋₊ + 2
  have hl : (l : ℝ) ≤ 2 * θ * d := Nat.floor_le (by positivity)
  have hr : (r : ℝ) ≤ 2 * θ * d / 3 + 2 := by
    dsimp [r]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2 * θ * d / 3 by positivity)]
  have hlower_l : 2 * θ * d < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlower_r : 2 * θ * d / 3 + 1 < (r : ℝ) := by
    dsimp [r]
    push_cast
    linarith [Nat.lt_floor_add_one (2 * θ * d / 3)]
  have hlk : l ≤ k := by
    have hcast : (l : ℝ) ≤ k := by linarith only [hl, hy, henvelope k]
    exact_mod_cast hcast
  let a := k - l
  let b := min j (k + r)
  have hak : a ≤ k := Nat.sub_le ..
  have hbk : k ≤ b := le_min hkj.le (by omega)
  have hbj : b ≤ j := min_le_left ..
  have hacast : (a : ℝ) = (k : ℝ) - l := Nat.cast_sub hlk
  refine ⟨a, hak.trans hkj.le, ?_⟩
  have hsub : Finset.Ico a (b + 1) ⊆
      (Finset.Ico a (j + 1)).filter (fun i => -(Q + C + 3) ≤ y i) := by
    intro i hi
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
    have hib' : i ≤ b := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hai, by omega⟩, ?_⟩
    by_cases hik : i ≤ k
    · have hh := hupper i k hik
      have hai' : (a : ℝ) ≤ i := by exact_mod_cast hai
      linarith only [hh, hy, hl, hacast, hai', hC, hQ]
    · have hh := hlower k i (by omega)
      have hir : i ≤ k + r := hib'.trans (min_le_right ..)
      have hir' : (i : ℝ) ≤ k + r := by exact_mod_cast hir
      linarith only [hh, hy, hr, hir', hC, hQ]
  have hsized : ((Finset.Ico a (b + 1)).card : ℝ) ≤
      (((Finset.Ico a (j + 1)).filter (fun i => -(Q + C + 3) ≤ y i)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  apply le_trans _ hsized
  rw [Nat.card_Ico, Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega : a ≤ j + 1), Nat.cast_add, Nat.cast_one]
  by_cases hjkr : j ≤ k + r
  · change δ * ((j : ℝ) + 1 - a) ≤ (↑(min j (k + r)) : ℝ) + 1 - a
    rw [min_eq_left hjkr]
    have h₁ : (a : ℝ) ≤ j := by exact_mod_cast hak.trans hkj.le
    calc
      _ ≤ 1 * ((j : ℝ) + 1 - a) := mul_le_mul_of_nonneg_right hδ₁ (by linarith)
      _ = _ := by ring
  · have hbj' : b = k + r := min_eq_right (by omega)
    rw [hbj', Nat.cast_add, hacast]
    have hfactor : δ * (1 + 2 * θ) = 2 * θ + 2 * θ / 3 := (div_mul_cancel₀ _ hden.ne')
    calc
      _ ≤ δ * ((1 + 2 * θ) * d + 1) := by
        apply mul_le_mul_of_nonneg_left _ hδ
        dsimp [d] at hl ⊢
        linarith only [hl]
      _ = (2 * θ + 2 * θ / 3) * d + δ := by
        rw [mul_add, ← mul_assoc, hfactor, mul_one]
      _ ≤ _ := by linarith only [hlower_l, hlower_r, hδ₁]

/-- Extract a witness from the dyadic convolution by reserving a summable
geometric factor of rate `1 / 2 - θ`. -/
theorem witness_of_dyadic_convolution (y : ℕ → ℝ) {θ L : ℝ} (hθ₂ : θ < 1 / 2)
    (hL : 0 < L) (j₀ : ℕ)
    (hconv : ∀ j : ℕ, j₀ ≤ j → 1 ≤ L * ∑ k ∈ Finset.range (j + 3),
      (2 : ℝ) ^ (y j + y k - ((j : ℝ) - k) / 2)) :
    ∃ Q ≥ 0, ∀ j : ℕ, j₀ ≤ j → ∃ k ≤ j + 2,
      -Q ≤ y j + y k - θ * ((j : ℝ) - k) := by
  let e : ℝ := 1 / 2 - θ
  have he : 0 < e := sub_pos.mpr hθ₂
  let q := (2 : ℝ) ^ (-e)
  let W := (2 : ℝ) ^ (2 * e)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    dsimp [q]
    rw [← Real.rpow_zero 2]
    exact (Real.rpow_lt_rpow_left_iff (by norm_num)).2 (neg_neg_of_pos he)
  have hW : 0 < W := by dsimp [W]; positivity
  let B := W * (1 - q)⁻¹
  have hB : 0 < B := mul_pos hW (inv_pos.mpr (sub_pos.mpr hq₁))
  let T := max 1 (2 * L * B)
  have hT₁ : 1 ≤ T := le_max_left ..
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  let Q := Real.logb 2 T
  have hQ : 0 ≤ Q := Real.logb_nonneg (by norm_num) hT₁
  have hpow : (2 : ℝ)^(-Q) = T⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hT]
  refine ⟨Q, hQ, ?_⟩
  intro j hj
  by_contra hnone
  have hsum_geom : (∑ k ∈ Finset.range (j + 3), q^(j + 2 - k)) ≤ (1 - q)⁻¹ := by
    have hreflect := Finset.sum_range_reflect (fun i : ℕ => q^i) (j + 3)
    simp only [show j + 3 - 1 = j + 2 by omega] at hreflect
    rw [hreflect, ← tsum_geometric_of_lt_one hq.le hq₁]
    exact (summable_geometric_of_lt_one hq.le hq₁).sum_le_tsum _ fun _ _ => by positivity
  have hsum : (∑ k ∈ Finset.range (j + 3), (2 : ℝ) ^ (y j + y k - ((j : ℝ) - k) / 2)) ≤ T⁻¹ * B := by
    calc
      _ ≤ ∑ k ∈ Finset.range (j + 3), (T⁻¹ * W) * q^(j + 2 - k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkj : k ≤ j + 2 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
        have hw : y j + y k - θ * ((j : ℝ) - k) ≤ -Q :=
          (lt_of_not_ge fun hh => hnone ⟨k, hkj, hh⟩).le
        have hexp : y j + y k - ((j : ℝ) - k) / 2 =
            (y j + y k - θ * ((j : ℝ) - k)) + (2 * e + (-e) * ((j + 2 - k : ℕ) : ℝ)) := by
          rw [Nat.cast_sub hkj]
          push_cast
          dsimp [e]
          ring
        rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          Real.rpow_mul_natCast (by norm_num)]
        rw [mul_assoc, ← hpow]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hw)
          (mul_nonneg hW.le (pow_nonneg hq.le _))
      _ = (T⁻¹ * W) * ∑ k ∈ Finset.range (j + 3), q^(j + 2 - k) := by rw [Finset.mul_sum]
      _ ≤ T⁻¹ * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_geom hW.le)
          (inv_nonneg.mpr hT.le)
  have hsmall : (2 * L * B) / T ≤ 1 := by
    apply (div_le_iff₀ hT).mpr
    simpa only [one_mul] using (le_max_right 1 (2 * L * B))
  have hdenom : L * (T⁻¹ * B) ≤ 1 / 2 := by
    rw [div_eq_mul_inv] at hsmall
    linarith only [hsmall]
  have hmain := (hconv j hj).trans (mul_le_mul_of_nonneg_left hsum hL.le)
  linarith only [hmain, hdenom]

/-- For every `0 < δ < 2/3`, a fixed threshold has at least `δ` lower density
under the scalar dyadic hypotheses. The prefix estimate displays the finite
error term explicitly. -/
theorem density_of_dyadic_convolution (y : ℕ → ℝ) {δ C L : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ < 2 / 3) (hC : 0 ≤ C) (hL : 0 < L) (j₀ : ℕ)
    (hupper : ∀ i j : ℕ, i ≤ j → y j ≤ y i + ((j : ℝ) - i) / 2 + C)
    (hlower : ∀ i j : ℕ, i ≤ j → y i - 3 * ((j : ℝ) - i) / 2 ≤ y j)
    (henvelope : ∀ j : ℕ, y j ≤ (j : ℝ) / 2 + C)
    (hconv : ∀ j : ℕ, j₀ ≤ j → 1 ≤ L * ∑ k ∈ Finset.range (j + 3),
      (2 : ℝ) ^ (y j + y k - ((j : ℝ) - k) / 2)) :
    ∃ D ≥ 0, ∀ N : ℕ,
      δ * (N : ℝ) ≤ (((Finset.range N).filter (fun j => -D ≤ y j)).card : ℝ) + δ * j₀ := by
  let θ := 3 * δ / (8 - 6 * δ)
  have hden : 0 < 8 - 6 * δ := by linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₂ : θ < 1 / 2 := by
    apply (div_lt_iff₀ hden).2
    linarith
  have hθeq : θ * (8 - 6 * δ) = 3 * δ := div_mul_cancel₀ _ hden.ne'
  have hδeq : (2 * θ + 2 * θ / 3) / (1 + 2 * θ) = δ := by
    apply (div_eq_iff (by positivity : 1 + 2 * θ ≠ 0)).2
    linarith only [hθeq]
  obtain ⟨Q, hQ, hwitness⟩ := witness_of_dyadic_convolution y hθ₂ hL j₀ hconv
  refine ⟨Q + C + 3, by positivity, ?_⟩
  intro N
  have hbound := density_of_witness y hθ hθ₂ hC hQ j₀ hupper hlower henvelope hwitness N
  dsimp only at hbound
  rw [hδeq] at hbound
  exact hbound

end Ising.Scales

#print axioms Ising.Scales.prefix_density
#print axioms Ising.Scales.density_of_witness
#print axioms Ising.Scales.density_of_dyadic_convolution
