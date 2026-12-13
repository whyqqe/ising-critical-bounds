import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped BigOperators
open Filter

namespace Ising.Scales

/-- Scalar inputs for the three-dimensional susceptibility argument.
`X` is the truncated susceptibility and `g` the axial two-point function. -/
structure Inputs (X g : ℕ → ℝ) (K : ℝ) (n₀ : ℕ) : Prop where
  constant_ge_one : 1 ≤ K
  susceptibility_ge_one : ∀ n, 1 ≤ X n
  susceptibility_mono : Monotone X
  axial_nonneg : ∀ n, 0 ≤ g n
  infrared : ∀ k, g k ≤ K / ((k : ℝ) + 1)
  sliding : ∀ s k : ℕ, 1 ≤ s → s ≤ k → X k ≤ K * ((k : ℝ) / s)^2 * X s
  axial_mass : ∀ k : ℕ, 1 ≤ k → g k ≤ K * X k / (k : ℝ)^3
  second_moment : ∀ R : ℕ,
    (∑ k ∈ Finset.range (4 * R + 1), ((k : ℝ) + 2)^2 * g k) ≤ K * X (4 * R)
  two_point : ∀ R : ℕ, n₀ ≤ R →
    1 ≤ K * g R * (X (4 * R) + R * ∑ k ∈ Finset.range (4 * R + 1), ((k : ℝ) + 2) * g k)

noncomputable def rho (X : ℕ → ℝ) (s : ℕ) : ℝ := X s / (s : ℝ)^2

theorem rho_pos {X g : ℕ → ℝ} {K : ℝ} {n₀ s : ℕ} (h : Inputs X g K n₀)
    (hs : 1 ≤ s) : 0 < rho X s := by
  apply div_pos (lt_of_lt_of_le zero_lt_one (h.susceptibility_ge_one s))
  have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  positivity

theorem axial_at_two_scales {X g : ℕ → ℝ} {K : ℝ} {n₀ s k : ℕ}
    (h : Inputs X g K n₀) (hs : 1 ≤ s) (hsk : s ≤ k) :
    g k ≤ K^2 * rho X s / (k : ℝ) := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (hs.trans hsk)
  have hK : 0 ≤ K := zero_le_one.trans h.constant_ge_one
  calc
    g k ≤ K * X k / (k : ℝ)^3 := h.axial_mass k (hs.trans hsk)
    _ ≤ K * (K * ((k : ℝ) / s)^2 * X s) / (k : ℝ)^3 := by
      gcongr
      exact h.sliding s k hs hsk
    _ = K^2 * rho X s / (k : ℝ) := by
      unfold rho
      field_simp

private theorem sum_filter_le_const {N m : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ k, P k → k < m)
    (hterm : ∀ k, P k → f k ≤ c) :
    (∑ k ∈ (Finset.range N).filter P, f k) ≤ (m : ℝ) * c := by
  have hsub : (Finset.range N).filter P ⊆ Finset.range m := by
    intro k hk
    exact Finset.mem_range.mpr (hbound k (Finset.mem_filter.mp hk).2)
  calc
    _ ≤ ∑ _k ∈ (Finset.range N).filter P, c :=
      Finset.sum_le_sum fun k hk => hterm k (Finset.mem_filter.mp hk).2
    _ = (((Finset.range N).filter P).card : ℝ) * c := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show ((Finset.range N).filter P).card ≤ m by
        simpa only [Finset.card_range] using Finset.card_le_card hsub)) hc

/-- Three-way split of the axial first moment at an integer `s` and a real `t`. -/
theorem split_axial_sum {X g : ℕ → ℝ} {K t : ℝ} {n₀ s R : ℕ}
    (h : Inputs X g K n₀) (hs : 1 ≤ s) (hst : (s : ℝ) ≤ t) :
    (∑ k ∈ Finset.range (4 * R + 1), ((k : ℝ) + 2) * g k) ≤
      4 * K * s + 6 * K^2 * rho X s * t + K * X (4 * R) / t := by
  classical
  let I := Finset.range (4 * R + 1)
  let f (k : ℕ) := ((k : ℝ) + 2) * g k
  have hK : 0 ≤ K := zero_le_one.trans h.constant_ge_one
  have hρ := rho_pos h hs
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (hs'.trans hst)
  have hsplit : (∑ k ∈ I, f k) =
      (∑ k ∈ I.filter (fun k => k ≤ s), f k) +
      (∑ k ∈ I.filter (fun k => s < k ∧ (k : ℝ) ≤ t), f k) +
      (∑ k ∈ I.filter (fun k : ℕ => t < (k : ℝ)), f k) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hks : k ≤ s
    · have hkt : (k : ℝ) ≤ t := (by exact_mod_cast hks : (k : ℝ) ≤ s).trans hst
      simp [hks, not_lt_of_ge hks, not_lt_of_ge hkt]
    · have hsk := Nat.lt_of_not_ge hks
      by_cases hkt : (k : ℝ) ≤ t
      · simp [hks, hsk, hkt, not_lt_of_ge hkt]
      · simp [hks, hkt, lt_of_not_ge hkt]
  have hlo : (∑ k ∈ I.filter (fun k => k ≤ s), f k) ≤ 4 * K * s := by
    calc
      _ ≤ ((s + 1 : ℕ) : ℝ) * (2 * K) := by
        apply sum_filter_le_const (by positivity) (fun _ hk => Nat.lt_succ_of_le hk)
        intro k _
        have hk : (0 : ℝ) ≤ k := by positivity
        calc
          f k ≤ ((k : ℝ) + 2) * (K / ((k : ℝ) + 1)) := by
            dsimp [f]
            gcongr
            exact h.infrared k
          _ = (((k : ℝ) + 2) / ((k : ℝ) + 1)) * K := by ring
          _ ≤ 2 * K := by
            gcongr
            apply (div_le_iff₀ (by positivity)).mpr
            linarith
      _ ≤ _ := by push_cast; nlinarith [mul_nonneg hK (sub_nonneg.mpr hs')]
  have hmid : (∑ k ∈ I.filter (fun k => s < k ∧ (k : ℝ) ≤ t), f k) ≤
      6 * K^2 * rho X s * t := by
    calc
      _ ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) * (3 * K^2 * rho X s) := by
        apply sum_filter_le_const (by positivity)
        · intro k hk
          exact Nat.lt_succ_of_le ((Nat.le_floor_iff ht.le).mpr hk.2)
        · intro k hk
          have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hs.trans hk.1.le
          calc
            f k ≤ ((k : ℝ) + 2) * (K^2 * rho X s / k) := by
              dsimp [f]
              gcongr
              exact axial_at_two_scales h hs hk.1.le
            _ = (((k : ℝ) + 2) / k) * (K^2 * rho X s) := by ring
            _ ≤ 3 * (K^2 * rho X s) := by
              gcongr
              apply (div_le_iff₀ (by linarith)).mpr
              linarith
            _ = _ := by ring
      _ ≤ (2 * t) * (3 * K^2 * rho X s) := by
        gcongr
        push_cast
        linarith [Nat.floor_le ht.le]
      _ = _ := by ring
  have htail : (∑ k ∈ I.filter (fun k : ℕ => t < (k : ℝ)), f k) ≤ K * X (4 * R) / t := by
    calc
      _ ≤ ∑ k ∈ I.filter (fun k : ℕ => t < (k : ℝ)), ((k : ℝ) + 2)^2 * g k / t := by
        apply Finset.sum_le_sum
        intro k hk
        have hkt := (Finset.mem_filter.mp hk).2
        have hg := h.axial_nonneg k
        apply (le_div_iff₀ ht).mpr
        dsimp [f]
        have hprod := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 2) hg)
          (show 0 ≤ (k : ℝ) + 2 - t by linarith)
        nlinarith only [hprod]
      _ ≤ ∑ k ∈ I, ((k : ℝ) + 2)^2 * g k / t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        intro k _ _
        have := h.axial_nonneg k
        positivity
      _ = (∑ k ∈ I, ((k : ℝ) + 2)^2 * g k) / t := by rw [div_eq_mul_inv, Finset.sum_mul]; simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (h.second_moment R) ht.le
  change (∑ k ∈ I, f k) ≤ _
  rw [hsplit]
  linarith only [hlo, hmid, htail]

/-- The balanced cutoff makes the first moment proportional to
`s + sqrt (rho X s * X R)`.  The same factor controls `X (4 * R) / R`. -/
theorem two_scale_product {X g : ℕ → ℝ} {K : ℝ} {n₀ s R : ℕ}
    (h : Inputs X g K n₀) (hs : 1 ≤ s) (hsR : s ≤ R) (hn : n₀ ≤ R) :
    (R : ℝ)^2 ≤ 64 * K^4 * X R * (s + Real.sqrt (rho X s * X R)) := by
  have hK₁ := h.constant_ge_one
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hR : (0 : ℝ) < R := by exact_mod_cast hs.trans hsR
  have hX : 0 < X R := zero_lt_one.trans_le (h.susceptibility_ge_one R)
  have hX₄ : 0 < X (4 * R) := zero_lt_one.trans_le (h.susceptibility_ge_one (4 * R))
  let ρ := rho X s
  have hρ : 0 < ρ := rho_pos h hs
  let t := Real.sqrt (X R / ρ)
  let z := Real.sqrt (ρ * X R)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hz : 0 < z := Real.sqrt_pos.2 (by positivity)
  have ht₂ : t^2 = X R / ρ := Real.sq_sqrt (by positivity)
  have hz₂ : z^2 = ρ * X R := Real.sq_sqrt (by positivity)
  have hρs : ρ * (s : ℝ)^2 = X s := by
    dsimp [ρ, rho]
    field_simp
  have hst : (s : ℝ) ≤ t := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) ht.le
    rw [ht₂]
    apply (le_div_iff₀ hρ).mpr
    rw [mul_comm, hρs]
    exact h.susceptibility_mono hsR
  have hzt : ρ * t = z := by
    apply (sq_eq_sq₀ (by positivity) hz.le).mp
    calc
      (ρ * t)^2 = ρ^2 * t^2 := by ring
      _ = z^2 := by rw [ht₂, hz₂]; field_simp
  have hXt : X R / t = z := by
    apply (div_eq_iff ht.ne').mpr
    rw [← hzt, mul_assoc, ← pow_two, ht₂]
    field_simp
  have hR4 : R ≤ 4 * R := by omega
  have hs4 : s ≤ 4 * R := hsR.trans hR4
  have h₄a : X (4 * R) ≤ 16 * K * X R := by
    refine (h.sliding R (4 * R) (hs.trans hsR) hR4).trans_eq ?_
    push_cast
    field_simp
    ring
  have h₄b : X (4 * R) ≤ 16 * K * (ρ * (R : ℝ)^2) := by
    refine (h.sliding s (4 * R) hs hs4).trans_eq ?_
    push_cast
    dsimp [ρ, rho]
    field_simp
    ring
  have h₄ : X (4 * R) ≤ 16 * K * (R * z) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
    calc
      X (4 * R)^2 ≤ (16 * K * X R) * (16 * K * (ρ * (R : ℝ)^2)) := by
        rw [pow_two]
        gcongr
      _ = (16 * K * ((R : ℝ) * z))^2 := by
        simp only [mul_pow, hz₂]
        ring
  let A := ∑ k ∈ Finset.range (4 * R + 1), ((k : ℝ) + 2) * g k
  have hA_nonneg : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro k _
    have := h.axial_nonneg k
    positivity
  have hA : A ≤ 4 * K * s + 22 * K^2 * z := by
    calc
      A ≤ 4 * K * s + 6 * K^2 * ρ * t + K * X (4 * R) / t := split_axial_sum h hs hst
      _ ≤ 4 * K * s + 6 * K^2 * ρ * t + K * (16 * K * X R) / t := by gcongr
      _ = 4 * K * s + 22 * K^2 * z := by
        rw [show 6 * K^2 * ρ * t = 6 * K^2 * (ρ * t) by ring, hzt,
          show K * (16 * K * X R) / t = 16 * K^2 * (X R / t) by ring, hXt]
        ring
  have hKR := mul_nonneg (sub_nonneg.mpr hK₁) hK.le
  have hAZ : X (4 * R) + R * A ≤ (R : ℝ) * (64 * K^2 * (s + z)) := by
    calc
      _ ≤ 16 * K * ((R : ℝ) * z) + R * (4 * K * s + 22 * K^2 * z) := by gcongr
      _ = (R : ℝ) * ((4 * K) * s + (16 * K + 22 * K^2) * z) := by ring
      _ ≤ (R : ℝ) * (64 * K^2 * s + 64 * K^2 * z) := by
        gcongr <;> nlinarith only [hKR, hK, sq_nonneg K]
      _ = _ := by ring
  have hD : 1 ≤ K * g R * (X (4 * R) + R * A) := h.two_point R hn
  have hmain : 1 ≤ K * (K * X R / (R : ℝ)^3) * ((R : ℝ) * (64 * K^2 * (s + z))) := by
    apply hD.trans
    have hw := h.axial_mass R (hs.trans hsR)
    have hg := h.axial_nonneg R
    gcongr
  have halg : K * (K * X R / (R : ℝ)^3) * ((R : ℝ) * (64 * K^2 * (s + z))) =
      (64 * K^4 * X R * (s + z)) / (R : ℝ)^2 := by
    field_simp
  rw [halg] at hmain
  simpa using (le_div_iff₀ (by positivity : 0 < (R : ℝ)^2)).mp hmain

/-- Polynomial form of the quantitative two-scale lower bound. -/
theorem two_scale {X g : ℕ → ℝ} {K : ℝ} {n₀ s R : ℕ}
    (h : Inputs X g K n₀) (hs : 1 ≤ s) (hsR : s ≤ R) (hn : n₀ ≤ R) :
    (R : ℝ)^2 ≤ 128 * K^4 * X R * s ∨
    (R : ℝ)^4 ≤ (128 * K^4)^2 * rho X s * (X R)^3 := by
  have hK : 0 < K := zero_lt_one.trans_le h.constant_ge_one
  have hX : 0 < X R := zero_lt_one.trans_le (h.susceptibility_ge_one R)
  have hρ := rho_pos h hs
  have hz : 0 ≤ Real.sqrt (rho X s * X R) := Real.sqrt_nonneg _
  have hmain := two_scale_product h hs hsR hn
  by_cases hfirst : (R : ℝ)^2 ≤ 128 * K^4 * X R * s
  · exact Or.inl hfirst
  right
  have hsecond : (R : ℝ)^2 ≤ 128 * K^4 * X R * Real.sqrt (rho X s * X R) := by
    linarith only [hmain, lt_of_not_ge hfirst]
  calc
    (R : ℝ)^4 = ((R : ℝ)^2)^2 := by ring
    _ ≤ (128 * K^4 * X R * Real.sqrt (rho X s * X R))^2 := by gcongr
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

/-- The explicit two-scale lower bound in minimum form. -/
theorem two_scale_min {X g : ℕ → ℝ} {K : ℝ} {n₀ s R : ℕ}
    (h : Inputs X g K n₀) (hs : 1 ≤ s) (hsR : s ≤ R) (hn : n₀ ≤ R) :
    min ((R : ℝ)^2 / (128 * K^4 * s))
      (((R : ℝ)^4 / ((128 * K^4)^2 * rho X s)) ^ (1 / 3 : ℝ)) ≤ X R := by
  have hK : 0 < K := zero_lt_one.trans_le h.constant_ge_one
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hρ := rho_pos h hs
  have hX : 0 ≤ X R := zero_le_one.trans (h.susceptibility_ge_one R)
  rcases two_scale h hs hsR hn with hfirst | hsecond
  · apply (min_le_left ..).trans
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hfirst
  · apply (min_le_right ..).trans
    apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hX
    rw [← Real.rpow_mul_natCast (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
      Real.rpow_one]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsecond

private theorem norm_cube (R : ℕ) : (((R : ℝ) ^ (4 / 3 : ℝ)) : ℝ)^3 = (R : ℝ)^4 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg R)]
  have h : (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) := by norm_num
  rw [h, Real.rpow_natCast]

private theorem eventually_nat_sq_ge (x : ℝ) : ∀ᶠ R : ℕ in atTop, x ≤ (R : ℝ)^2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max x 1)
  filter_upwards [eventually_ge_atTop N] with R hR
  have hR' : (N : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : (1 : ℝ) ≤ R := (le_max_right x 1).trans (hN.trans hR')
  calc
    x ≤ R := (le_max_left x 1).trans (hN.trans hR')
    _ ≤ (R : ℝ)^2 := by nlinarith only [h₁, mul_nonneg (show 0 ≤ (R : ℝ) by positivity) (sub_nonneg.mpr h₁)]

/-- The entire critical sequence grows faster than `R^(4/3)`. -/
theorem susceptibility_ratio_tendsto {X g : ℕ → ℝ} {K : ℝ} {n₀ : ℕ}
    (h : Inputs X g K n₀) :
    Tendsto (fun R : ℕ => X R / (R : ℝ) ^ (4 / 3 : ℝ)) atTop atTop := by
  have hK : 0 < K := zero_lt_one.trans_le h.constant_ge_one
  let C : ℝ := 128 * K^4
  have hC : 0 < C := by positivity
  apply tendsto_atTop.2
  intro M
  by_cases hM : M ≤ 0
  · exact Filter.Eventually.of_forall fun R => hM.trans (div_nonneg
      (zero_le_one.trans (h.susceptibility_ge_one R)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hM' : 0 < M := lt_of_not_ge hM
  have hconvert (R : ℕ) (hR : 1 ≤ R) (hcube : M^3 * (R : ℝ)^4 ≤ (X R)^3) :
      M ≤ X R / (R : ℝ) ^ (4 / 3 : ℝ) := by
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hR' _)).mpr
    apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0)
      (zero_le_one.trans (h.susceptibility_ge_one R))
    rw [mul_pow, norm_cube]
    exact hcube
  by_cases huniform : ∃ a > 0, ∀ s : ℕ, 1 ≤ s → a ≤ rho X s
  · obtain ⟨a, ha, hbound⟩ := huniform
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nat_sq_ge (M^3 / a^3)] with R hR hlarge
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have hX : a * (R : ℝ)^2 ≤ X R := by
      have hax := hbound R hR
      exact (le_div_iff₀ (by positivity)).mp hax
    have hMlarge : M^3 ≤ a^3 * (R : ℝ)^2 := by
      simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < a^3)).mp hlarge
    apply hconvert R hR
    calc
      M^3 * (R : ℝ)^4 ≤ (a^3 * (R : ℝ)^2) * (R : ℝ)^4 := by gcongr
      _ = (a * (R : ℝ)^2)^3 := by ring
      _ ≤ (X R)^3 := by gcongr
  · push Not at huniform
    obtain ⟨s, hs, hsmall⟩ := huniform (1 / (C^2 * M^3)) (by positivity)
    have hsmall' : C^2 * rho X s * M^3 ≤ 1 := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < C^2 * M^3)).mp hsmall
      nlinarith only [hmul]
    filter_upwards [eventually_ge_atTop s, eventually_ge_atTop n₀,
      eventually_nat_sq_ge (M^3 * (C * s)^3)] with R hsR hn hlarge
    have hR : (0 : ℝ) < R := by exact_mod_cast hs.trans hsR
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hX : 0 < X R := zero_lt_one.trans_le (h.susceptibility_ge_one R)
    apply hconvert R (hs.trans hsR)
    rcases two_scale h hs hsR hn with hfirst | hsecond
    · change (R : ℝ)^2 ≤ C * X R * s at hfirst
      have hfirst' : (R : ℝ)^2 / (C * s) ≤ X R := by
        apply (div_le_iff₀ (by positivity)).mpr
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hfirst
      have hcube₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (R : ℝ)^2 / (C * s)) hfirst' 3
      calc
        M^3 * (R : ℝ)^4 ≤ ((R : ℝ)^2 / (C * s))^3 := by
          rw [div_pow]
          apply (le_div_iff₀ (by positivity)).mpr
          calc
            M^3 * (R : ℝ)^4 * (C * s)^3 = (M^3 * (C * s)^3) * (R : ℝ)^4 := by ring
            _ ≤ (R : ℝ)^2 * (R : ℝ)^4 := by gcongr
            _ = _ := by ring
        _ ≤ _ := hcube₁
    · change (R : ℝ)^4 ≤ C^2 * rho X s * (X R)^3 at hsecond
      calc
        M^3 * (R : ℝ)^4 ≤ M^3 * (C^2 * rho X s * (X R)^3) := by gcongr
        _ = (C^2 * rho X s * M^3) * (X R)^3 := by ring
        _ ≤ 1 * (X R)^3 := by gcongr
        _ = _ := one_mul _

end Ising.Scales

#print axioms Ising.Scales.two_scale_min
#print axioms Ising.Scales.susceptibility_ratio_tendsto
