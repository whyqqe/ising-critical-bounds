import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic certificate and crossing argument for the order-nine scalar gap. -/

open scoped BigOperators

namespace Ising.Bootstrap

noncomputable section

def gap : ℝ := 147 / 100

def radialScale : ℝ := 707 / 500

def externalInterval : Set ℝ := Set.Icc (5181 / 10000) (5182 / 10000)

theorem radialScale_lt_sqrt_two : radialScale < Real.sqrt 2 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num [radialScale]

theorem sqrt_two_enclosure :
    (141421356237 / 100000000000 : ℝ) < Real.sqrt 2 ∧
      Real.sqrt 2 < (141421356238 / 100000000000 : ℝ) := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num

/-- Evaluation of a Bernstein basis polynomial on the unit interval. -/
def bernsteinBasis (n i : ℕ) (x : ℝ) : ℝ :=
  (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i)

theorem bernsteinBasis_nonneg {n i : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBasis n i x := by
  have hx₀ : 0 ≤ x := hx.1
  have hx₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  unfold bernsteinBasis
  positivity

theorem bernsteinBasis_sum (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (n + 1), bernsteinBasis n i x) = 1 := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  simpa [bernsteinBasis, bernsteinPolynomial, Polynomial.eval_finsetSum] using h

/-- The power-to-Bernstein change of basis. The first k coefficients vanish, so the
sum starts at basis index k. -/
theorem bernstein_monomial (n k : ℕ) (hk : k ≤ n) (x : ℝ) :
    x ^ k = ∑ i ∈ Finset.range (n - k + 1),
      ((i + k).choose k : ℝ) / (n.choose k : ℝ) * bernsteinBasis n (i + k) x := by
  calc
    x ^ k = x ^ k * (∑ i ∈ Finset.range (n - k + 1), bernsteinBasis (n - k) i x) := by
      rw [bernsteinBasis_sum, mul_one]
    _ = ∑ i ∈ Finset.range (n - k + 1), x ^ k * bernsteinBasis (n - k) i x := by
      rw [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc := Nat.choose_mul (n := n) (k := i + k) (s := k) (Nat.le_add_left k i)
      rw [Nat.add_sub_cancel] at hc
      have hchoose : (n.choose (i + k) : ℝ) * ((i + k).choose k : ℝ) =
          (n.choose k : ℝ) * ((n - k).choose i : ℝ) := by exact_mod_cast hc
      have hnz : (n.choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hk))
      have hcoef : ((i + k).choose k : ℝ) / (n.choose k : ℝ) * (n.choose (i + k) : ℝ) =
          ((n - k).choose i : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hnz]
        simpa only [mul_comm] using hchoose
      have hsub : n - (i + k) = n - k - i := by omega
      unfold bernsteinBasis
      rw [hsub, pow_add]
      calc
        _ = (↑((n - k).choose i) : ℝ) *
              (x ^ i * x ^ k) * (1 - x) ^ (n - k - i) := by ring
        _ = _ := by rw [← hcoef]; ring

theorem bernstein_tensor_nonneg {n m k : ℕ} {x y z : ℝ} {c : ℕ → ℕ → ℕ → ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i j l, 0 ≤ c i j l) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      ∑ l ∈ Finset.range (k + 1),
        c i j l * bernsteinBasis n i x * bernsteinBasis m j y * bernsteinBasis k l z := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => ?_
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (hc i j l) (bernsteinBasis_nonneg hx)) (bernsteinBasis_nonneg hy))
    (bernsteinBasis_nonneg hz)

theorem bernstein_sum_lower_bound {n : ℕ} {x L : ℝ} {c : ℕ → ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i ≤ n, L ≤ c i) :
    L ≤ ∑ i ∈ Finset.range (n + 1), c i * bernsteinBasis n i x := by
  calc
    L = L * (∑ i ∈ Finset.range (n + 1), bernsteinBasis n i x) := by
      rw [bernsteinBasis_sum, mul_one]
    _ = ∑ i ∈ Finset.range (n + 1), L * bernsteinBasis n i x := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (bernsteinBasis_nonneg hx)

/-- Multipliers for the retained descendants, in the normalization with B₀,ℓ = 1. -/
def scalarB20 (d : ℝ) : ℝ := d / (6 * (d - 1 / 2))
def scalarB22 (d : ℝ) : ℝ := 4 * d / (3 * (d + 1))
def tensorB20 (d : ℝ) : ℝ := 4 * (d - 3) / (15 * (d - 2))
def tensorB22 (d : ℝ) : ℝ := (23 * d - 24) / (42 * (d - 1 / 2))
def tensorB24 (d : ℝ) : ℝ := 24 * (d + 2) / (35 * (d + 3))

def scalarDenominator (d : ℝ) : ℝ := 6 * (d - 1 / 2) * (d + 1)
def tensorDenominator (d : ℝ) : ℝ := 210 * (d - 2) * (d - 1 / 2) * (d + 3)

theorem scalarDenominator_pos {d : ℝ} (hd : gap ≤ d) : 0 < scalarDenominator d := by
  unfold gap at hd
  unfold scalarDenominator
  have h₁ : 0 < d - 1 / 2 := by linarith
  have h₂ : 0 < d + 1 := by linarith
  positivity

theorem tensorDenominator_pos {d : ℝ} (hd : 3 ≤ d) : 0 < tensorDenominator d := by
  unfold tensorDenominator
  have h₁ : 0 < d - 2 := by linarith
  have h₂ : 0 < d - 1 / 2 := by linarith
  have h₃ : 0 < d + 3 := by linarith
  positivity

theorem tensorB20_at_conservation : tensorB20 3 = 0 := by
  norm_num [tensorB20]

def scalarGroup (P : ℝ → ℝ → ℝ → ℝ) (a t d : ℝ) : ℝ :=
  P a (t * d) 0 + (3 - 2 * t) ^ 2 *
    (scalarB20 d * P a (t * (d + 2)) 0 + scalarB22 d * P a (t * (d + 2)) 2)

def tensorGroup (P : ℝ → ℝ → ℝ → ℝ) (a t d : ℝ) : ℝ :=
  P a (t * d) 2 + (3 - 2 * t) ^ 2 *
    (tensorB20 d * P a (t * (d + 2)) 0 + tensorB22 d * P a (t * (d + 2)) 2 +
      tensorB24 d * P a (t * (d + 2)) 4)

def scalarNumerator (P : ℝ → ℝ → ℝ → ℝ) (a t d : ℝ) : ℝ :=
  scalarDenominator d * P a (t * d) 0 + (3 - 2 * t) ^ 2 *
    (d * (d + 1) * P a (t * (d + 2)) 0 + 8 * d * (d - 1 / 2) * P a (t * (d + 2)) 2)

def tensorNumerator (P : ℝ → ℝ → ℝ → ℝ) (a t d : ℝ) : ℝ :=
  tensorDenominator d * P a (t * d) 2 + (3 - 2 * t) ^ 2 *
    (56 * (d - 3) * (d - 1 / 2) * (d + 3) * P a (t * (d + 2)) 0 +
      5 * (23 * d - 24) * (d - 2) * (d + 3) * P a (t * (d + 2)) 2 +
      144 * (d + 2) * (d - 2) * (d - 1 / 2) * P a (t * (d + 2)) 4)

theorem scalarNumerator_eq (P : ℝ → ℝ → ℝ → ℝ) (a t : ℝ) {d : ℝ} (hd : gap ≤ d) :
    scalarNumerator P a t d = scalarDenominator d * scalarGroup P a t d := by
  unfold gap at hd
  unfold scalarNumerator scalarDenominator scalarGroup scalarB20 scalarB22
  have h₁ : d - 1 / 2 ≠ 0 := by linarith
  have h₂ : d + 1 ≠ 0 := by linarith
  generalize d - (1 / 2 : ℝ) = half at *
  field_simp
  ring

theorem tensorNumerator_eq (P : ℝ → ℝ → ℝ → ℝ) (a t : ℝ) {d : ℝ} (hd : 3 ≤ d) :
    tensorNumerator P a t d = tensorDenominator d * tensorGroup P a t d := by
  unfold tensorNumerator tensorDenominator tensorGroup tensorB20 tensorB22 tensorB24
  have h₁ : d - 2 ≠ 0 := by linarith
  have h₂ : d - 1 / 2 ≠ 0 := by linarith
  have h₃ : d + 3 ≠ 0 := by linarith
  generalize d - (1 / 2 : ℝ) = half at *
  field_simp
  ring

/-- A radial state, with its primary's dimension and spin and its own level and spin. -/
structure RadialState where
  dimension : ℝ
  primarySpin : ℕ
  level : ℕ
  spin : ℕ

def RadialState.energy (s : RadialState) : ℝ := s.dimension + s.level

def RadialState.allowed (s : RadialState) : Prop :=
  Even s.primarySpin ∧ Even s.level ∧ Even s.spin ∧
    (s.level = 0 → s.spin = s.primarySpin) ∧ s.spin ≤ s.primarySpin + s.level ∧
    (s.primarySpin = 0 → gap ≤ s.dimension) ∧
    (s.primarySpin ≠ 0 → (s.primarySpin : ℝ) + 1 ≤ s.dimension)

def RadialState.retained (s : RadialState) : Prop :=
  (s.primarySpin = 0 ∧ s.dimension < 3 ∧ (s.level = 0 ∨ s.level = 2)) ∨
    (s.primarySpin = 2 ∧ s.dimension < 5 ∧ (s.level = 0 ∨ s.level = 2))

theorem radial_remainder_domains (s : RadialState) (h : s.allowed) (hn : ¬s.retained) :
    (s.spin = 0 ∧ 3 ≤ s.energy) ∨ (s.spin = 2 ∧ 5 ≤ s.energy) ∨
      (4 ≤ s.spin ∧ (s.spin : ℝ) + 1 ≤ s.energy) := by
  obtain ⟨⟨l, hl⟩, ⟨n, hn'⟩, ⟨j, hj⟩, hzero, hspin, hscalar, hunitarity⟩ := h
  have gap1 : (1 : ℝ) ≤ gap := by norm_num [gap]
  have gap4 : (5 : ℝ) ≤ gap + 4 := by norm_num [gap]
  have hprim : (s.primarySpin : ℝ) + 1 ≤ s.dimension := by
    by_cases hs : s.primarySpin = 0
    · simpa [hs] using gap1.trans (hscalar hs)
    · exact hunitarity hs
  have hlvl : (0 : ℝ) ≤ (s.level : ℝ) := Nat.cast_nonneg _
  have hsmall : s.level = 0 ∨ s.level = 2 ∨ 4 ≤ s.level := by omega
  have hlmin : s.primarySpin = 0 ∨ s.primarySpin = 2 ∨ 4 ≤ s.primarySpin := by omega
  have hjmin : s.spin = 0 ∨ s.spin = 2 ∨ 4 ≤ s.spin := by omega
  rcases hjmin with hjzero | hjtwo | hjlarge
  · left
    refine ⟨hjzero, ?_⟩
    by_contra! hE
    have hd : s.dimension < 3 := by unfold RadialState.energy at hE; linarith
    have hs : s.primarySpin = 0 := by
      by_contra hs
      have hl2 : 2 ≤ s.primarySpin := by omega
      exact (not_lt_of_ge (show (3 : ℝ) ≤ s.dimension by
        have hl2' : (2 : ℝ) ≤ (s.primarySpin : ℝ) := by exact_mod_cast hl2
        linarith)) hd
    apply hn
    refine Or.inl ⟨hs, hd, ?_⟩
    rcases hsmall with h0 | h2 | h4
    · exact Or.inl h0
    · exact Or.inr h2
    · exfalso
      have h4' : (4 : ℝ) ≤ (s.level : ℝ) := by exact_mod_cast h4
      have := hscalar hs
      unfold RadialState.energy at hE
      linarith
  · right
    left
    refine ⟨hjtwo, ?_⟩
    by_contra! hE
    unfold RadialState.energy at hE
    rcases hlmin with hl0 | hl2 | hl4
    · apply hn
      rcases hsmall with h0 | h2 | h4
      · have := hzero h0
        omega
      · refine Or.inl ⟨hl0, ?_, Or.inr h2⟩
        norm_num [h2] at hE
        linarith
      · exfalso
        have h4' : (4 : ℝ) ≤ (s.level : ℝ) := by exact_mod_cast h4
        have := hscalar hl0
        linarith
    · apply hn
      refine Or.inr ⟨hl2, by linarith, ?_⟩
      rcases hsmall with h0 | h2 | h4
      · exact Or.inl h0
      · exact Or.inr h2
      · exfalso
        have h4' : (4 : ℝ) ≤ (s.level : ℝ) := by exact_mod_cast h4
        norm_num [hl2] at hprim
        linarith
    · have hl4' : (4 : ℝ) ≤ (s.primarySpin : ℝ) := by exact_mod_cast hl4
      linarith
  · right
    right
    refine ⟨hjlarge, ?_⟩
    have hs' : (s.spin : ℝ) ≤ (s.primarySpin : ℝ) + (s.level : ℝ) := by exact_mod_cast hspin
    unfold RadialState.energy
    linarith

theorem radial_scale_le {E J : ℝ} (hJ : 0 ≤ J) (hE : J ≤ E) :
    radialScale * J ≤ Real.sqrt 2 * E := by
  exact (mul_le_mul_of_nonneg_right radialScale_lt_sqrt_two.le hJ).trans
    (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _))

/-- Sign obligations for the polynomial action remaining after the vacuum check. -/
structure NonvacuumSigns (P : ℝ → ℝ → ℝ → ℝ) : Prop where
  highScalar : ∀ a ∈ externalInterval, ∀ e ≥ radialScale * 3, 0 ≤ P a e 0
  highTensor : ∀ a ∈ externalInterval, ∀ e ≥ radialScale * 5, 0 ≤ P a e 2
  highSpin : ∀ a ∈ externalInterval, ∀ j ≥ 4, ∀ e ≥ radialScale * (j + 1), 0 ≤ P a e j
  lowScalar : ∀ a ∈ externalInterval, ∀ d ∈ Set.Icc gap 3, ∀ t ∈
    Set.Icc (141421356237 / 100000000000) (141421356238 / 100000000000),
      0 ≤ scalarNumerator P a t d
  lowTensor : ∀ a ∈ externalInterval, ∀ d ∈ Set.Icc 3 5, ∀ t ∈
    Set.Icc (141421356237 / 100000000000) (141421356238 / 100000000000),
      0 ≤ tensorNumerator P a t d

/-- One summand of the grouped crossing relation. -/
inductive Term where
  | scalar (d : ℝ)
  | tensor (d : ℝ)
  | remainder (s : RadialState)

def Term.allowed : Term → Prop
  | .scalar d => d ∈ Set.Icc gap 3
  | .tensor d => d ∈ Set.Icc 3 5
  | .remainder s => s.allowed ∧ ¬s.retained

def Term.action (P : ℝ → ℝ → ℝ → ℝ) (a : ℝ) : Term → ℝ
  | .scalar d => scalarGroup P a (Real.sqrt 2) d
  | .tensor d => tensorGroup P a (Real.sqrt 2) d
  | .remainder s => P a (Real.sqrt 2 * s.energy) s.spin

theorem Term.action_nonneg {P : ℝ → ℝ → ℝ → ℝ} {a : ℝ}
    (signs : NonvacuumSigns P) (ha : a ∈ externalInterval)
    {term : Term} (h : term.allowed) : 0 ≤ term.action P a := by
  have ht : Real.sqrt 2 ∈ Set.Icc (141421356237 / 100000000000)
      (141421356238 / 100000000000) := ⟨sqrt_two_enclosure.1.le, sqrt_two_enclosure.2.le⟩
  cases term with
  | scalar d =>
    have hd : d ∈ Set.Icc gap 3 := h
    have hs := signs.lowScalar a ha d hd _ ht
    rw [scalarNumerator_eq P a _ hd.1] at hs
    exact nonneg_of_mul_nonneg_right hs (scalarDenominator_pos hd.1)
  | tensor d =>
    have hd : d ∈ Set.Icc (3 : ℝ) 5 := h
    have hs := signs.lowTensor a ha d hd _ ht
    rw [tensorNumerator_eq P a _ hd.1] at hs
    exact nonneg_of_mul_nonneg_right hs (tensorDenominator_pos hd.1)
  | remainder s =>
    have hs : s.allowed ∧ ¬s.retained := h
    rcases radial_remainder_domains s hs.1 hs.2 with h₀ | h₂ | h₄
    · simpa [Term.action, h₀.1] using signs.highScalar a ha _ (radial_scale_le (by norm_num) h₀.2)
    · simpa [Term.action, h₂.1] using signs.highTensor a ha _ (radial_scale_le (by norm_num) h₂.2)
    · exact signs.highSpin a ha s.spin (by exact_mod_cast h₄.1) _
        (radial_scale_le (by positivity) h₄.2)

/-- Positive vacuum plus a summable series of nonnegative block actions contradicts crossing. -/
theorem grouped_crossing_contradiction {ι : Type*} {P : ℝ → ℝ → ℝ → ℝ} {a : ℝ}
    (signs : NonvacuumSigns P) (ha : a ∈ externalInterval) (hv : 0 < P a 0 0)
    (term : ι → Term) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (hallowed : ∀ i, (term i).allowed)
    (hsum : HasSum (fun i => weight i * (term i).action P a) (-P a 0 0)) : False := by
  have hnonneg : 0 ≤ -P a 0 0 :=
    hsum.nonneg fun i => mul_nonneg (hw i) (Term.action_nonneg signs ha (hallowed i))
  linarith

/-- Coefficient of x^n in the logarithmic derivative used for the Taylor recurrence. -/
def logarithmicCoefficient {R : Type*} [CommRing R] [Algebra ℚ R] (a u : R) (n : ℕ) :
    R :=
  algebraMap ℚ R ((-1 : ℚ) ^ n) *
    (-a + u * algebraMap ℚ R
      (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * ((2 * k).choose k : ℚ) / 4 ^ k))

/-- The normalized radial Taylor coefficients. -/
def radialTaylor {R : Type*} [CommRing R] [Algebra ℚ R] (a u : R) : ℕ → R
  | 0 => 1
  | n + 1 => algebraMap ℚ R (1 / (n + 1 : ℕ)) *
      ∑ k : Fin (n + 1), radialTaylor a u k.val * logarithmicCoefficient a u (n - k.val)
termination_by n => n
decreasing_by exact k.isLt

theorem map_radialTaylor {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (a u : R) (n : ℕ) :
    f (radialTaylor a u n) = radialTaylor (f a) (f u) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [radialTaylor]
    | succ n =>
      simp only [radialTaylor, map_mul, AlgHom.commutes, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp [ih k.val k.isLt, logarithmicCoefficient]

/-- Numerators of the functional weights, in (left degree, right degree, weight) order. -/
def weights : List (ℕ × ℕ × ℤ) :=
  [(0, 1, -3579946), (0, 3, -39142905), (1, 2, 81486417),
   (0, 5, 16182555), (1, 4, 38653792), (2, 3, -100000000),
   (0, 7, 7970323), (1, 6, -42223258), (2, 5, -18618066), (3, 4, 67204969),
   (0, 9, -7608852), (1, 8, 14805576), (2, 7, 15048878),
   (3, 6, -44663229), (4, 5, 28717835)]

def weightedTaylor {R : Type*} [CommRing R] [Algebra ℚ R] (a u v : R) : R :=
  algebraMap ℚ R (1 / 200000000) * (weights.map fun (i, j, w) =>
    (w : R) * (radialTaylor a u i * radialTaylor a v j +
      radialTaylor a u j * radialTaylor a v i)).sum

theorem map_weightedTaylor {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (a u v : R) :
    f (weightedTaylor a u v) = weightedTaylor (f a) (f u) (f v) := by
  simp [weightedTaylor, map_list_sum, List.map_map, Function.comp_def, map_radialTaylor]

/-- The weighted Taylor polynomial in the scaled magnetic quantum number. -/
def angularPolynomial (a e : ℝ) : Polynomial ℝ :=
  weightedTaylor (Polynomial.C a)
    (Polynomial.C (1 / 2) * (Polynomial.C e + Polynomial.X))
    (Polynomial.C (1 / 2) * (Polynomial.C e - Polynomial.X))

/-- The order-nine action after substituting the Legendre moments through magnetic degree eight. -/
def orderNineAction (a e j : ℝ) : ℝ :=
  let p := angularPolynomial a e
  let L := j * (j + 1)
  p.coeff 0 + L * p.coeff 2 + (L * (3 * L - 2) / 2) * p.coeff 4 +
    (L * (5 * L ^ 2 - 10 * L + 8) / 2) * p.coeff 6 +
    (L * (35 * L ^ 3 - 140 * L ^ 2 + 308 * L - 272) / 8) * p.coeff 8

theorem orderNineAction_vacuum_eq (a : ℝ) :
    orderNineAction a 0 0 = weightedTaylor a 0 0 := by
  simp only [orderNineAction, zero_mul, zero_div, add_zero, Polynomial.coeff_zero_eq_eval_zero]
  change ((Polynomial.aeval (0 : ℝ)).restrictScalars ℚ : Polynomial ℝ →ₐ[ℚ] ℝ)
    (angularPolynomial a 0) = weightedTaylor a 0 0
  rw [angularPolynomial, map_weightedTaylor]
  simp

private theorem algebraMapRatReal (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl

/-- At zero energy and spin the Taylor series is the binomial series for (1 + x)⁻ᵃ. -/
private theorem radialTaylor_vacuum (a : ℝ) (n : ℕ) (hn : n ≤ 9) :
    radialTaylor a 0 n = (-1 : ℝ) ^ n * (∏ i ∈ Finset.range n, (a + i)) / n.factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [radialTaylor]
    | succ n =>
      rw [radialTaylor]
      have hprev (k : Fin (n + 1)) :
          radialTaylor a 0 k.val =
            (-1 : ℝ) ^ k.val * (∏ i ∈ Finset.range k.val, (a + i)) / k.val.factorial :=
        ih k.val k.isLt (by omega)
      simp_rw [hprev]
      have hn' : n ≤ 8 := by omega
      interval_cases n <;>
        norm_num [logarithmicCoefficient, Fin.sum_univ_succ, Finset.prod_range_succ,
          Nat.factorial_succ, algebraMapRatReal] <;> ring

private theorem vacuum_polynomial_shifted (x : ℝ) :
    orderNineAction (5181 / 10000 + x) 0 0 =
      1054853821249726390063945917609400574790909 / 32000000000000000000000000000000000000000000000
      - 3230748877534974042996751692735174683148993 / 22400000000000000000000000000000000000000000 * x
      - 160454068547392694360965042351282402453 / 560000000000000000000000000000000000000 * x ^ 2
      - 2168866680124069257697218455259373 / 504000000000000000000000000000000000 * x ^ 3
      - 54812756388899007628334156973 / 1600000000000000000000000000000 * x ^ 4
      - 187836317455922757912994297 / 1440000000000000000000000000 * x ^ 5
      - 1111946395561974668293 / 24000000000000000000000 * x ^ 6
      - 253776709451009777 / 50400000000000000000 * x ^ 7
      - 1524218145239 / 6720000000000000 * x ^ 8
      - 29674273 / 2016000000000 * x ^ 9 := by
  rw [orderNineAction_vacuum_eq]
  norm_num [weightedTaylor, weights, radialTaylor_vacuum, Finset.prod_range_succ,
    Nat.factorial_succ, algebraMapRatReal]
  ring

theorem orderNine_vacuum_positive (a : ℝ) (ha : a ∈ externalInterval) :
    0 < orderNineAction a 0 0 := by
  change (5181 / 10000 : ℝ) ≤ a ∧ a ≤ 5182 / 10000 at ha
  let x := a - 5181 / 10000
  have hx : 0 ≤ x := by dsimp [x]; linarith [ha.1]
  have hx' : x ≤ 1 / 10000 := by dsimp [x]; linarith [ha.2]
  have hxa : a = 5181 / 10000 + x := by dsimp [x]; ring
  have bound (n : ℕ) (hn : 2 ≤ n) : x ^ n ≤ 1 / 100000000 := by
    calc
      x ^ n ≤ (1 / 10000 : ℝ) ^ n := pow_le_pow_left₀ hx hx' _
      _ ≤ (1 / 10000 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = _ := by norm_num
  rw [hxa, vacuum_polynomial_shifted]
  linarith only [hx', bound 2 (by decide), bound 3 (by decide), bound 4 (by decide),
    bound 5 (by decide), bound 6 (by decide), bound 7 (by decide), bound 8 (by decide),
    bound 9 (by decide)]

theorem orderNine_grouped_crossing_contradiction {ι : Type*} {a : ℝ}
    (signs : NonvacuumSigns orderNineAction) (ha : a ∈ externalInterval)
    (term : ι → Term) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (hallowed : ∀ i, (term i).allowed)
    (hsum : HasSum (fun i => weight i * (term i).action orderNineAction a)
      (-orderNineAction a 0 0)) : False :=
  grouped_crossing_contradiction signs ha (orderNine_vacuum_positive a ha) term weight hw hallowed hsum

end

end Ising.Bootstrap




