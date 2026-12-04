import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
The uniform union bound for the two-vertex case of Conlon–Nenadov–Trujić
Lemma 3.1. Ordered tests allow an upper count that also covers disjoint
families of unordered pairs.
-/

namespace Erdos559.CycleCommonNeighborUniform

open MeasureTheory
open scoped BigOperators ENNReal

/-- An ordered test of length `k` lists `k` ordered pairs of vertices. -/
abbrev OrderedPairTest (N k : ℕ) := Fin k → Fin N × Fin N

theorem ordered_pair_test_card (N k : ℕ) :
    Fintype.card (OrderedPairTest N k) = (N ^ 2) ^ k := by
  simp [OrderedPairTest, Fintype.card_prod, pow_two]

/-- At each positive length there are at most `(N ^ 2) ^ k` tests.
The union across lengths is therefore bounded by a geometric series. -/
theorem measure_ordered_pair_test_union_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (q : ℝ≥0∞)
    (Bad : (k : ℕ) → OrderedPairTest N (k + 1) → Set Ω)
    (hbad : ∀ k f, μ (Bad k f) ≤ q ^ (k + 1)) :
    μ (⋃ k, ⋃ f, Bad k f) ≤ ∑' k : ℕ, ((N : ℝ≥0∞) ^ 2 * q) ^ (k + 1) := by
  refine (measure_iUnion_le fun k => ⋃ f, Bad k f).trans <|
    ENNReal.tsum_le_tsum fun k => ?_
  calc
    μ (⋃ f, Bad k f) ≤ ∑ f, μ (Bad k f) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _f : OrderedPairTest N (k + 1), q ^ (k + 1) :=
      Finset.sum_le_sum fun f _ => hbad k f
    _ = ((N : ℝ≥0∞) ^ 2 * q) ^ (k + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ordered_pair_test_card]
      push_cast
      rw [mul_pow]

/-- A bound of `N ^ (-4*k)` on each length-`k` test is enough to make
the probability of any failure at most `1/8` for `N ≥ 3`. -/
theorem measure_ordered_pair_test_union_le_one_eighth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (hN : 3 ≤ N)
    (Bad : (k : ℕ) → OrderedPairTest N (k + 1) → Set Ω)
    (hbad : ∀ k f, μ (Bad k f) ≤ (((N : ℝ≥0∞)⁻¹) ^ 4) ^ (k + 1)) :
    μ (⋃ k, ⋃ f, Bad k f) ≤ 1 / 8 := by
  have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcancel := ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top N)
  have hratio :
      (N : ℝ≥0∞) ^ 2 * ((N : ℝ≥0∞)⁻¹) ^ 4 = ((N : ℝ≥0∞)⁻¹) ^ 2 := by
    calc
      _ = ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) ^ 2 * ((N : ℝ≥0∞)⁻¹) ^ 2 := by ring
      _ = _ := by rw [hcancel, one_pow, one_mul]
  have hNcast : (3 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
  have hratio_le : ((N : ℝ≥0∞)⁻¹) ^ 2 ≤ 1 / 9 := by
    calc
      _ ≤ ((3 : ℝ≥0∞)⁻¹) ^ 2 := pow_le_pow_left' (ENNReal.inv_le_inv.mpr hNcast) _
      _ = 1 / 9 := by rw [← ENNReal.inv_pow]; norm_num
  calc
    μ (⋃ k, ⋃ f, Bad k f) ≤ ∑' k : ℕ,
        ((N : ℝ≥0∞) ^ 2 * ((N : ℝ≥0∞)⁻¹) ^ 4) ^ (k + 1) :=
      measure_ordered_pair_test_union_le μ _ Bad hbad
    _ ≤ ∑' k : ℕ, (1 / 9 : ℝ≥0∞) ^ (k + 1) := by
      rw [hratio]
      exact ENNReal.tsum_le_tsum fun _ => pow_le_pow_left' hratio_le _
    _ = 1 / 8 := by
      rw [ENNReal.tsum_geometric_add_one]
      simp only [one_div]
      have h9 : (9 : ℝ≥0∞) ≠ 0 := by norm_num
      have h9top : (9 : ℝ≥0∞) ≠ ∞ := by norm_num
      have h8 : (8 : ℝ≥0∞) ≠ 0 := by norm_num
      have h8top : (8 : ℝ≥0∞) ≠ ∞ := by norm_num
      have hsub : (1 : ℝ≥0∞) - 9⁻¹ = 8 * 9⁻¹ := by
        apply ENNReal.sub_eq_of_eq_add' (by norm_num)
        calc
          (1 : ℝ≥0∞) = 9 * 9⁻¹ := (ENNReal.mul_inv_cancel h9 h9top).symm
          _ = (8 + 1) * (9 : ℝ≥0∞)⁻¹ := by norm_num
          _ = 8 * 9⁻¹ + 9⁻¹ := by rw [add_mul, one_mul]
      rw [hsub, ENNReal.mul_inv (.inl h8) (.inl h8top), inv_inv]
      calc
        (9 : ℝ≥0∞)⁻¹ * (8⁻¹ * 9) = (9 * 9⁻¹) * 8⁻¹ := by ac_rfl
        _ = 8⁻¹ := by rw [ENNReal.mul_inv_cancel h9 h9top, one_mul]

/-- Replace a two-sided exponential deviation estimate by the polynomial
bound used for counting tests, once the exponent wins by `5 * log N`. -/
theorem two_exp_neg_mul_le_inverse_power {N k : ℕ} (hN : 2 ≤ N) (hk : 0 < k)
    {A : ℝ} (hA : 5 * Real.log N ≤ A) :
    2 * Real.exp (-((k : ℝ) * A)) ≤ (((N : ℝ)⁻¹) ^ 4) ^ k := by
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : 0 < (N : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2 : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) hNreal
  have hprefactor : Real.log 2 ≤ (k : ℝ) * Real.log N := calc
    _ ≤ Real.log N := hlog2
    _ = 1 * Real.log N := (one_mul _).symm
    _ ≤ (k : ℝ) * Real.log N := mul_le_mul_of_nonneg_right hkreal hlog0
  have hscaled : (k : ℝ) * (5 * Real.log N) ≤ (k : ℝ) * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hexp (r : ℕ) : Real.exp ((r : ℝ) * Real.log N) = (N : ℝ) ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, Real.exp_log hnpos, pow_succ]
  calc
    2 * Real.exp (-((k : ℝ) * A)) = Real.exp (Real.log 2 - (k : ℝ) * A) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (-((4 * k : ℕ) : ℝ) * Real.log N) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    _ = (((N : ℝ)⁻¹) ^ 4) ^ k := by
      rw [neg_mul, Real.exp_neg, hexp, ← inv_pow, pow_mul]

/-- The same uniform bound stated in terms of real-valued exponential tails,
as supplied by Chernoff concentration for each fixed test. -/
theorem measure_ordered_pair_test_union_le_one_eighth_of_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {N : ℕ} (hN : 3 ≤ N)
    {A : ℝ} (hA : 5 * Real.log N ≤ A)
    (Bad : (k : ℕ) → OrderedPairTest N (k + 1) → Set Ω)
    (hbad : ∀ k f, μ.real (Bad k f) ≤ 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * A))) :
    μ (⋃ k, ⋃ f, Bad k f) ≤ 1 / 8 := by
  apply measure_ordered_pair_test_union_le_one_eighth μ hN Bad
  intro k f
  have hnpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc
    μ (Bad k f) = ENNReal.ofReal (μ.real (Bad k f)) :=
      (ofReal_measureReal (μ := μ) (s := Bad k f)).symm
    _ ≤ ENNReal.ofReal ((((N : ℝ)⁻¹) ^ 4) ^ (k + 1)) :=
      ENNReal.ofReal_le_ofReal ((hbad k f).trans
        (two_exp_neg_mul_le_inverse_power (by omega) (by omega) hA))
    _ = _ := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast]

/-- Drop the order and discard repeated pairs from an ordered test. -/
def OrderedPairTest.family {N k : ℕ} (f : OrderedPairTest N k) : Finset (Finset (Fin N)) :=
  Finset.univ.image fun i => {(f i).1, (f i).2}

/-- Every finite family of two-element sets has an exactly sized ordered
representation. -/
theorem ordered_pair_test_enumerates {N k : ℕ} (F : Finset (Finset (Fin N)))
    (hcard : F.card = k) (hpair : ∀ P ∈ F, P.card = 2) :
    ∃ f : OrderedPairTest N k, f.family = F := by
  classical
  let e : Fin k ≃ ↥F := Fintype.equivOfCardEq (by simpa using hcard.symm)
  choose a b hne hab using fun i => (Finset.card_eq_two.mp (hpair (e i).val (e i).property))
  refine ⟨fun i => (a i, b i), ?_⟩
  ext P
  change P ∈ Finset.univ.image (fun i => ({a i, b i} : Finset (Fin N))) ↔ P ∈ F
  constructor
  · intro hP
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    rw [← hab i]
    exact (e i).property
  · intro hP
    obtain ⟨i, hi⟩ := e.surjective (⟨P, hP⟩ : ↥F)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (hab i).symm.trans (congrArg Subtype.val hi)⟩

/-- Uniform failure bound for unordered pair families. Eligibility can impose
pairwise disjointness and the upper bound on the number of pairs. -/
theorem measure_pair_family_union_le_one_eighth_of_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {N : ℕ} (hN : 3 ≤ N)
    {A : ℝ} (hA : 5 * Real.log N ≤ A)
    (Eligible : Finset (Finset (Fin N)) → Prop) (Bad : Finset (Finset (Fin N)) → Set Ω)
    (hbad : ∀ F, Eligible F → F.Nonempty → (∀ P ∈ F, P.card = 2) →
      μ.real (Bad F) ≤ 2 * Real.exp (-((F.card : ℝ) * A))) :
    μ (⋃ F, ⋃ (_ : Eligible F ∧ F.Nonempty ∧ ∀ P ∈ F, P.card = 2), Bad F) ≤ 1 / 8 := by
  classical
  let OrderedBad (k : ℕ) (f : OrderedPairTest N (k + 1)) : Set Ω :=
    if f.family.card = k + 1 ∧ Eligible f.family ∧ (∀ P ∈ f.family, P.card = 2) then
      Bad f.family
    else ∅
  have hordered (k : ℕ) (f : OrderedPairTest N (k + 1)) :
      μ.real (OrderedBad k f) ≤ 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * A)) := by
    by_cases h : f.family.card = k + 1 ∧ Eligible f.family ∧ ∀ P ∈ f.family, P.card = 2
    · have hpos : f.family.Nonempty := Finset.card_pos.mp (by omega)
      dsimp only [OrderedBad]
      rw [if_pos h]
      simpa only [h.1] using hbad _ h.2.1 hpos h.2.2
    · simp only [OrderedBad, if_neg h, measureReal_empty]
      positivity
  refine (measure_mono ?_).trans
    (measure_ordered_pair_test_union_le_one_eighth_of_exp μ hN hA OrderedBad hordered)
  intro ω hω
  obtain ⟨F, hF, hω⟩ := Set.mem_iUnion₂.mp hω
  obtain ⟨k, hk⟩ : ∃ k, F.card = k + 1 :=
    ⟨F.card - 1, by have := Finset.card_pos.mpr hF.2.1; omega⟩
  obtain ⟨f, hf⟩ := ordered_pair_test_enumerates F hk hF.2.2
  refine Set.mem_iUnion₂.mpr ⟨k, f, ?_⟩
  dsimp only [OrderedBad]
  rw [hf, if_pos ⟨hk, hF.1, hF.2.2⟩]
  exact hω

#print axioms ordered_pair_test_card
#print axioms measure_ordered_pair_test_union_le
#print axioms measure_ordered_pair_test_union_le_one_eighth
#print axioms two_exp_neg_mul_le_inverse_power
#print axioms measure_ordered_pair_test_union_le_one_eighth_of_exp
#print axioms ordered_pair_test_enumerates
#print axioms measure_pair_family_union_le_one_eighth_of_exp

end Erdos559.CycleCommonNeighborUniform
