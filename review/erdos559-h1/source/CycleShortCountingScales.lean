import CycleCountingUnionBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Numerical estimates for the subset union in Conlon–Nenadov–Trujić, Lemma 3.7. -/

open MeasureTheory
open scoped BigOperators

namespace Erdos559.CycleShortCountingScales

/-- The reciprocal of the two-density of a cycle with at least three vertices. -/
noncomputable def cycleExponent (L : ℕ) : ℝ := ((L : ℝ) - 2) / ((L : ℝ) - 1)

/-- The threshold at the shortest cycle length also suffices at the larger
vertex-set size and longer cycle length. -/
theorem power_threshold_mono {ℓ L m s : ℕ} (hℓ : 3 ≤ ℓ) (hL : ℓ ≤ L)
    (hm : 0 < m) (hs : m ≤ s) {p K : ℝ} (hp : 0 ≤ p)
    (hK : K ≤ p * (m : ℝ) ^ cycleExponent ℓ) :
    K ≤ p * (s : ℝ) ^ cycleExponent L := by
  have hl : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hlL : (ℓ : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : 0 < (ℓ : ℝ) - 1 := by linarith
  have hposL : 0 < (L : ℝ) - 1 := by linarith
  have hExp : cycleExponent ℓ ≤ cycleExponent L := by
    unfold cycleExponent
    apply (div_le_div_iff₀ hpos hposL).2
    nlinarith only [hlL]
  have hExpL : 0 ≤ cycleExponent L := div_nonneg (by linarith) hposL.le
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsR : (m : ℝ) ≤ s := by exact_mod_cast hs
  exact hK.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hmR hExp).trans
      (Real.rpow_le_rpow (by positivity) hsR hExpL)) hp)

/-- One extra inverse power of the ambient size pays for the union over lengths. -/
theorem exponential_subset_margin {N s m : ℕ} (hN : 1 ≤ N) (hs : m ≤ s)
    {p b K : ℝ} (hb : 0 < b) (hK : 3 / b ≤ K)
    (hlog : K * Real.log (N : ℝ) ≤ (m : ℝ) * p) (hp : 0 ≤ p) :
    Real.exp (-(b * (s : ℝ) ^ 2 * p)) ≤ (((N : ℝ)⁻¹) ^ 3) ^ s := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hlog₀ := Real.log_nonneg hN₁
  have hsR : (m : ℝ) ≤ s := by exact_mod_cast hs
  have hscale : 3 * Real.log (N : ℝ) ≤ b * ((s : ℝ) * p) := by
    have h := (mul_le_mul_of_nonneg_right hK hlog₀).trans
      (hlog.trans (mul_le_mul_of_nonneg_right hsR hp))
    have h' := mul_le_mul_of_nonneg_left h hb.le
    rw [← mul_assoc, mul_div_cancel₀ _ hb.ne'] at h'
    exact h'
  calc
    _ ≤ Real.exp (-((s : ℝ) * (3 * Real.log (N : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg s)
      nlinarith only [h, show (s : ℝ) * (b * ((s : ℝ) * p)) = b * (s : ℝ) ^ 2 * p by ring]
    _ = _ := by
      rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, show (3 : ℝ) = (3 : ℕ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hN₀]
      simp only [inv_pow]

/-- The finite union over lengths preserves the subset estimate used in Lemma 3.7. -/
theorem length_union_margin {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {N s : ℕ} (hN : 1 ≤ N) (hs : 0 < s)
    (I : Finset ι) (hI : I.card ≤ N) (bad : ι → Set Ω)
    (hbad : ∀ i ∈ I, μ.real (bad i) ≤ (((N : ℝ)⁻¹) ^ 3) ^ s) :
    μ.real (⋃ i ∈ I, bad i) ≤ (((N : ℝ)⁻¹) ^ 2) ^ s := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hsize : (N : ℝ) ≤ (N : ℝ) ^ s := by
    simpa only [pow_one] using (pow_le_pow_right₀ hN₁ (show 1 ≤ s by omega))
  calc
    _ ≤ ∑ i ∈ I, μ.real (bad i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ I, (((N : ℝ)⁻¹) ^ 3) ^ s := Finset.sum_le_sum hbad
    _ = (I.card : ℝ) * (((N : ℝ)⁻¹) ^ 3) ^ s := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ s * (((N : ℝ)⁻¹) ^ 3) ^ s :=
      mul_le_mul_of_nonneg_right ((by exact_mod_cast hI : (I.card : ℝ) ≤ N).trans hsize)
        (by positivity)
    _ = (((N : ℝ)⁻¹) ^ 2) ^ s := by
      rw [← mul_pow, show (3 : ℕ) = 2 + 1 by decide, pow_succ,
        mul_left_comm, mul_inv_cancel₀ hN₀.ne', mul_one]

/-- Choose one positive tolerance and exponent coefficient and one threshold
valid for all the lengths in a finite family. -/
theorem common_constants (lengths : Finset ℕ) (ε K b : ℕ → ℝ)
    (h : ∀ L ∈ lengths, 0 < ε L ∧ 0 < K L ∧ 0 < b L) :
    ∃ ε₀ K₀ b₀ : ℝ, 0 < ε₀ ∧ 0 < K₀ ∧ 0 < b₀ ∧
      ∀ L ∈ lengths, ε₀ ≤ ε L ∧ K L ≤ K₀ ∧ b₀ ≤ b L := by
  classical
  induction lengths using Finset.induction with
  | empty => exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  | @insert L lengths hL ih =>
    obtain ⟨ε₀, K₀, b₀, hε₀, hK₀, hb₀, h₀⟩ :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨hε, hK, hb⟩ := h L (Finset.mem_insert_self L lengths)
    refine ⟨min ε₀ (ε L), max K₀ (K L), min b₀ (b L), lt_min hε₀ hε,
      hK₀.trans_le (le_max_left _ _), lt_min hb₀ hb, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _⟩
    · obtain ⟨he, hk, hbi⟩ := h₀ i hi
      exact ⟨(min_le_left _ _).trans he, hk.trans (le_max_left _ _), (min_le_left _ _).trans hbi⟩

#print axioms power_threshold_mono
#print axioms exponential_subset_margin
#print axioms length_union_margin
#print axioms common_constants

end Erdos559.CycleShortCountingScales
