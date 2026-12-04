import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The vertex-subset union bound in Conlon–Nenadov–Trujić, Lemma 3.7.
Its fixed-subset sparse counting estimate is an input.
-/

open MeasureTheory
open scoped BigOperators

namespace Erdos559.CycleCounting

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At most `N^s` sets of size `s` are tested. With failure at most
`N^(-2*s)` per nonempty set and `N ≥ 9`, the total is at most `1/8`. -/
theorem subset_failure_bound (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (hN : 9 ≤ N)
    (bad : Finset (Fin N) → Set Ω)
    (hbad : ∀ S, S.Nonempty → μ.real (bad S) ≤ ((N : ℝ)⁻¹ ^ 2) ^ S.card) :
    μ.real {ω | ∃ S : Finset (Fin N), S.Nonempty ∧ ω ∈ bad S} ≤ 1 / 8 := by
  classical
  let choices (n : ℕ) := (Finset.univ : Finset (Fin N)).powersetCard (n + 1)
  let failure (n : ℕ) := ⋃ S ∈ choices n, bad S
  have hNreal : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hroot : {ω | ∃ S : Finset (Fin N), S.Nonempty ∧ ω ∈ bad S} =
      ⋃ n ∈ Finset.range N, failure n := by
    ext ω
    simp only [Set.mem_ofPred_eq, failure, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨S, hS, hω⟩
      have hcard : S.card ≤ N := by simpa using Finset.card_le_univ S
      have hpos := Finset.card_pos.mpr hS
      exact ⟨S.card - 1, by omega, S,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩, hω⟩
    · rintro ⟨n, -, S, hS, hω⟩
      have hcard := (Finset.mem_powersetCard.mp hS).2
      exact ⟨S, Finset.card_pos.mp (by omega), hω⟩
  have hfail (n : ℕ) : μ.real (failure n) ≤ (1 / 9 : ℝ) ^ (n + 1) := by
    have hc : ((choices n).card : ℝ) ≤ (N : ℝ) ^ (n + 1) := by
      simp only [choices, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_le_pow N (n + 1)
    have hsmall : (N : ℝ) * ((N : ℝ)⁻¹ ^ 2) ≤ 1 / 9 := by
      rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      simpa only [one_div] using (inv_le_inv₀ hNpos (by norm_num : (0 : ℝ) < 9)).2 hNreal
    calc
      _ ≤ ∑ S ∈ choices n, μ.real (bad S) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ choices n, ((N : ℝ)⁻¹ ^ 2) ^ (n + 1) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hcard := (Finset.mem_powersetCard.mp hS).2
        simpa only [hcard] using hbad S (Finset.card_pos.mp (by omega))
      _ = ((choices n).card : ℝ) * ((N : ℝ)⁻¹ ^ 2) ^ (n + 1) := by
        simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (n + 1) * ((N : ℝ)⁻¹ ^ 2) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((N : ℝ) * ((N : ℝ)⁻¹ ^ 2)) ^ (n + 1) := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall _
  have hgeo : Summable (fun n : ℕ => (1 / 9 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [hroot]
  calc
    _ ≤ ∑ n ∈ Finset.range N, μ.real (failure n) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.range N, (1 / 9 : ℝ) ^ (n + 1) := Finset.sum_le_sum fun n _ => hfail n
    _ = (1 / 9 : ℝ) * ∑ n ∈ Finset.range N, (1 / 9 : ℝ) ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [pow_succ, mul_comm]
    _ ≤ (1 / 9 : ℝ) * ∑' n : ℕ, (1 / 9 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left
        (hgeo.sum_le_tsum _ (fun n _ => by positivity)) (by norm_num)
    _ = 1 / 8 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

#print axioms subset_failure_bound

end Erdos559.CycleCounting
