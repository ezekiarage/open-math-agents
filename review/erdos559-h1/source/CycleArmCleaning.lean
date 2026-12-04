import CycleRegularSlicing
import DegreeCleaning
import Mathlib.Data.Fin.Tuple.Basic

/-!
One-direction degree cleaning for the reserved arms in
Conlon–Nenadov–Trujić, *The size-Ramsey number of cubic graphs*, Lemma 4.2.
The edge-mass estimate is reused from the checked degree-cleaning module.
-/

namespace Erdos559.CycleArmCleaning

open Erdos559.CycleRegularSlicing
open scoped BigOperators Classical

variable {V : Type*}

/-- Into a sufficiently large next sublist, strictly fewer than an `ε`
fraction of the source vertices fail the regularity degree lower bound. -/
theorem few_bad_into_sublist (G : SimpleGraph V) {ε p γ : ℝ} (hε : 0 < ε)
    {S T T' : Finset V} (hS : S.Nonempty) (hT' : T' ⊆ T)
    (hT'size : ε * (T.card : ℝ) ≤ (T'.card : ℝ))
    (hγ : γ * p ≤ (G.edgeDensity S T : ℝ)) (hreg : SparseRegular G ε p S T) :
    ((S.filter (fun v =>
      (((T'.filter (G.Adj v)).card : ℝ)) < (γ - ε) * p * T'.card)).card : ℝ) <
        ε * (S.card : ℝ) := by
  let A := S.filter (fun v =>
    ((T'.filter (G.Adj v)).card : ℝ) < (γ - ε) * p * T'.card)
  change (A.card : ℝ) < ε * (S.card : ℝ)
  by_contra! hA
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hApos : (0 : ℝ) < A.card := (mul_pos hε hSpos).trans_le hA
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
  have hlowDensity := hreg A (Finset.filter_subset _ _) T' hT' hA hT'size
  have hmean : (γ - ε) * p ≤ (G.edgeDensity S T : ℝ) - ε * p := by
    nlinarith only [hγ]
  have hlow :
      (A.card : ℝ) * ((γ - ε) * p * T'.card) ≤
        ∑ v ∈ A, ((T'.filter (G.Adj v)).card : ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmean (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans (Ram559Cleaning.regular_lower G A T' hlowDensity)
  have hhigh :
      (∑ v ∈ A, ((T'.filter (G.Adj v)).card : ℝ)) <
        (A.card : ℝ) * ((γ - ε) * p * T'.card) := calc
    _ < ∑ _v ∈ A, (γ - ε) * p * T'.card :=
      Finset.sum_lt_sum_of_nonempty hAne (fun _ hv => (Finset.mem_filter.mp hv).2)
    _ = _ := by simp [nsmul_eq_mul]
  exact (not_lt_of_ge hlow) hhigh

/-- Deleting all bad source vertices preserves more than a `1 - ε` fraction. -/
theorem clean_source (G : SimpleGraph V) {ε p γ : ℝ} (hε : 0 < ε)
    {S T T' : Finset V} (hS : S.Nonempty) (hT' : T' ⊆ T)
    (hT'size : ε * (T.card : ℝ) ≤ (T'.card : ℝ))
    (hγ : γ * p ≤ (G.edgeDensity S T : ℝ)) (hreg : SparseRegular G ε p S T) :
    ∃ U : Finset V, U ⊆ S ∧ (1 - ε) * (S.card : ℝ) < (U.card : ℝ) ∧
      ∀ v ∈ U, (γ - ε) * p * T'.card ≤ ((T'.filter (G.Adj v)).card : ℝ) := by
  let bad := S.filter (fun v =>
    ((T'.filter (G.Adj v)).card : ℝ) < (γ - ε) * p * T'.card)
  have hbad : (bad.card : ℝ) < ε * S.card :=
    few_bad_into_sublist G hε hS hT' hT'size hγ hreg
  have hbadsub : bad ⊆ S := Finset.filter_subset _ _
  have hcards : ((S \ bad).card : ℝ) + (bad.card : ℝ) = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hbadsub
  refine ⟨S \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · nlinarith only [hbad, hcards]
  · intro v hv
    have hv' := Finset.mem_sdiff.mp hv
    exact le_of_not_gt fun h => hv'.2 (Finset.mem_filter.mpr ⟨hv'.1, h⟩)

/-- Clean a whole layered arm backwards. The last layer stays fixed, and the
loss in each earlier layer is at most `ε` of that layer alone. -/
theorem clean_arm_backwards (G : SimpleGraph V) {ε p γ : ℝ}
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hS : ∀ i, (S i).Nonempty)
    (hreg : ∀ i : Fin n,
      γ * p ≤ (G.edgeDensity (S i.castSucc) (S i.succ) : ℝ) ∧
      SparseRegular G ε p (S i.castSucc) (S i.succ)) :
    ∃ U : Fin (n + 1) → Finset V, U (Fin.last n) = S (Fin.last n) ∧
      (∀ i, U i ⊆ S i ∧ (1 - ε) * ((S i).card : ℝ) ≤ ((U i).card : ℝ)) ∧
      ∀ (i : Fin n) (v : V), v ∈ U i.castSucc →
        (γ - ε) * p * (U i.succ).card ≤ (((U i.succ).filter (G.Adj v)).card : ℝ) := by
  induction n with
  | zero =>
    refine ⟨S, rfl, fun i => ⟨Finset.Subset.rfl, ?_⟩, fun i => i.elim0⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 - ε ≤ 1 by linarith) (Nat.cast_nonneg (S i).card)
  | succ n ih =>
    let T : Fin (n + 1) → Finset V := fun i => S i.succ
    have hTreg (i : Fin n) :
        γ * p ≤ (G.edgeDensity (T i.castSucc) (T i.succ) : ℝ) ∧
        SparseRegular G ε p (T i.castSucc) (T i.succ) := by
      simpa only [T, Fin.succ_castSucc] using hreg i.succ
    obtain ⟨W, hWlast, hWsize, hWdeg⟩ := ih T (fun i => hS i.succ) hTreg
    have hfirst : γ * p ≤ (G.edgeDensity (S 0) (T 0) : ℝ) ∧
        SparseRegular G ε p (S 0) (T 0) := by
      simpa [T] using hreg (0 : Fin (n + 1))
    have htested : ε * ((T 0).card : ℝ) ≤ ((W 0).card : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1 - ε)
        (Nat.cast_nonneg _)).trans (hWsize 0).2
    obtain ⟨A, hAsub, hAsize, hAdeg⟩ :=
      clean_source G hε (hS 0) (hWsize 0).1 htested hfirst.1 hfirst.2
    refine ⟨Fin.cons A W, ?_, ?_, ?_⟩
    · simpa only [← Fin.succ_last, Fin.cons_succ, T] using hWlast
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using And.intro hAsub hAsize.le
      · simpa only [Fin.cons_succ, T] using hWsize j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using hAdeg
      · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hWdeg j

#print axioms few_bad_into_sublist
#print axioms clean_source
#print axioms clean_arm_backwards

end Erdos559.CycleArmCleaning
