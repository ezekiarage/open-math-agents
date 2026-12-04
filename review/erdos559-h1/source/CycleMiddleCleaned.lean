import CycleArmCleaning

/-!
Cleaning the middle lists before the first-free partition. The original
lists may meet across nonconsecutive layers.
-/

open scoped Classical

namespace Erdos559.CycleMiddleCleaned

open CycleArmCleaning CycleRegularSlicing

/-- Extend a finite profile to the natural-number indexing used by the
first-free path argument. -/
def extendFinProfile {α : Type*} {b : ℕ} (f : Fin (b + 1) → α) (fallback : α)
    (i : ℕ) : α :=
  if hi : i < b + 1 then f ⟨i, hi⟩ else fallback

@[simp] theorem extendFinProfile_val {α : Type*} {b : ℕ} (f : Fin (b + 1) → α)
    (fallback : α) (i : Fin (b + 1)) : extendFinProfile f fallback i.val = f i := by
  rw [extendFinProfile, dif_pos i.isLt]

@[simp] theorem extendFinProfile_zero {α : Type*} {b : ℕ} (f : Fin (b + 1) → α)
    (fallback : α) : extendFinProfile f fallback 0 = f 0 := by
  simpa only [Fin.val_zero] using extendFinProfile_val f fallback (0 : Fin (b + 1))

/-- The backward cleaning yields a common degree lower bound at the
initial list and at every forward row. -/
theorem clean_middle_lists {N b : ℕ} (G : SimpleGraph (Fin N)) {ε p γ ρ β : ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hp : 0 < p) (hp1 : p ≤ 1) (hρ : 0 < ρ) (hεγ : ε ≤ γ)
    (hβstart : β ≤ (1 - ε) * ρ) (hβrow : β ≤ (γ - ε) * (1 - ε) * ρ)
    (S : Fin (b + 1) → Finset (Fin N))
    (hsize : ∀ i, ρ * (N : ℝ) * p ≤ ((S i).card : ℝ))
    (hregular : ∀ i : Fin b,
      γ * p ≤ (G.edgeDensity (S i.castSucc) (S i.succ) : ℝ) ∧
      SparseRegular G ε p (S i.castSucc) (S i.succ)) :
    ∃ U : Fin (b + 1) → Finset (Fin N), U (Fin.last b) = S (Fin.last b) ∧
      (∀ i, U i ⊆ S i ∧ (1 - ε) * ρ * (N : ℝ) * p ≤ ((U i).card : ℝ)) ∧
      β * ((N : ℝ) * p ^ 2) ≤ ((U 0).card : ℝ) ∧
      ∀ (i : Fin b) (v : Fin N), v ∈ U i.castSucc →
        β * ((N : ℝ) * p ^ 2) ≤ (((U i.succ).filter (G.Adj v)).card : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hS (i : Fin (b + 1)) : (S i).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos (mul_pos hρ hNpos) hp).trans_le (hsize i)))
  obtain ⟨U, hlast, hretained, hdegree⟩ :=
    clean_arm_backwards G hε hεhalf S hS hregular
  have hremain : 0 ≤ 1 - ε := by linarith
  have hU (i : Fin (b + 1)) : (1 - ε) * ρ * (N : ℝ) * p ≤ ((U i).card : ℝ) := calc
    _ = (1 - ε) * (ρ * (N : ℝ) * p) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hsize i) hremain).trans (hretained i).2
  refine ⟨U, hlast, fun i => ⟨(hretained i).1, hU i⟩, ?_, ?_⟩
  · have hpsq : p ^ 2 ≤ p := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hp1 hp.le
    calc
      _ ≤ ((1 - ε) * ρ) * ((N : ℝ) * p ^ 2) :=
        mul_le_mul_of_nonneg_right hβstart (by positivity)
      _ = ((1 - ε) * ρ * (N : ℝ)) * p ^ 2 := by ring
      _ ≤ ((1 - ε) * ρ * (N : ℝ)) * p :=
        mul_le_mul_of_nonneg_left hpsq (by positivity)
      _ ≤ _ := hU 0
  · intro i v hv
    calc
      _ ≤ ((γ - ε) * (1 - ε) * ρ) * ((N : ℝ) * p ^ 2) :=
        mul_le_mul_of_nonneg_right hβrow (by positivity)
      _ = ((γ - ε) * p) * ((1 - ε) * ρ * (N : ℝ) * p) := by ring
      _ ≤ ((γ - ε) * p) * (U i.succ).card :=
        mul_le_mul_of_nonneg_left (hU i.succ) (mul_nonneg (sub_nonneg.mpr hεγ) hp.le)
      _ ≤ _ := hdegree i v hv

#print axioms clean_middle_lists

end Erdos559.CycleMiddleCleaned
