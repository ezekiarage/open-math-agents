import CycleLongClosure
import CycleArmReservations
import CycleRegularSlicing

/-!
The reserved positions and edge orientations in the long-cycle case.
The two arms meet at the root and contain both endpoints of the middle
path. Only their interior vertices are excluded from the middle path.
-/

open scoped Classical

namespace Erdos559.CycleLongGeometry

open CycleLongClosure CycleDisjointLists CycleArmReservations CycleRegularSlicing

variable {V : Type*} {a b c L : ℕ}

theorem leftIndex_injective (hL : (a + 1) + (b + 1) + (c + 1) = L) :
    Function.Injective (leftIndex hL) := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin L => k.val) h)

theorem middleIndex_injective (hL : (a + 1) + (b + 1) + (c + 1) = L) :
    Function.Injective (middleIndex hL) := by
  intro i j h
  have he := congrArg Fin.val h
  change a + 1 + i.val = a + 1 + j.val at he
  exact Fin.ext (by omega)

theorem rightIndex_injective (hL : (a + 1) + (b + 1) + (c + 1) = L) :
    Function.Injective (rightIndex hL) := by
  intro i j h
  have he := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  simp only [rightIndex] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

theorem leftIndex_step (hL : (a + 1) + (b + 1) + (c + 1) = L) [NeZero L]
    (i : Fin (a + 1)) : leftIndex hL i.succ = leftIndex hL i.castSucc + 1 := by
  apply Fin.ext
  have hi := i.isLt
  have hOne : (1 : Fin L).val = 1 := by
    change 1 % L = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [leftIndex, Fin.val_add, Fin.val_castSucc, Fin.val_succ, hOne]
  rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]

theorem middleIndex_step (hL : (a + 1) + (b + 1) + (c + 1) = L) [NeZero L]
    (i : Fin b) : middleIndex hL i.succ = middleIndex hL i.castSucc + 1 := by
  apply Fin.ext
  have hi := i.isLt
  have hOne : (1 : Fin L).val = 1 := by
    change 1 % L = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [middleIndex, Fin.val_add, Fin.val_castSucc, Fin.val_succ, hOne]
  rw [Nat.mod_eq_of_lt (by omega : a + 1 + i.val + 1 < L)]
  omega

theorem rightIndex_step (hL : (a + 1) + (b + 1) + (c + 1) = L) [NeZero L]
    (i : Fin (c + 2)) : rightIndex hL i.castSucc = rightIndex hL i.succ + 1 := by
  apply Fin.ext
  have hi := i.isLt
  have hOne : (1 : Fin L).val = 1 := by
    change 1 % L = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hs : i.val + 1 ≠ 0 := by omega
  simp only [rightIndex, Fin.val_add, Fin.val_castSucc, Fin.val_succ, hOne, if_neg hs]
  by_cases hz : i.val = 0
  · rw [if_pos hz, hz]
    have h : L - (0 + 1) + 1 = L := by omega
    rw [h, Nat.mod_self]
  · rw [if_neg hz, Nat.mod_eq_of_lt (by omega : L - (i.val + 1) + 1 < L)]
    omega

/-- All indices used by the arms, counting the common root once. -/
noncomputable def reservedIndices (hL : (a + 1) + (b + 1) + (c + 1) = L) : Finset (Fin L) :=
  Finset.univ.image (leftIndex hL) ∪ ((Finset.univ : Finset (Fin (c + 3))).erase 0).image (rightIndex hL)

theorem left_protected (hL : (a + 1) + (b + 1) + (c + 1) = L) (i : Fin (a + 2)) :
    leftIndex hL i ∈ reservedIndices hL :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem right_protected (hL : (a + 1) + (b + 1) + (c + 1) = L) [NeZero L]
    (i : Fin (c + 3)) : rightIndex hL i ∈ reservedIndices hL := by
  by_cases hi : i = 0
  · rw [hi, rightIndex_zero hL, ← leftIndex_zero hL]
    exact left_protected hL 0
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))

theorem protected_card (ℓ : ℕ) (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (ha : a + 1 = ℓ) (hc : c + 2 = ℓ) : (reservedIndices hL).card ≤ 2 * ℓ + 1 := by
  have hLcard : (Finset.univ : Finset (Fin (a + 2))).card = a + 2 := by simp
  have hRcard : ((Finset.univ : Finset (Fin (c + 3))).erase 0).card = c + 2 := by simp
  calc
    _ ≤ (Finset.univ.image (leftIndex hL)).card +
      (((Finset.univ : Finset (Fin (c + 3))).erase 0).image (rightIndex hL)).card :=
      Finset.card_union_le _ _
    _ ≤ (a + 2) + (c + 2) := add_le_add
      (Finset.card_image_le.trans_eq hLcard) (Finset.card_image_le.trans_eq hRcard)
    _ = _ := by omega

theorem left_interior_ne_middle (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (i : Fin (a + 1)) (j : Fin (b + 1)) : leftIndex hL i.castSucc ≠ middleIndex hL j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = a + 1 + j.val at he
  have := i.isLt
  omega

private theorem right_interior_val (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (i : Fin (c + 1)) : (rightIndex hL (rightInterior i)).val = a + 1 + (b + 1) + i.val := by
  have hi := i.isLt
  have hne : c + 1 - i.val ≠ 0 := by omega
  change (if c + 1 - i.val = 0 then 0 else L - (c + 1 - i.val)) = a + 1 + (b + 1) + i.val
  rw [if_neg hne]
  omega

theorem right_interior_ne_middle (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (i : Fin (c + 1)) (j : Fin (b + 1)) : rightIndex hL (rightInterior i) ≠ middleIndex hL j := by
  intro h
  have he := congrArg Fin.val h
  rw [right_interior_val] at he
  change a + 1 + (b + 1) + i.val = a + 1 + j.val at he
  have := j.isLt
  omega

theorem left_interior_ne_right (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (i : Fin (a + 1)) (j : Fin (c + 1)) : leftIndex hL i.castSucc ≠ rightIndex hL (rightInterior j) := by
  intro h
  have he := congrArg Fin.val h
  rw [right_interior_val] at he
  change i.val = a + 1 + (b + 1) + j.val at he
  have := i.isLt
  omega

/-- Choose and trim the cyclic lists while keeping disjoint reservations
and a uniform fraction of every original list. -/
theorem reserve_for_cut (ℓ m : ℕ) (hℓ : 0 < ℓ) (hm : 4 * ℓ ≤ m)
    (hL : (a + 1) + (b + 1) + (c + 1) = L) (ha : a + 1 = ℓ) (hc : c + 2 = ℓ)
    (T : Fin L → Finset V) (hsize : ∀ i, (T i).card = m) :
    ∃ U : Fin L → Finset V,
      (∀ i, U i ⊆ T i ∧ m ≤ 8 * ℓ * (U i).card) ∧
      (∀ i ∈ reservedIndices hL, (U i).card = m / (4 * ℓ)) ∧
      ∀ i ∈ reservedIndices hL, ∀ j, i ≠ j → Disjoint (U i) (U j) := by
  obtain ⟨U, hU, hq, _, hrest, hdis⟩ := reserve_long_cycle_lists hℓ (reservedIndices hL)
    (protected_card ℓ hL ha hc) T (fun i => (hsize i).ge)
  refine ⟨U, fun i => ⟨hU i, ?_⟩, hq, hdis⟩
  by_cases ih : i ∈ reservedIndices hL
  · rw [hq i ih]
    simpa only [show 2 * (4 * ℓ) = 8 * ℓ by omega] using
      le_twice_mul_div (a := 4 * ℓ) (m := m) (by omega) hm
  · exact (hrest i ih).2.trans (Nat.mul_le_mul_right _ (by omega))

theorem pair_regular_symm (G : SimpleGraph V) (X Y : Finset V) {ε p γ : ℝ}
    (h : γ * p ≤ (G.edgeDensity X Y : ℝ) ∧ SparseRegular G ε p X Y) :
    γ * p ≤ (G.edgeDensity Y X : ℝ) ∧ SparseRegular G ε p Y X := by
  refine ⟨by rw [G.edgeDensity_comm Y X]; exact h.1, ?_⟩
  intro A hA B hB hsizeA hsizeB
  rw [G.edgeDensity_comm A B, G.edgeDensity_comm Y X]
  exact h.2 B hB A hA hsizeB hsizeA

#print axioms reserve_for_cut
#print axioms pair_regular_symm
#print axioms rightIndex_step

end Erdos559.CycleLongGeometry
