import CycleDisjointLists

/-!
The finite reservation step for the long-cycle case of Conlon–Nenadov–Trujić,
Lemma 4.2 (https://arxiv.org/html/2110.01897v2#S4). Reserve disjoint pieces
in the layers used by the arms, including the endpoint layers. Remove their
union from every other candidate list.
-/

namespace Erdos559.CycleArmReservations

open scoped BigOperators

/-- At most `2 * ℓ + 1` layers can reserve `m / (4 * ℓ)` vertices each.
After avoiding every reservation, each other layer keeps at least one quarter
of the original lower bound `m`. Two nonreserved layers can still intersect. -/
theorem reserve_long_cycle_lists {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    {ℓ m : ℕ} (hℓ : 0 < ℓ) (s : Finset ι) (hcount : s.card ≤ 2 * ℓ + 1)
    (T : ι → Finset V) (hsize : ∀ i, m ≤ (T i).card) :
    ∃ U : ι → Finset V,
      (∀ i, U i ⊆ T i) ∧
      (∀ i ∈ s, (U i).card = m / (4 * ℓ)) ∧
      (s.biUnion U).card ≤ (2 * ℓ + 1) * (m / (4 * ℓ)) ∧
      (∀ i ∉ s, U i = T i \ s.biUnion U ∧ m ≤ 4 * (U i).card) ∧
      ∀ i ∈ s, ∀ j, i ≠ j → Disjoint (U i) (U j) := by
  let q := m / (4 * ℓ)
  have quotaFits : q * (4 * ℓ) ≤ m := Nat.div_mul_le_self m (4 * ℓ)
  have totalFits : s.card * q ≤ m := calc
    _ ≤ (4 * ℓ) * q := Nat.mul_le_mul_right q (by omega)
    _ = q * (4 * ℓ) := Nat.mul_comm _ _
    _ ≤ m := quotaFits
  obtain ⟨R, hR, hdisjoint⟩ :=
    CycleDisjointLists.exists_disjoint_trimming s T (fun _ => q) (by
      intro i _
      simpa using totalFits.trans (hsize i))
  let used := s.biUnion R
  let U (i : ι) := if i ∈ s then R i else T i \ used
  have hUsed : s.biUnion U = used :=
    Finset.biUnion_congr rfl fun i hi => by simp [U, hi]
  have usedBound : used.card ≤ (2 * ℓ + 1) * q := calc
    used.card ≤ ∑ i ∈ s, (R i).card := Finset.card_biUnion_le
    _ = ∑ _i ∈ s, q := Finset.sum_congr rfl fun i hi => (hR i hi).2
    _ = s.card * q := by simp
    _ ≤ (2 * ℓ + 1) * q := Nat.mul_le_mul_right q hcount
  have usedFraction : 4 * used.card ≤ 3 * m := calc
    _ ≤ 4 * ((2 * ℓ + 1) * q) := Nat.mul_le_mul_left 4 usedBound
    _ = (4 * (2 * ℓ + 1)) * q := (Nat.mul_assoc _ _ _).symm
    _ ≤ (3 * (4 * ℓ)) * q := Nat.mul_le_mul_right q (by omega)
    _ = 3 * (q * (4 * ℓ)) := by rw [Nat.mul_assoc, Nat.mul_comm (4 * ℓ) q]
    _ ≤ 3 * m := Nat.mul_le_mul_left 3 quotaFits
  refine ⟨U, ?_, ?_, by rw [hUsed]; exact usedBound, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simpa only [U, if_pos hi] using (hR i hi).1
    · simpa only [U, if_neg hi] using (Finset.sdiff_subset : T i \ used ⊆ T i)
  · intro i hi
    simpa only [U, if_pos hi] using (hR i hi).2
  · intro i hi
    have splitBound : (T i).card ≤ (T i \ used).card + used.card :=
      Finset.card_le_card_sdiff_add_card
    have retained : m ≤ 4 * (T i \ used).card := by
      have := hsize i
      omega
    rw [hUsed]
    exact ⟨if_neg hi, by simpa only [U, if_neg hi] using retained⟩
  · intro i hi j hij
    by_cases hj : j ∈ s
    · simpa only [U, if_pos hi, if_pos hj] using hdisjoint i hi j hj hij
    · rw [show U i = R i from if_pos hi, show U j = T j \ used from if_neg hj]
      exact Finset.disjoint_left.mpr fun x hx hxj =>
        (Finset.mem_sdiff.mp hxj).2 (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)

end Erdos559.CycleArmReservations

#print axioms Erdos559.CycleArmReservations.reserve_long_cycle_lists
