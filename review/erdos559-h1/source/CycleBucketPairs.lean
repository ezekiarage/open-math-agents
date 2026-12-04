import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
The greedy selection of disjoint common-neighbor constraints in
Conlon–Nenadov–Trujić, *The size-Ramsey number of cubic graphs*, Lemma 4.1.
-/

namespace Erdos559.CycleBucketPairs

open scoped BigOperators

/-- Select disjoint nonempty sets from a bounded-size, bounded-incidence
family. Each greedy selection removes at most `size * incidence` candidates. -/
theorem exists_disjoint_incidence_packing
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S : Finset I) (C : I → Finset V) (size incidence : ℕ)
    (hnonempty : ∀ i ∈ S, (C i).Nonempty)
    (hsize : ∀ i ∈ S, (C i).card ≤ size)
    (hincidence : ∀ v, (S.filter (fun i => v ∈ C i)).card ≤ incidence) :
    ∃ J : Finset I, J ⊆ S ∧ S.card ≤ (size * incidence) * J.card ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (C i) (C j) := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    let removed := (C i).biUnion fun v => S.filter (fun j => v ∈ C j)
    have removed_subset : removed ⊆ S := by
      intro j hj
      obtain ⟨v, _, hfilter⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hfilter).1
    have hi_removed : i ∈ removed := by
      obtain ⟨v, hv⟩ := hnonempty i hi
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hi, hv⟩⟩
    have removed_bound : removed.card ≤ size * incidence := calc
      removed.card ≤ ∑ v ∈ C i, (S.filter (fun j => v ∈ C j)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ C i, incidence := Finset.sum_le_sum (fun v _ => hincidence v)
      _ = (C i).card * incidence := by simp
      _ ≤ size * incidence := Nat.mul_le_mul_right _ (hsize i hi)
    let rest := S \ removed
    have rest_subset : rest ⊆ S := Finset.sdiff_subset
    have hi_rest : i ∉ rest := fun h => (Finset.mem_sdiff.mp h).2 hi_removed
    have rest_strict : rest ⊂ S :=
      (Finset.ssubset_iff_of_subset rest_subset).mpr ⟨i, hi, hi_rest⟩
    have rest_incidence (v : V) :
        (rest.filter (fun j => v ∈ C j)).card ≤ incidence :=
      (Finset.card_le_card (Finset.filter_subset_filter _ rest_subset)).trans (hincidence v)
    obtain ⟨J, hJ, hcard, hseparate⟩ := ih rest rest_strict
      (fun j hj => hnonempty j (rest_subset hj))
      (fun j hj => hsize j (rest_subset hj)) rest_incidence
    have hi_J : i ∉ J := fun hj => hi_rest (hJ hj)
    have hdisjoint (j : I) (hj : j ∈ J) : Disjoint (C i) (C j) :=
      Finset.disjoint_left.mpr fun v hvi hvj =>
        (Finset.mem_sdiff.mp (hJ hj)).2
          (Finset.mem_biUnion.mpr
            ⟨v, hvi, Finset.mem_filter.mpr ⟨rest_subset (hJ hj), hvj⟩⟩)
    refine ⟨insert i J, Finset.insert_subset_iff.mpr ⟨hi, hJ.trans rest_subset⟩, ?_, ?_⟩
    · calc
        S.card = rest.card + removed.card :=
          (Finset.card_sdiff_add_card_eq_card removed_subset).symm
        _ ≤ (size * incidence) * J.card + size * incidence :=
          Nat.add_le_add hcard removed_bound
        _ = (size * incidence) * (insert i J).card := by
          rw [Finset.card_insert_of_notMem hi_J, Nat.mul_add, Nat.mul_one]
    · intro j hj k hk hjk
      rcases Finset.mem_insert.mp hj with rfl | hjJ
      · exact hdisjoint k ((Finset.mem_insert.mp hk).resolve_left hjk.symm)
      · rcases Finset.mem_insert.mp hk with rfl | hkJ
        · exact (hdisjoint j hjJ).symm
        · exact hseparate j hjJ k hkJ hjk
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact ⟨∅, by simp, by simp, by simp⟩

/-- The two vertices in each common-neighbor constraint are distinct.
Bounded repetition of the predecessor and of the external anchor gives the
`4 * Δ` loss used for the bucket argument. -/
theorem exists_disjoint_anchor_pairs {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S : Finset I) (predecessor anchor : I → V) (Δ : ℕ)
    (hneq : ∀ i ∈ S, predecessor i ≠ anchor i)
    (hpre : ∀ v, (S.filter (fun i => predecessor i = v)).card ≤ Δ)
    (hanchor : ∀ v, (S.filter (fun i => anchor i = v)).card ≤ Δ) :
    ∃ J : Finset I, J ⊆ S ∧ S.card ≤ (4 * Δ) * J.card ∧
      (∀ i ∈ J, ({predecessor i, anchor i} : Finset V).card = 2) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        Disjoint ({predecessor i, anchor i} : Finset V) {predecessor j, anchor j} := by
  let C (i : I) : Finset V := {predecessor i, anchor i}
  have hnonempty (i : I) : (C i).Nonempty :=
    ⟨predecessor i, Finset.mem_insert_self _ _⟩
  have hcard (i : I) (hi : i ∈ S) : (C i).card = 2 :=
    Finset.card_pair_eq_two_iff.mpr (hneq i hi)
  have hincidence (v : V) : (S.filter (fun i => v ∈ C i)).card ≤ 2 * Δ := by
    let P := S.filter (fun i => predecessor i = v)
    let A := S.filter (fun i => anchor i = v)
    have hcovered : S.filter (fun i => v ∈ C i) ⊆ P ∪ A := by
      intro i hi
      obtain ⟨hiS, hv⟩ := Finset.mem_filter.mp hi
      change v ∈ ({predecessor i, anchor i} : Finset V) at hv
      rcases Finset.mem_insert.mp hv with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hiS, h.symm⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hiS, (Finset.mem_singleton.mp h).symm⟩))
    calc
      _ ≤ (P ∪ A).card := Finset.card_le_card hcovered
      _ ≤ P.card + A.card := Finset.card_union_le _ _
      _ ≤ Δ + Δ := Nat.add_le_add (hpre v) (hanchor v)
      _ = 2 * Δ := by omega
  obtain ⟨J, hJ, hbound, hseparate⟩ := exists_disjoint_incidence_packing S C 2 (2 * Δ)
    (fun i _ => hnonempty i) (fun i hi => (hcard i hi).le) hincidence
  have hfactor : 2 * (2 * Δ) = 4 * Δ := by omega
  exact ⟨J, hJ, by simpa only [hfactor] using hbound, fun i hi => hcard i (hJ hi), hseparate⟩

#print axioms exists_disjoint_incidence_packing
#print axioms exists_disjoint_anchor_pairs

end Erdos559.CycleBucketPairs
