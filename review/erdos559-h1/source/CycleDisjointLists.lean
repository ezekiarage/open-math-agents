import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card

/-!
Greedy disjoint trimming for the bounded-length case of Conlon–Nenadov–Trujić,
*The size-Ramsey number of cubic graphs*, Lemma 4.2 (arXiv:2110.01897).
-/

namespace Erdos559.CycleDisjointLists

open scoped BigOperators

/-- If every candidate set covers the total size requested over a finite set of
layers, the requests can be met by pairwise disjoint subsets. -/
theorem exists_disjoint_trimming {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (s : Finset ι) (T : ι → Finset V) (size : ι → ℕ)
    (hsize : ∀ i ∈ s, (∑ j ∈ s, size j) ≤ (T i).card) :
    ∃ U : ι → Finset V,
      (∀ i ∈ s, U i ⊆ T i ∧ (U i).card = size i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert i s hi ih =>
    have hsize' (j : ι) (hj : j ∈ s) : (∑ a ∈ s, size a) ≤ (T j).card := by
      have h := hsize j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi] at h
      omega
    obtain ⟨U, hU, hdisj⟩ := ih hsize'
    let used := s.biUnion U
    have hused : used.card ≤ ∑ j ∈ s, size j := calc
      used.card ≤ ∑ j ∈ s, (U j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ s, size j := Finset.sum_congr rfl fun j hj => (hU j hj).2
    have hroom : size i ≤ ((T i) \ used).card := by
      have hfull := hsize i (Finset.mem_insert_self i s)
      rw [Finset.sum_insert hi] at hfull
      have hsplit : (T i).card ≤ ((T i) \ used).card + used.card :=
        Finset.card_le_card_sdiff_add_card
      omega
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq hroom
    have hnewDisjoint (j : ι) (hj : j ∈ s) : Disjoint A (U j) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxA hxU
      exact (Finset.mem_sdiff.mp (hA hxA)).2 (Finset.mem_biUnion.mpr ⟨j, hj, hxU⟩)
    let W (j : ι) := if j = i then A else U j
    refine ⟨W, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [W, if_pos rfl] using
          And.intro (hA.trans Finset.sdiff_subset) hcard
      · simpa only [W, if_neg (ne_of_mem_of_not_mem hj hi)] using hU j hj
    · intro j hj k hk hjk
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · have hk' : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hjk.symm
        simpa only [W, if_pos rfl, if_neg hjk.symm] using hnewDisjoint k hk'
      · have hji := ne_of_mem_of_not_mem hjs hi
        rcases Finset.mem_insert.mp hk with rfl | hks
        · simpa only [W, if_neg hji, if_pos rfl] using (hnewDisjoint j hjs).symm
        · simpa only [W, if_neg hji, if_neg (ne_of_mem_of_not_mem hks hi)] using
            hdisj j hjs k hks hjk

/-- Equal quotas over all layers of a cycle of length `L`. -/
theorem exists_uniform_disjoint_trimming {V : Type*} [DecidableEq V]
    {L q : ℕ} (T : Fin L → Finset V) (hsize : ∀ i, L * q ≤ (T i).card) :
    ∃ U : Fin L → Finset V, (∀ i, U i ⊆ T i ∧ (U i).card = q) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  obtain ⟨U, hU, hdisj⟩ :=
    exists_disjoint_trimming Finset.univ T (fun _ => q) (by
      intro i _
      simpa using hsize i)
  exact ⟨U, fun i => hU i (Finset.mem_univ _),
    fun {i j} hij => hdisj i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩

/-- The paper's `m / (2 * L)` trimming keeps the same size in every layer. -/
theorem short_cycle_trim {V : Type*} [DecidableEq V]
    {L m : ℕ} (T : Fin L → Finset V) (hsize : ∀ i, m ≤ (T i).card) :
    ∃ U : Fin L → Finset V, (∀ i, U i ⊆ T i ∧ (U i).card = m / (2 * L)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  apply exists_uniform_disjoint_trimming T
  intro i
  calc
    L * (m / (2 * L)) ≤ (2 * L) * (m / (2 * L)) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = (m / (2 * L)) * (2 * L) := Nat.mul_comm _ _
    _ ≤ m := Nat.div_mul_le_self _ _
    _ ≤ (T i).card := hsize i

/-- For all lengths through `4 * ℓ`, the same smaller quota can be used. -/
theorem short_cycle_uniform_trim {V : Type*} [DecidableEq V]
    {ℓ L m : ℕ} (hL : L ≤ 4 * ℓ) (T : Fin L → Finset V)
    (hsize : ∀ i, m ≤ (T i).card) :
    ∃ U : Fin L → Finset V, (∀ i, U i ⊆ T i ∧ (U i).card = m / (8 * ℓ)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  apply exists_uniform_disjoint_trimming T
  intro i
  calc
    L * (m / (8 * ℓ)) ≤ (8 * ℓ) * (m / (8 * ℓ)) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = (m / (8 * ℓ)) * (8 * ℓ) := Nat.mul_comm _ _
    _ ≤ m := Nat.div_mul_le_self _ _
    _ ≤ (T i).card := hsize i

/-- If the quota is nonzero, rounding down to a natural number loses at
most a factor of two. -/
theorem le_twice_mul_div {m a : ℕ} (ha : 0 < a) (hm : a ≤ m) :
    m ≤ (2 * a) * (m / a) := by
  have hquot : 1 ≤ m / a := (Nat.le_div_iff_mul_le ha).2 (by simpa using hm)
  have hcovered : a ≤ a * (m / a) := by
    simpa using Nat.mul_le_mul_left a hquot
  calc
    m = a * (m / a) + m % a := (Nat.div_add_mod _ _).symm
    _ ≤ a * (m / a) + a * (m / a) :=
      Nat.add_le_add_left ((Nat.mod_lt _ ha).le.trans hcovered) _
    _ = (2 * a) * (m / a) := by rw [Nat.mul_assoc, two_mul]

/-- At the uniform quota, every trimmed list keeps at least a
`1 / (16 * ℓ)` fraction of its original list once the floor is nonzero. -/
theorem short_cycle_uniform_trim_fraction {V : Type*} [DecidableEq V]
    {ℓ L m : ℕ} (hℓ : 0 < ℓ) (hL : L ≤ 4 * ℓ) (hm : 8 * ℓ ≤ m)
    (T : Fin L → Finset V) (hsize : ∀ i, (T i).card = m) :
    ∃ U : Fin L → Finset V,
      (∀ i, U i ⊆ T i ∧ (U i).card = m / (8 * ℓ) ∧ (T i).card ≤ (16 * ℓ) * (U i).card) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  obtain ⟨U, hU, hdisj⟩ := short_cycle_uniform_trim hL T (fun i => (hsize i).ge)
  have hretained := le_twice_mul_div (by omega : 0 < 8 * ℓ) hm
  refine ⟨U, fun i => ⟨(hU i).1, (hU i).2, ?_⟩, hdisj⟩
  rw [hsize i, (hU i).2, show 16 * ℓ = 2 * (8 * ℓ) by omega]
  exact hretained

/-- A transversal map through disjoint trimmed layers is injective and still
takes its values in the original candidate lists. -/
theorem embed_cycle_of_disjoint_layers {V : Type*} {L : ℕ} [NeZero L]
    (G : SimpleGraph V) (T U : Fin L → Finset V)
    (hsub : ∀ i, U i ⊆ T i) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (f : Fin L → V) (hf : ∀ i, f i ∈ U i)
    (hcycle : ∀ i, G.Adj (f i) (f (i + 1))) :
    ∃ g : Fin L ↪ V, (∀ i, g i ∈ T i) ∧ ∀ i, G.Adj (g i) (g (i + 1)) := by
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj hij) (hf i) (h ▸ hf j)
  exact ⟨⟨f, hinj⟩, fun i => hsub i (hf i), hcycle⟩

/-- Relate the ordered condition in the nested hypothesis to a graph copy
of Mathlib's cycle graph. Extra edges between chosen vertices are allowed. -/
theorem list_cycle_iff_copy {V : Type*} {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (G : SimpleGraph V) (T : Fin L → Finset V) :
    (∃ f : Fin L ↪ V, (∀ i, f i ∈ T i) ∧ ∀ i, G.Adj (f i) (f (i + 1))) ↔
      ∃ C : (SimpleGraph.cycleGraph L).Copy G, ∀ i, C i ∈ T i := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  constructor
  · rintro ⟨f, hT, hcycle⟩
    refine ⟨SimpleGraph.Hom.toCopy ⟨f, ?_⟩ f.injective, hT⟩
    intro i j hij
    rcases SimpleGraph.cycleGraph_adj.mp hij with h | h
    · have hi : i = j + 1 := by
        calc
          i = (i - j) + j := (sub_add_cancel _ _).symm
          _ = j + 1 := by
            rw [h]
            exact add_comm _ _
      rw [hi]
      exact (hcycle j).symm
    · have hj : j = i + 1 := by
        calc
          j = (j - i) + i := (sub_add_cancel _ _).symm
          _ = i + 1 := by
            rw [h]
            exact add_comm _ _
      rw [hj]
      exact hcycle i
  · rintro ⟨C, hT⟩
    refine ⟨⟨C, C.injective⟩, hT, fun i => C.toHom.map_adj ?_⟩
    exact SimpleGraph.cycleGraph_adj.mpr (.inr (by simp))

#print axioms exists_disjoint_trimming
#print axioms short_cycle_trim
#print axioms short_cycle_uniform_trim_fraction
#print axioms embed_cycle_of_disjoint_layers
#print axioms list_cycle_iff_copy

end Erdos559.CycleDisjointLists
