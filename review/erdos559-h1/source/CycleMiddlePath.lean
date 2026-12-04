import CycleGreedyPath
import CycleAmbientBounds
import Mathlib.Data.Fin.Embedding

/-!
The first-free bucket argument along the middle path in
Conlon–Nenadov–Trujić, *The size-Ramsey number of cubic graphs*, Lemmas 4.1
and 4.2. The random common-neighborhood window and the bucket degree lower
bound are inputs.
-/

namespace Erdos559.CycleMiddlePath

open Erdos559.CycleFirstFreeBuckets Erdos559.CycleBucketCapacities Erdos559.CycleGreedyPath
open unitInterval
open scoped Classical

/-- The good ambient graph's two-sided window, including singleton tests. -/
def DisjointWindow {N : ℕ} (A : SimpleGraph (Fin N)) (p δ : ℝ) : Prop :=
  ∀ (k : ℕ) (J : Finset (Fin k)) (P : Fin k → Finset (Fin N)),
    J.card ≤ max 1 ⌊δ / p ^ 2⌋₊ →
    (∀ i ∈ J, (P i).card = 2) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) →
    (1 - δ) * ((N : ℝ) * p ^ 2) * (J.card : ℝ) ≤
      ((J.biUnion fun i => commonList A (P i)).card : ℝ) ∧
    ((J.biUnion fun i => commonList A (P i)).card : ℝ) ≤
      (1 + δ) * ((N : ℝ) * p ^ 2) * (J.card : ℝ)

/-- The checked ambient event provides the window for every prefix length. -/
theorem DisjointWindow.of_goodGraphs {N : ℕ} {A : SimpleGraph (Fin N)} (p : I) (δ : ℝ)
    (hp : 0 < (p : ℝ)) (hδ : 0 ≤ δ)
    (hA : A ∈ Erdos559.CycleCommonNeighborFullUniform.goodGraphs p δ) :
    DisjointWindow A (p : ℝ) δ := by
  intro k J P hquota hsize hdisj
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    (Erdos559.CycleAmbientBounds.disjoint_family_window p δ hp hδ hA J P hquota hsize hdisj)

private theorem pair_upper {N : ℕ} {A : SimpleGraph (Fin N)} {p δ : ℝ}
    (hwindow : DisjointWindow A p δ) {u a : Fin N} (hne : u ≠ a) :
    ((commonList A {u, a}).card : ℝ) ≤ (1 + δ) * ((N : ℝ) * p ^ 2) := by
  have hw := hwindow 1 ({0} : Finset (Fin 1)) (fun _ => {u, a})
    (by simpa only [Finset.card_singleton] using le_max_left 1 ⌊δ / p ^ 2⌋₊)
    (fun _ _ => Finset.card_pair_eq_two_iff.mpr hne)
    (fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim)
  have hUnion : ({0} : Finset (Fin 1)).biUnion (fun _ => commonList A {u, a}) =
      commonList A {u, a} := by
    ext v
    simp
  simpa only [Finset.card_singleton, Nat.cast_one, mul_one, hUnion] using hw.2

private def previous {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem previous_succ {k : ℕ} (i : Fin k) : previous i.succ = i.castSucc := by
  apply Fin.ext
  exact Nat.add_sub_cancel i.val 1

set_option maxHeartbeats 800000 in
/-- Each prefix has an actual first-free extension under the ambient window,
the geometric capacities, and the per-row minimum in every bucket. -/
theorem exists_rooted_middle_path {N m Δ last : ℕ} {A G : SimpleGraph (Fin N)}
    (hG : G ≤ A) (T : ℕ → Finset (Fin N)) (anchor : ℕ → Fin N)
    (part : Fin N → ℕ) (root : Fin N) (hroot : root ∈ T 0) (hrootBucket : part root = 0)
    (hanchored : ∀ i ≤ m, ∀ v ∈ T i, G.Adj (anchor i) v)
    (hexclude : ∀ i < m, anchor (i + 1) ∉ T i)
    (hAnchorMultiplicity : ∀ v,
      ((Finset.univ : Finset (Fin (m + 1))).filter fun i => anchor i.val = v).card ≤ Δ)
    (hΔ : 1 ≤ Δ) {p c C δ degree : ℝ}
    (hN : 0 < (N : ℝ)) (hp : 0 < p) (hc : 0 ≤ c) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsmall : C ≤ (N : ℝ) * p ^ 2) (hbudget : 2 * c * C ≤ δ)
    (hgain : 0 < degree - ((1 + δ) * ((N : ℝ) * p ^ 2) - (1 - δ) * ((N : ℝ) * p ^ 2)))
    (hscale : (4 * Δ : ℝ) ≤
      (degree - ((1 + δ) * ((N : ℝ) * p ^ 2) - (1 - δ) * ((N : ℝ) * p ^ 2))) *
        (C / ((N : ℝ) * p ^ 2)))
    (hLength : ((m + 1 : ℕ) : ℝ) ≤ c * (N : ℝ))
    (hterminal : capacity c (N : ℝ) (C / ((N : ℝ) * p ^ 2)) last = 0)
    (hdegree : ∀ i < m, ∀ v ∈ T i, ∀ j ≤ last,
      degree ≤ ((candidates G T part (i + 1) v j).card : ℝ))
    (hwindow : DisjointWindow A p δ) :
    ∃ f : Fin (m + 1) ↪ Fin N, f 0 = root ∧ (∀ i, f i ∈ T i.val) ∧
      ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ) := by
  have hdegreePos : 0 < degree := calc
    0 ≤ (2 * δ) * ((N : ℝ) * p ^ 2) := by positivity
    _ = (1 + δ) * ((N : ℝ) * p ^ 2) - (1 - δ) * ((N : ℝ) * p ^ 2) := by ring
    _ < degree := sub_pos.mp hgain
  suffices h : ∃ P : Prefix G T part last m, P.assigned 0 = root by
    obtain ⟨P, hP⟩ := h
    exact ⟨P.assigned, hP, P.atLayer, P.adjacent⟩
  refine exists_path_of_first_free_steps G T part last m root hroot
    (by rw [hrootBucket]; exact Nat.zero_le _) ?_
  intro k hk P hP
  let records : Finset (Fin (k + 1)) := Finset.univ
  let bucket (i : Fin (k + 1)) := part (P.assigned i)
  let pred (i : Fin (k + 1)) := P.assigned (previous i)
  let anchorAt (i : Fin (k + 1)) := anchor i.val
  let next := candidates G T part (k + 1) (P.assigned (Fin.last k))
  let eligible (i : Fin (k + 1)) := candidates G T part i.val (pred i)
  have hbucketZero : bucket 0 = 0 := by
    change part (P.assigned 0) = 0
    rw [hP, hrootBucket]
  have hnonzero (i : Fin (k + 1)) (hi : 0 < bucket i) : 0 < i.val := by
    by_contra! h
    have hz : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst i
    simp only [hbucketZero, lt_irrefl] at hi
  have hrow (t : Fin k) (j : ℕ) :
      eligible t.succ j = candidates G T part t.succ.val (P.assigned t.castSucc) j := by
    change candidates G T part t.succ.val (P.assigned (previous t.succ)) j = _
    rw [previous_succ]
  have hneq (i : Fin (k + 1)) (_ : i ∈ records) :
      0 < bucket i → pred i ≠ anchorAt i := by
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [hbucketZero]
    · intro _ h
      have h' : P.assigned t.castSucc = anchor (t.val + 1) := by
        simpa only [pred, anchorAt, previous_succ, Fin.val_succ] using h
      exact hexclude t.val (t.isLt.trans hk) (h' ▸ P.atLayer t.castSucc)
  have hpredMultiplicity (v : Fin N) :
      (records.filter fun i => 0 < bucket i ∧ pred i = v).card ≤ Δ := by
    refine (Finset.card_le_one.mpr ?_).trans hΔ
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hij : previous i = previous j := P.assigned.injective (hi'.2.trans hj'.2.symm)
    have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hij
    have hiPos := hnonzero i hi'.1
    have hjPos := hnonzero j hj'.1
    exact Fin.ext (by omega)
  have hanchorMultiplicity (v : Fin N) :
      (records.filter fun i => 0 < bucket i ∧ anchorAt i = v).card ≤ Δ := by
    let selected := records.filter fun i => 0 < bucket i ∧ anchorAt i = v
    let incl : Fin (k + 1) ↪ Fin (m + 1) := Fin.castLEEmb (by omega)
    have hsub : selected.map incl ⊆
        (Finset.univ : Finset (Fin (m + 1))).filter fun i => anchor i.val = v := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
    calc
      _ = (selected.map incl).card := (Finset.card_map incl).symm
      _ ≤ _ := (Finset.card_le_card hsub).trans (hAnchorMultiplicity v)
  have hsub (i : Fin (k + 1)) (_ : i ∈ records) (j : ℕ) (_ : j < bucket i) :
      eligible i j ⊆ commonList A {pred i, anchorAt i} := by
    intro v hv
    have hv' := (mem_candidates G T part i.val (pred i) j v).mp hv
    have hi : i.val ≤ m := (Nat.le_of_lt_succ i.isLt).trans hk.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ∀ u ∈ ({pred i, anchorAt i} : Finset (Fin N)), A.Adj u v
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hG hv'.2.1
    · exact (Finset.mem_singleton.mp hu).symm ▸ hG (hanchored i.val hi v hv'.1)
  have hblocked (i : Fin (k + 1)) (_ : i ∈ records) :
      ∀ j < bucket i, eligible i j ⊆ occupiedAt records P.assigned bucket j := by
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [hbucketZero]
    · intro j hj
      rw [hrow]
      exact P.skipped_in_current t hj
  have hRowDegree (i : Fin (k + 1)) (_ : i ∈ records) :
      ∀ j < bucket i, degree ≤ ((eligible i j).card : ℝ) := by
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [hbucketZero]
    · intro j hj
      rw [hrow]
      exact hdegree t.val (t.isLt.trans hk) (P.assigned t.castSucc)
        (P.atLayer t.castSucc) j (hj.le.trans (P.bucket_le t.succ))
  have hnextDegree : degree ≤ ((next last).card : ℝ) :=
    hdegree k hk (P.assigned (Fin.last k)) (P.atLayer (Fin.last k)) last le_rfl
  have hnextNonempty : (next last).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (hdegreePos.trans_le hnextDegree))
  have hrecords : (records.card : ℝ) ≤ c * (N : ℝ) := by
    have hc' : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk.le
    simpa only [records, Finset.card_univ, Fintype.card_fin] using hc'.trans hLength
  exact first_free_step_of_common_neighbor_bounds
    A records P.assigned bucket part next eligible pred anchorAt Δ last
    (N : ℝ) p c C δ degree hN hp hc hC hsmall hbudget hgain hscale
    (fun _ _ => rfl) (fun j v hv => (mem_candidates _ _ _ _ _ j v |>.mp hv).2.2)
    hrecords hterminal hnextNonempty hneq hpredMultiplicity hanchorMultiplicity hsub
    hblocked hRowDegree (fun i hi hpos => pair_upper hwindow (hneq i hi hpos))
    (fun J _ hquota hsize hdisj => (hwindow (k + 1) J
      (fun i => {pred i, anchorAt i}) hquota hsize hdisj).1)

#print axioms DisjointWindow.of_goodGraphs
#print axioms exists_rooted_middle_path

end Erdos559.CycleMiddlePath
