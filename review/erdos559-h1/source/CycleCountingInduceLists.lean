import CycleRegularSlicing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Transport sparse-regular cycle lists between a graph and the subgraph induced by their union. -/

open scoped Classical

namespace Erdos559.CycleCountingInduceLists

open CycleRegularSlicing

/-- The prescribed-cycle conclusion for equal-sized disjoint classes in one ambient graph. -/
def SpanningCycleCounting {V : Type*} (L m : ℕ) [NeZero L]
    (p ε γ : ℝ) (A : SimpleGraph V) : Prop :=
  ∀ G ≤ A, ∀ U : Fin L → Finset V,
    (∀ i, (U i).card = m) → Pairwise (fun i j => Disjoint (U i) (U j)) →
    (∀ i, γ * p ≤ (G.edgeDensity (U i) (U (i + 1)) : ℝ) ∧
      SparseRegular G ε p (U i) (U (i + 1))) →
    ∃ f : Fin L → V, (∀ i, f i ∈ U i) ∧ ∀ i, G.Adj (f i) (f (i + 1))

private theorem edgeDensity_comap {V W : Type*} (G : SimpleGraph V) (e : W ↪ V)
    [DecidableRel G.Adj] [DecidableRel (G.comap e).Adj]
    (X Y : Finset W) : (G.comap e).edgeDensity X Y = G.edgeDensity (X.map e) (Y.map e) := by
  have hedge : ((G.comap e).interedges X Y).map (e.prodMap e) =
      G.interedges (X.map e) (Y.map e) := by
    ext z
    simp only [Finset.mem_map, SimpleGraph.mem_interedges_iff]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hadj⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hadj⟩
    · rintro ⟨⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩, hadj⟩
      refine ⟨(x, y), ⟨hx, hy, ?_⟩, Prod.ext hzx hzy⟩
      change G.Adj (e x) (e y)
      rwa [hzx, hzy]
  have hc := congrArg Finset.card hedge
  rw [Finset.card_map] at hc
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, hc, Finset.card_map, Finset.card_map]

private theorem sparseRegular_comap {V W : Type*} (G : SimpleGraph V) (e : W ↪ V)
    {ε p : ℝ} {X Y : Finset W} (h : SparseRegular G ε p (X.map e) (Y.map e)) :
    SparseRegular (G.comap e) ε p X Y := by
  intro A hA B hB hAn hBn
  have density (A B : Finset W) := @edgeDensity_comap V W G e
    (fun x y => Classical.propDecidable (G.Adj x y))
    (fun x y => Classical.propDecidable ((G.comap e).Adj x y)) A B
  rw [density A B, density X Y]
  apply h _ (Finset.map_subset_map.mpr hA) _ (Finset.map_subset_map.mpr hB)
  · simpa only [Finset.card_map] using hAn
  · simpa only [Finset.card_map] using hBn

/-- The union of the disjoint equal-sized classes has exactly `L*m` vertices. -/
theorem card_union_cycle_lists {V : Type*} [DecidableEq V] {L m : ℕ} (U : Fin L → Finset V)
    (hsize : ∀ i, (U i).card = m) (hdis : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ((Finset.univ : Finset (Fin L)).biUnion U).card = L * m := by
  rw [Finset.card_biUnion (fun _ _ _ _ h => hdis h)]
  simp [hsize]

/-- A cycle guaranteed on the induced graph also solves the original list problem. -/
theorem embed_of_induced_counting {V : Type*} {L m : ℕ} [NeZero L] {p ε γ : ℝ}
    {A G : SimpleGraph V} (hGA : G ≤ A) (U : Fin L → Finset V) (S : Finset V)
    (hU : ∀ i, U i ⊆ S) (hsize : ∀ i, (U i).card = m)
    (hdis : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hregular : ∀ i, γ * p ≤ (G.edgeDensity (U i) (U (i + 1)) : ℝ) ∧
      SparseRegular G ε p (U i) (U (i + 1)))
    (hcount : SpanningCycleCounting L m p ε γ (A.induce (S : Set V))) :
    ∃ f : Fin L → V, (∀ i, f i ∈ U i) ∧ ∀ i, G.Adj (f i) (f (i + 1)) := by
  let e : (S : Set V) ↪ V := Function.Embedding.subtype (· ∈ (S : Set V))
  let Ui (i : Fin L) : Finset (S : Set V) := (U i).subtype (· ∈ (S : Set V))
  have hmap (i : Fin L) : (Ui i).map e = U i :=
    Finset.subtype_map_of_mem (fun _ hv => hU i hv)
  have hsize' (i : Fin L) : (Ui i).card = m := by
    rw [← Finset.card_map e, hmap, hsize]
  have hdis' : Pairwise (fun i j => Disjoint (Ui i) (Ui j)) := by
    intro i j hij
    have h : Disjoint (U i) (U j) := hdis hij
    rw [← hmap i, ← hmap j] at h
    exact Finset.disjoint_left.mpr fun x hxi hxj =>
      Finset.disjoint_left.mp h (Finset.mem_map.mpr ⟨x, hxi, rfl⟩)
        (Finset.mem_map.mpr ⟨x, hxj, rfl⟩)
  have hreg' (i : Fin L) :
      γ * p ≤ ((G.induce (S : Set V)).edgeDensity (Ui i) (Ui (i+1)) : ℝ) ∧
        SparseRegular (G.induce (S : Set V)) ε p (Ui i) (Ui (i+1)) := by
    have h := hregular i
    rw [← hmap i, ← hmap (i+1)] at h
    change γ * p ≤ ((G.comap e).edgeDensity (Ui i) (Ui (i+1)) : ℝ) ∧
      SparseRegular (G.comap e) ε p (Ui i) (Ui (i+1))
    refine ⟨?_, sparseRegular_comap G e h.2⟩
    rw [edgeDensity_comap]
    exact h.1
  obtain ⟨f, hf, he⟩ := hcount (G.induce (S : Set V)) (fun _ _ h => hGA h) Ui hsize' hdis' hreg'
  refine ⟨fun i => (f i).val, ?_, he⟩
  intro i
  exact Finset.mem_subtype.mp (hf i)

#print axioms card_union_cycle_lists
#print axioms embed_of_induced_counting

end Erdos559.CycleCountingInduceLists
