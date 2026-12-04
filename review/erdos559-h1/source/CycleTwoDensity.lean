import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The cycle is strictly 2-balanced. This computes the exponent used in
Conlon–Nenadov–Trujić, Lemma 3.7, and in the sparse counting theorem of
Conlon–Gowers–Samotij–Schacht, Theorem 1.6.
-/

open SimpleGraph
open scoped BigOperators Classical

namespace Erdos559.CycleTwoDensity

private theorem cycle_degree {L : ℕ} (hL : 3 ≤ L) (v : Fin L) :
    (cycleGraph L).degree v = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 3 := ⟨L - 3, by omega⟩
  exact cycleGraph_degree_three_le

private theorem degree_eq_with_instances {V : Type*} (G : SimpleGraph V) (v : V)
    (left right : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v left = @SimpleGraph.degree V G v right :=
  congrArg (fun inst => @SimpleGraph.degree V G v inst) (Subsingleton.elim _ _)

/-- A nonempty proper subgraph of a cycle has fewer edges than vertices. -/
theorem card_edges_lt_of_ne_top {L : ℕ} (hL : 3 ≤ L)
    (F : (cycleGraph L).Subgraph) (hV : 0 < Fintype.card F.verts) (hF : F ≠ ⊤) :
    F.coe.edgeFinset.card < Fintype.card F.verts := by
  by_contra! hcard
  have hdegree (v : F.verts) : F.coe.degree v ≤ 2 := by
    rw [F.coe_degree, ← cycle_degree hL v.val]
    exact F.degree_le v.val
  have hsumDegree : (∑ w, F.coe.degree w) = 2 * F.coe.edgeFinset.card := by
    refine Eq.trans (Finset.sum_congr rfl ?_) F.coe.sum_degrees_eq_twice_card_edges
    intro w _
    exact degree_eq_with_instances F.coe w _ _
  have hfull (v : F.verts) : F.coe.degree v = 2 := by
    by_contra hv
    have hsum : (∑ w, F.coe.degree w) < ∑ _w : F.verts, (2 : ℕ) :=
      Finset.sum_lt_sum (fun w _ => hdegree w)
        ⟨v, Finset.mem_univ _, lt_of_le_of_ne (hdegree v) hv⟩
    have hconst : (∑ _w : F.verts, (2 : ℕ)) = Fintype.card F.verts * 2 := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
    omega
  have hAdj {u v : Fin L} (hu : u ∈ F.verts) (h : (cycleGraph L).Adj u v) : F.Adj u v := by
    have hdeg : F.degree u = 2 := by
      calc
        F.degree u = F.coe.degree (⟨u, hu⟩ : F.verts) :=
          (@Subgraph.coe_degree _ _ F ⟨u, hu⟩ _ _).symm
        _ = 2 := (degree_eq_with_instances F.coe ⟨u, hu⟩ _ _).trans (hfull ⟨u, hu⟩)
    have hcard' : ((cycleGraph L).neighborSet u).toFinset.card ≤ (F.neighborSet u).toFinset.card := by
      rw [Set.toFinset_card, card_neighborSet_eq_degree, F.finset_card_neighborSet_eq_degree,
        hdeg, cycle_degree hL]
    have hset : F.neighborSet u = (cycleGraph L).neighborSet u :=
      Set.toFinset_inj.mp (Finset.eq_of_subset_of_card_le
        (Set.toFinset_subset_toFinset.mpr (F.neighborSet_subset u)) hcard')
    change v ∈ F.neighborSet u
    rwa [hset]
  have along {u v : Fin L} (walk : (cycleGraph L).Walk u v) :
      u ∈ F.verts → v ∈ F.verts := by
    induction walk with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hAdj hu h).snd_mem
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp hV
  have hall (v : Fin L) : v ∈ F.verts := by
    obtain ⟨walk⟩ := cycleGraph_preconnected root.val v
    exact along walk root.property
  apply hF
  apply le_antisymm le_top
  exact ⟨fun v _ => hall v, fun u _ h => hAdj (hall u) h⟩

/-- The 2-density ratio for a subgraph with at least three vertices. -/
noncomputable def subgraphRatio {V : Type*} [Fintype V] {G : SimpleGraph V} (F : G.Subgraph) : ℝ :=
  ((F.coe.edgeFinset.card : ℝ) - 1) / ((Fintype.card F.verts : ℝ) - 2)

/-- The maximum 2-density ratio over subgraphs with at least three vertices,
as used by the KŁR counting theorem. -/
noncomputable def twoDensity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {x : ℝ | ∃ F : G.Subgraph, 3 ≤ Fintype.card F.verts ∧ x = subgraphRatio F}

private theorem card_edges_cycle {L : ℕ} (hL : 3 ≤ L) : (cycleGraph L).edgeFinset.card = L := by
  have h : (∑ v : Fin L, (cycleGraph L).degree v) = 2 * (cycleGraph L).edgeFinset.card := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (cycleGraph L).sum_degrees_eq_twice_card_edges
    intro v _
    exact degree_eq_with_instances (cycleGraph L) v _ _
  have hsum : (∑ v : Fin L, (cycleGraph L).degree v) = L * 2 := by
    rw [Finset.sum_const_nat (fun v _ => cycle_degree hL v), Finset.card_univ, Fintype.card_fin]
  omega

private theorem cycle_top_card {L : ℕ} : Fintype.card (⊤ : (cycleGraph L).Subgraph).verts = L := by
  have h : (⊤ : (cycleGraph L).Subgraph).IsSpanning := fun v => Set.mem_univ v
  simpa only [Set.toFinset_card, Fintype.card_fin] using h.card_verts

private theorem cycle_top_ratio {L : ℕ} (hL : 3 ≤ L) :
    subgraphRatio (⊤ : (cycleGraph L).Subgraph) = ((L : ℝ) - 1) / ((L : ℝ) - 2) := by
  rw [subgraphRatio, Subgraph.topIso.card_edgeFinset_eq, card_edges_cycle hL, cycle_top_card]

/-- The full cycle uniquely maximizes the 2-density ratio. -/
theorem cycle_proper_subgraph_ratio_lt {L : ℕ} (hL : 3 ≤ L)
    (F : (cycleGraph L).Subgraph) (hV : 3 ≤ Fintype.card F.verts) (hF : F ≠ ⊤) :
    subgraphRatio F < ((L : ℝ) - 1) / ((L : ℝ) - 2) := by
  have hVR : (3 : ℝ) ≤ Fintype.card F.verts := by exact_mod_cast hV
  have hLR : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hcard := card_edges_lt_of_ne_top hL F (by omega) hF
  have hgap : (F.coe.edgeFinset.card : ℝ) + 1 ≤ Fintype.card F.verts := by
    exact_mod_cast (show F.coe.edgeFinset.card + 1 ≤ Fintype.card F.verts by omega)
  have hratio : subgraphRatio F ≤ 1 := by
    unfold subgraphRatio
    apply (div_le_iff₀ (by linarith : 0 < (Fintype.card F.verts : ℝ) - 2)).mpr
    linarith
  exact hratio.trans_lt ((lt_div_iff₀ (by linarith : 0 < (L : ℝ) - 2)).mpr (by linarith))

/-- For a cycle on `L ≥ 3` vertices, `m₂(C_L) = (L-1)/(L-2)`. -/
theorem cycle_two_density {L : ℕ} (hL : 3 ≤ L) :
    twoDensity (cycleGraph L) = ((L : ℝ) - 1) / ((L : ℝ) - 2) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨⊤, by rwa [cycle_top_card], (cycle_top_ratio hL).symm⟩, ?_⟩
  rintro x ⟨F, hV, rfl⟩
  by_cases hF : F = ⊤
  · rw [hF, cycle_top_ratio hL]
  · exact (cycle_proper_subgraph_ratio_lt hL F hV hF).le

/-- Reciprocal of the cycle 2-density, the exponent in the list-size threshold. -/
theorem inv_cycle_two_density {L : ℕ} (hL : 3 ≤ L) :
    (twoDensity (cycleGraph L))⁻¹ = ((L : ℝ) - 2) / ((L : ℝ) - 1) := by
  rw [cycle_two_density hL, inv_div]

#print axioms card_edges_lt_of_ne_top
#print axioms cycle_proper_subgraph_ratio_lt
#print axioms cycle_two_density
#print axioms inv_cycle_two_density

end Erdos559.CycleTwoDensity
