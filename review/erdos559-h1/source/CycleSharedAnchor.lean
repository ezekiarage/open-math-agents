import CycleCommonNeighborTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Shared-anchor neighbor events for the long arms of the cycle-embedding
argument in Conlon–Nenadov–Trujić, Lemma 4.2
(https://arxiv.org/html/2110.01897v2#S4).
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped Classical

namespace Erdos559.CycleSharedAnchor

open CycleCommonNeighbors

variable {V : Type*}

/-- The candidate has an edge to the fixed anchor and to some source vertex. -/
def sharedAnchor (a : V) (S : Finset V) (w : V) : Set (SimpleGraph V) :=
  {G | G.Adj a w ∧ ∃ x ∈ S, G.Adj x w}

private def adjacentTo (x w : V) : Set (SimpleGraph V) :=
  {G | G.Adj x w}

private def adjacentToAny (F : Finset V) (w : V) : Set (SimpleGraph V) :=
  {G | ∃ x ∈ F, G.Adj x w}

private theorem adjacentTo_eq (x w : V) :
    adjacentTo x w = commonNeighbor ({x} : Finset V) w := by
  ext G
  simp [adjacentTo, commonNeighbor]

private theorem prob_adjacentToAny [Countable V] (p : I) (F : Finset V) {w : V} (hw : w ∉ F) :
    (SimpleGraph.binomialRandom V p).real (adjacentToAny F w) =
      1 - (1 - (p : ℝ)) ^ F.card := by
  have heq : adjacentToAny F w =
      ⋃ i ∈ F.attach, commonNeighbor ({i.val} : Finset V) w := by
    ext G
    simp [adjacentToAny, commonNeighbor]
  rw [heq]
  have hsingle (i : F) : w ∉ ({i.val} : Finset V) := by
    intro h
    exact hw ((Finset.mem_singleton.mp h).symm ▸ i.property)
  have hpair : Pairwise fun i j : F => Disjoint ({i.val} : Finset V) {j.val} := by
    intro i j hij
    exact Finset.disjoint_singleton.mpr (fun h => hij (Subtype.ext h))
  simpa using
    prob_commonNeighbor_union_real p F.attach (fun i => ({i.val} : Finset V)) hsingle hpair

/-- Different source edges are independent of one another and of the
fixed-anchor edge at one candidate. -/
theorem prob_sharedAnchor_real [Countable V] (p : I) (a : V) (S : Finset V)
    {w : V} (ha : a ∉ S) (hwa : w ≠ a) (hwS : w ∉ S) :
    (SimpleGraph.binomialRandom V p).real (sharedAnchor a S w) =
      (p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card) := by
  let μ := SimpleGraph.binomialRandom V p
  have hmeas : MeasurableSet (adjacentTo a w) := by
    rw [adjacentTo_eq]
    exact measurable_commonNeighbor _ _
  have hA : μ.real (adjacentTo a w) = (p : ℝ) := by
    rw [adjacentTo_eq]
    simpa using prob_commonNeighbor_real p ({a} : Finset V) (w := w) (by simp [hwa])
  have hU : adjacentTo a w ∪ adjacentToAny S w = adjacentToAny (insert a S) w := by
    ext G
    simp only [Set.mem_union, adjacentTo, adjacentToAny, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨x, hx, hxy⟩)
      · exact ⟨a, Finset.mem_insert_self _ _, h⟩
      · exact ⟨x, Finset.mem_insert_of_mem hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inl hxy
      · exact Or.inr ⟨x, hx, hxy⟩
  have counts := measureReal_union_add_inter' (μ := μ) (t := adjacentToAny S w) hmeas
  rw [hU, prob_adjacentToAny p _ (by simp [hwa, hwS]), hA,
    prob_adjacentToAny p _ hwS, Finset.card_insert_of_notMem ha, pow_succ] at counts
  change μ.real (adjacentTo a w ∩ adjacentToAny S w) = _
  calc
    _ = (p : ℝ) + (1 - (1 - (p : ℝ)) ^ S.card) -
        (1 - (1 - (p : ℝ)) ^ S.card * (1 - (p : ℝ))) := by linarith
    _ = _ := by ring

private theorem sharedAnchor_eq_union (a : V) (S : Finset V) (w : V) :
    sharedAnchor a S w = ⋃ i ∈ S, commonNeighbor ({a, i} : Finset V) w := by
  ext G
  simp only [sharedAnchor, Set.mem_ofPred_eq, Set.mem_iUnion, commonNeighbor]
  constructor
  · rintro ⟨ha, i, hi, hiy⟩
    refine ⟨i, hi, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    · exact (Finset.mem_singleton.mp hb).symm ▸ hiy
  · rintro ⟨i, hi, h⟩
    exact ⟨h a (Finset.mem_insert_self _ _),
      i, hi, h i (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem measurable_sharedAnchor (a : V) (S : Finset V) (w : V) :
    MeasurableSet (sharedAnchor a S w) := by
  rw [sharedAnchor_eq_union]
  exact S.measurableSet_biUnion fun _ _ => measurable_commonNeighbor _ _

/-- Shared-anchor trials at different candidates outside the sources and
anchor use disjoint edge blocks. -/
theorem indep_sharedAnchor [Countable V] (p : I) (a : V) (S : Finset V) :
    iIndepSet (fun w : {v : V // v ∉ insert a S} => sharedAnchor a S w.val)
      (SimpleGraph.binomialRandom V p) := by
  let anchors (i : V) : Finset V := {a, i}
  let toCandidate (w : {v : V // v ∉ insert a S}) :
      {v : V // v ∉ S.biUnion anchors} := ⟨w.val, by
    intro hw
    obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hw
    apply w.property
    rcases Finset.mem_insert.mp hwi with h | h
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr ((Finset.mem_singleton.mp h).symm ▸ hi))⟩
  have hinj : Function.Injective toCandidate := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : {v : V // v ∉ S.biUnion anchors} => z.val) h)
  have hindep := (indep_commonNeighbor_union p S anchors).precomp hinj
  simp_rw [sharedAnchor_eq_union]
  exact hindep

/-- The shared-anchor count among any fixed set of eligible candidates has
two-sided tails at its exact mean. -/
theorem sharedAnchor_tails [Countable V] (p : I) (a : V) (S : Finset V) (ha : a ∉ S)
    (W : Finset {v : V // v ∉ insert a S}) (γ : ℝ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let μ := SimpleGraph.binomialRandom V p
    let m := (p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card) * (W.card : ℝ)
    let X := fun G : SimpleGraph V =>
      ((W.filter fun w => G ∈ sharedAnchor a S w.val).card : ℝ)
    μ.real {G | X G ≤ (1 - γ) * m} ≤ Real.exp (-(γ^2 / 4) * m) ∧
      μ.real {G | (1 + γ) * m ≤ X G} ≤ Real.exp (-(γ^2 / 4) * m) := by
  let A (w : {v : V // v ∉ insert a S}) := sharedAnchor a S w.val
  let q := (p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card)
  have hq : 0 ≤ q := mul_nonneg p.property.1
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.property.2) (sub_le_self _ p.property.1)))
  have hprob (w : {v : V // v ∉ insert a S}) :
      (SimpleGraph.binomialRandom V p).real (A w) = q :=
    prob_sharedAnchor_real p a S ha (fun h => w.property (Finset.mem_insert.mpr (.inl h)))
      (fun h => w.property (Finset.mem_insert_of_mem h))
  exact CycleCommonNeighborTail.indicator_count_tails W A
    (fun w => measurable_sharedAnchor a S w.val) (indep_sharedAnchor p a S) q γ hq hγ hγ₁
    (fun w _ => hprob w)

#print axioms prob_sharedAnchor_real
#print axioms indep_sharedAnchor
#print axioms sharedAnchor_tails

end Erdos559.CycleSharedAnchor
