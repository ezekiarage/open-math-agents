import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.Independence.Basic

/-!
Fixed-family sampling facts for the common-neighborhood estimate in
Conlon–Nenadov–Trujić, arXiv:2110.01897v2, Lemma 3.1.
The measures use the binomial random graph from the nested cycle hypothesis.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical ENNReal

namespace Erdos559.CycleCommonNeighbors

variable {V : Type*}

def containsEdges (E : Finset (Sym2 V)) : Set (SimpleGraph V) :=
  {G | ∀ e ∈ E, e ∈ G.edgeSet}

theorem measurable_containsEdges (E : Finset (Sym2 V)) :
    MeasurableSet (containsEdges E) := by
  have he (e : Sym2 V) : MeasurableSet {G : SimpleGraph V | e ∈ G.edgeSet} :=
    measurableSet_setOfPred.mpr ((measurable_set_iff.mp SimpleGraph.measurable_edgeSet) e)
  simpa only [containsEdges, Set.ofPred_forall] using E.measurableSet_biInter (fun e _ => he e)

/-- An exact cylinder probability for a finite set of distinct edges. -/
theorem prob_containsEdges [Countable V] (p : I) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    SimpleGraph.binomialRandom V p (containsEdges E) =
      (toNNReal p : ℝ≥0∞) ^ E.card := by
  rw [SimpleGraph.binomialRandom_eq_map,
    Measure.map_apply SimpleGraph.measurable_fromEdgeSet (measurable_containsEdges E),
    setBernoulli_apply']
  have hpre :
      (fun f : Sym2 V → Prop => {e | f e}) ⁻¹'
        (SimpleGraph.fromEdgeSet ⁻¹' containsEdges E) =
      (↑E : Set (Sym2 V)).pi (fun _ => ({True} : Set Prop)) := by
    ext f
    simp only [Set.mem_preimage, containsEdges, Set.mem_ofPred_eq, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Sym2.mem_diagSet, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro h e he
      simp [(h e he).1]
    · intro h e he
      exact ⟨by simp [h e he], hE e he⟩
  rw [hpre, Measure.infinitePi_pi _ (s := E) (t := fun _ => ({True} : Set Prop))
    (fun _ _ => measurableSet_singleton True)]
  calc
    _ = ∏ e ∈ E, (toNNReal p : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro e he
      simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', hE e he]
    _ = _ := by simp

/-- Requiring all edges of each of a family of disjoint edge sets gives independent events. -/
theorem indep_containsEdges [Countable V] {ι : Type*} (p : I) (E : ι → Finset (Sym2 V))
    (hE : ∀ i e, e ∈ E i → ¬ e.IsDiag)
    (hdisj : Pairwise fun i j => Disjoint (E i) (E j)) :
    iIndepSet (fun i => containsEdges (E i)) (SimpleGraph.binomialRandom V p) := by
  apply (iIndepSet_iff_meas_biInter (fun i => measurable_containsEdges (E i))).2
  intro s
  have hinter : (⋂ i ∈ s, containsEdges (E i)) = containsEdges (s.biUnion E) := by
    ext G
    simp only [Set.mem_iInter, containsEdges, Set.mem_ofPred_eq]
    constructor
    · intro h e he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact h i hi e hei
    · intro h i hi e he
      exact h e (Finset.mem_biUnion.mpr ⟨i, hi, he⟩)
  have hnondiag : ∀ e ∈ s.biUnion E, ¬ e.IsDiag := by
    intro e he
    obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
    exact hE i e hei
  rw [hinter, prob_containsEdges p _ hnondiag]
  simp_rw [prob_containsEdges p _ (hE _)]
  rw [Finset.card_biUnion (fun _ _ _ _ hij => hdisj hij), Finset.prod_pow_eq_pow_sum]

/-- The event that a candidate vertex is adjacent to every anchor. -/
def commonNeighbor (anchors : Finset V) (w : V) : Set (SimpleGraph V) :=
  {G | ∀ a ∈ anchors, G.Adj a w}

private def edgesTo (anchors : Finset V) (w : V) : Finset (Sym2 V) :=
  anchors.map
    { toFun := fun a => s(a, w)
      inj' := by
        intro a b hab
        rcases (Sym2.mk_eq_mk_iff (p := (a, w)) (q := (b, w))).mp hab with h | h
        · exact congrArg Prod.fst h
        · exact (congrArg Prod.fst h).trans (congrArg Prod.snd h) }

private theorem commonNeighbor_eq (anchors : Finset V) (w : V) :
    commonNeighbor anchors w = containsEdges (edgesTo anchors w) := by
  ext G
  change (∀ a ∈ anchors, G.Adj a w) ↔ ∀ e ∈ edgesTo anchors w, e ∈ G.edgeSet
  constructor
  · intro h e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    exact (SimpleGraph.mem_edgeSet (G := G)).mpr (h a ha)
  · intro h a ha
    exact (SimpleGraph.mem_edgeSet (G := G)).mp (h _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩))

private theorem edgesTo_nondiag {anchors : Finset V} {w : V} (hw : w ∉ anchors) :
    ∀ e ∈ edgesTo anchors w, ¬ e.IsDiag := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  intro hdiag
  exact hw ((Sym2.mk_isDiag_iff.mp hdiag) ▸ ha)

private theorem edgesTo_disjoint {anchors : Finset V} {v w : V}
    (hv : v ∉ anchors) (hvw : v ≠ w) :
    Disjoint (edgesTo anchors v) (edgesTo anchors w) := by
  refine Finset.disjoint_left.mpr ?_
  intro e hev hew
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hev
  obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hew
  rcases (Sym2.mk_eq_mk_iff (p := (b, w)) (q := (a, v))).mp hab with h | h
  · exact hvw (congrArg Prod.snd h).symm
  · have hbv : b = v := congrArg Prod.fst h
    exact hv (hbv ▸ hb)

theorem measurable_commonNeighbor (anchors : Finset V) (w : V) :
    MeasurableSet (commonNeighbor anchors w) := by
  rw [commonNeighbor_eq]
  exact measurable_containsEdges _

/-- A common-neighbor event has probability `p` to the number of fixed anchors. -/
theorem prob_commonNeighbor [Countable V] (p : I) (anchors : Finset V) {w : V} (hw : w ∉ anchors) :
    SimpleGraph.binomialRandom V p (commonNeighbor anchors w) =
      (toNNReal p : ℝ≥0∞) ^ anchors.card := by
  rw [commonNeighbor_eq, prob_containsEdges p _ (edgesTo_nondiag hw), edgesTo, Finset.card_map]

theorem prob_commonNeighbor_real [Countable V] (p : I) (anchors : Finset V) {w : V} (hw : w ∉ anchors) :
    (SimpleGraph.binomialRandom V p).real (commonNeighbor anchors w) =
      (p : ℝ) ^ anchors.card := by
  simp [Measure.real, prob_commonNeighbor p anchors hw]

/-- Distinct candidates outside the fixed anchor set have independent common-neighbor events. -/
theorem indep_commonNeighbor [Countable V] (p : I) (anchors : Finset V) :
    iIndepSet (fun w : {v : V // v ∉ anchors} => commonNeighbor anchors w)
      (SimpleGraph.binomialRandom V p) := by
  simp_rw [commonNeighbor_eq]
  refine indep_containsEdges p _ (fun w => edgesTo_nondiag w.property) ?_
  intro v w hvw
  exact edgesTo_disjoint v.property (fun h => hvw (Subtype.ext h))

theorem prob_commonNeighbor_two_real [Countable V] (p : I) {a b w : V}
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    (SimpleGraph.binomialRandom V p).real {G | G.Adj a w ∧ G.Adj b w} = (p : ℝ) ^ 2 := by
  simpa [commonNeighbor, hab, hwa, hwb] using
    (prob_commonNeighbor_real p ({a, b} : Finset V) (w := w) (by simp [hwa, hwb]))

/-- At one candidate outside the anchor sets, membership in their union of common
neighborhoods has the exact independent-trials probability. -/
theorem prob_commonNeighbor_union_real [Countable V] {ι : Type*} (p : I) (s : Finset ι)
    (anchors : ι → Finset V) {w : V} (hw : ∀ i, w ∉ anchors i)
    (hdisj : Pairwise fun i j => Disjoint (anchors i) (anchors j)) :
    (SimpleGraph.binomialRandom V p).real (⋃ i ∈ s, commonNeighbor (anchors i) w) =
      1 - ∏ i ∈ s, (1 - (p : ℝ) ^ (anchors i).card) := by
  let μ := SimpleGraph.binomialRandom V p
  let A (i : ι) := commonNeighbor (anchors i) w
  have hmeas (i : ι) : MeasurableSet (A i) := measurable_commonNeighbor (anchors i) w
  have hindep : iIndepSet A μ := by
    change iIndepSet (fun i => commonNeighbor (anchors i) w) μ
    simp_rw [commonNeighbor_eq]
    refine indep_containsEdges p _ (fun i => edgesTo_nondiag (hw i)) ?_
    intro i j hij
    exact (Finset.disjoint_map _).mpr (hdisj hij)
  have hpre (i : ι) :
      (A i).indicator (fun _ => (1 : ℝ)) ⁻¹' ({0} : Set ℝ) = (A i)ᶜ := by
    ext G
    by_cases h : G ∈ A i <;> simp [h]
  have hinter := hindep.iIndepFun_indicator (β := ℝ) |>.measure_inter_preimage_eq_mul
    s (sets := fun _ => {0}) (fun _ _ => measurableSet_singleton (0 : ℝ))
  simp_rw [hpre] at hinter
  have hinterReal : μ.real (⋂ i ∈ s, (A i)ᶜ) = ∏ i ∈ s, μ.real (A i)ᶜ := by
    simpa only [Measure.real, ENNReal.toReal_prod] using congrArg ENNReal.toReal hinter
  have hcompl : (⋂ i ∈ s, (A i)ᶜ)ᶜ = ⋃ i ∈ s, A i := by
    ext G
    simp
  change μ.real (⋃ i ∈ s, A i) = _
  rw [← hcompl, measureReal_compl (s.measurableSet_biInter (fun i _ => (hmeas i).compl)),
    probReal_univ, hinterReal]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [measureReal_compl (hmeas i), probReal_univ]
  exact congrArg (1 - ·) (prob_commonNeighbor_real p _ (hw i))

private def edgeBlockEvents (B : Finset (Sym2 V)) : Set (Set (SimpleGraph V)) :=
  {A | ∃ E : Finset (Sym2 V), E ⊆ B ∧ A = containsEdges E}

set_option maxHeartbeats 600000 in
/-- Events measurable using disjoint blocks of edges are independent. -/
private theorem indep_of_disjoint_edge_blocks [Countable V] {ι : Type*}
    (p : I) (B : ι → Finset (Sym2 V)) (hB : ∀ i e, e ∈ B i → ¬e.IsDiag)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (A : ι → Set (SimpleGraph V))
    (hA : ∀ i, MeasurableSet[MeasurableSpace.generateFrom (edgeBlockEvents (B i))] (A i)) :
    iIndepSet A (SimpleGraph.binomialRandom V p) := by
  let μ := SimpleGraph.binomialRandom V p
  let blocks (i : ι) := edgeBlockEvents (B i)
  have hg (i : ι) :
      MeasurableSpace.generateFrom (blocks i) ≤ (inferInstance : MeasurableSpace (SimpleGraph V)) := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨E, _, rfl⟩
    exact measurable_containsEdges E
  have hpi (i : ι) : IsPiSystem (blocks i) := by
    rintro _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩ _
    refine ⟨E ∪ F, Finset.union_subset hE hF, ?_⟩
    ext G
    simp [containsEdges, Finset.mem_union, or_imp, forall_and]
  have hgen : iIndepSets blocks μ := by
    apply (iIndepSets_iff _ _).mpr
    intro s f hf
    have hex (i : s) : ∃ E : Finset (Sym2 V), E ⊆ B i ∧ f i = containsEdges E := hf i i.2
    choose E hsub heq using hex
    let choice (i : ι) := if hi : i ∈ s then E ⟨i, hi⟩ else ∅
    have hc (i : ι) : choice i ⊆ B i := by
      by_cases hi : i ∈ s
      · simpa [choice, hi] using hsub ⟨i, hi⟩
      · simp [choice, hi]
    have hagree (i : ι) (hi : i ∈ s) : f i = containsEdges (choice i) := by
      simpa [choice, hi] using heq ⟨i, hi⟩
    have hchoice : iIndepSet (fun i => containsEdges (choice i)) μ :=
      indep_containsEdges p _ (fun i e he => hB i e (hc _ he))
        (fun i j hij => (hdisj hij).mono (hc i) (hc j))
    have hInter : (⋂ i ∈ s, f i) = ⋂ i ∈ s, containsEdges (choice i) := by
      ext G
      simp only [Set.mem_iInter]
      constructor <;> intro hh i hi
      · rw [← hagree i hi]
        exact hh i hi
      · rw [hagree i hi]
        exact hh i hi
    rw [hInter, hchoice.meas_biInter s]
    exact Finset.prod_congr rfl (fun i hi => congrArg (fun S => μ S) (hagree i hi).symm)
  exact (hgen.iIndep hg _ hpi (fun _ => rfl)).iIndepSets'.iIndepSet_of_mem
    hA (fun i => hg i _ (hA i))

/-- The union-of-common-neighborhoods indicators are independent at distinct
candidate vertices outside the union of the fixed anchor sets. -/
theorem indep_commonNeighbor_union [Countable V] {ι : Type*}
    (p : I) (s : Finset ι) (anchors : ι → Finset V) :
    iIndepSet
      (fun w : {v : V // v ∉ s.biUnion anchors} => ⋃ i ∈ s, commonNeighbor (anchors i) w.val)
      (SimpleGraph.binomialRandom V p) := by
  let B (w : {v : V // v ∉ s.biUnion anchors}) := edgesTo (s.biUnion anchors) w.val
  refine indep_of_disjoint_edge_blocks p B (fun w => edgesTo_nondiag w.2)
    (fun v w hvw => edgesTo_disjoint v.2 (fun h => hvw (Subtype.ext h))) _ ?_
  intro w
  apply s.measurableSet_biUnion
  intro i hi
  rw [commonNeighbor_eq]
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨_, Finset.map_subset_map.mpr ?_, rfl⟩
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩

#print axioms prob_containsEdges
#print axioms indep_containsEdges
#print axioms indep_commonNeighbor
#print axioms prob_commonNeighbor_two_real
#print axioms prob_commonNeighbor_union_real
#print axioms indep_commonNeighbor_union

end Erdos559.CycleCommonNeighbors
