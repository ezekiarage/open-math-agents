import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure

/-!
The independent multiple-exposure union in Conlon–Gowers–Samotij–Schacht,
*On the KŁR conjecture in random graphs*, Theorem 2.1. The exposures may
have different parameters. The independent edge coordinates remain
independent after taking the union.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal

namespace Erdos559.CycleCounting

/-- An edge is absent from the union precisely when it is absent in all rounds. -/
noncomputable def unionProbability {R : Type*} [Fintype R] (p : R → I) : I :=
  ⟨1 - ∏ i : R, (1 - (p i : ℝ)),
    sub_nonneg.mpr (Finset.prod_le_one (fun i _ => sub_nonneg.mpr (p i).2.2)
      (fun i _ => sub_le_self _ (p i).2.1)),
    sub_le_self _ (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (p i).2.2)⟩

private def hasExposure {R : Type*} (bits : R → Prop) : Prop := ∃ i, bits i

private theorem measurable_hasExposure {R : Type*} [Countable R] :
    Measurable (@hasExposure R) :=
  Measurable.exists (fun i => measurable_pi_apply i)

/-- Taking the Boolean union of finitely many independent Bernoulli variables
gives Bernoulli probability `1 - ∏ i, (1 - p i)`. Ineligible coordinates remain
deterministically false. -/
theorem bernoulli_exposure_union_law {R : Type*} [Fintype R] (p : R → I) (eligible : Prop) :
    (Measure.infinitePi (fun i => bernoulliMeasure eligible False (p i))).map hasExposure =
      bernoulliMeasure eligible False (unionProbability p) := by
  classical
  let μ := Measure.infinitePi (fun i => bernoulliMeasure eligible False (p i))
  let ν := bernoulliMeasure eligible False (unionProbability p)
  have hμ : IsProbabilityMeasure (μ.map hasExposure) :=
    Measure.isProbabilityMeasure_map measurable_hasExposure.aemeasurable
  have hFalse : (μ.map hasExposure) {False} = ν {False} := by
    have hpre : hasExposure ⁻¹' ({False} : Set Prop) =
        (↑(Finset.univ : Finset R) : Set R).pi (fun _ => ({False} : Set Prop)) := by
      ext bits
      simp [hasExposure]
    rw [Measure.map_apply measurable_hasExposure (measurableSet_singleton _), hpre]
    change (Measure.infinitePi _)
      ((↑(Finset.univ : Finset R) : Set R).pi (fun _ => ({False} : Set Prop))) = ν {False}
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    by_cases h : eligible
    · have hnot : eligible ∉ ({False} : Set Prop) := by simpa using h
      simp only [ν, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) hnot
        (Set.mem_singleton False), ← ENNReal.ofNNReal_finsetProd, ENNReal.coe_inj]
      apply NNReal.coe_injective
      simp [unitInterval.coe_symm_eq, unionProbability]
    · have heligible : eligible ∈ ({False} : Set Prop) := by simpa using h
      simp only [ν, bernoulliMeasure_apply_of_mem_of_mem _ (measurableSet_singleton _) heligible
        (Set.mem_singleton False), Finset.prod_const_one]
  apply Measure.ext_of_singleton
  intro b
  by_cases hb : b
  · have hb' : b = True := by simp [hb]
    have hcomplement : ({True} : Set Prop) = ({False} : Set Prop)ᶜ := by ext a; simp
    change (μ.map hasExposure) {b} = ν {b}
    rw [hb', hcomplement, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), hFalse]
  · have hb' : b = False := by simp [hb]
    simpa only [hb'] using hFalse

private theorem map_transpose_product {R E X : Type*} [MeasurableSpace X]
    (μ : R → E → Measure X) [∀ i e, IsProbabilityMeasure (μ i e)] :
    (Measure.infinitePi (fun i => Measure.infinitePi (μ i))).map
      (fun (rows : R → E → X) e i => rows i e) =
      Measure.infinitePi (fun e => Measure.infinitePi (fun i => μ i e)) := by
  let flatten := (MeasurableEquiv.curry R E X).symm
  let swap := MeasurableEquiv.piCongrLeft (fun _ : E × R => X) (Equiv.prodComm R E)
  let regroup := MeasurableEquiv.curry E R X
  have htranspose : (fun (rows : R → E → X) e i => rows i e) = regroup ∘ swap ∘ flatten := rfl
  rw [htranspose, ← Measure.map_map regroup.measurable (swap.measurable.comp flatten.measurable),
    ← Measure.map_map swap.measurable flatten.measurable]
  change (((Measure.infinitePi fun i => Measure.infinitePi (μ i)).map
    (MeasurableEquiv.curry R E X).symm).map swap).map (MeasurableEquiv.curry E R X) = _
  rw [Measure.infinitePi_map_curry_symm μ]
  have hswap := Measure.infinitePi_map_piCongrLeft
    (fun ei : E × R => μ ei.2 ei.1) (Equiv.prodComm R E)
  change (Measure.infinitePi (fun ei : R × E => μ ei.1 ei.2)).map swap = _ at hswap
  rw [hswap]
  exact Measure.infinitePi_map_curry (fun e i => μ i e)

private def graphOfBits (V : Type*) (bits : Sym2 V → Prop) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | bits e}

private theorem measurable_graphOfBits (V : Type*) : Measurable (graphOfBits V) :=
  SimpleGraph.measurable_fromEdgeSet.comp measurable_setOfPred

private theorem binomialRandom_eq_map_exposure_bits (V : Type*) [Countable V] (p : I) :
    SimpleGraph.binomialRandom V p =
      (Measure.infinitePi (fun e : Sym2 V => bernoulliMeasure (¬ e.IsDiag) False p)).map
        (graphOfBits V) := by
  rw [SimpleGraph.binomialRandom_eq_map, setBernoulli_eq_map,
    Measure.map_map SimpleGraph.measurable_fromEdgeSet measurable_setOfPred]
  rfl

/-- The union of independent binomial random graph rounds is binomial with
parameter `1 - ∏ i, (1 - p i)`. -/
theorem measurePreserving_graph_exposure_union {R V : Type*} [Fintype R] [Countable V]
    (p : R → I) :
    MeasurePreserving (fun A : R → SimpleGraph V => ⨆ i, A i)
      (Measure.pi (fun i => SimpleGraph.binomialRandom V (p i)))
      (SimpleGraph.binomialRandom V (unionProbability p)) := by
  let union := fun A : R → SimpleGraph V => ⨆ i, A i
  have hUnion : Measurable union := by
    rw [SimpleGraph.measurable_iff_adj]
    intro u v
    simp only [union, SimpleGraph.iSup_adj]
    exact Measurable.exists fun i =>
      (SimpleGraph.measurable_iff_adj.mp (measurable_pi_apply i) u v)
  refine ⟨hUnion, ?_⟩
  let μ (i : R) (e : Sym2 V) := bernoulliMeasure (¬ e.IsDiag) False (p i)
  let rowGraphs (rows : R → Sym2 V → Prop) (i : R) := graphOfBits V (rows i)
  let transpose (rows : R → Sym2 V → Prop) (e : Sym2 V) (i : R) := rows i e
  let collapse (rows : Sym2 V → R → Prop) (e : Sym2 V) := hasExposure (rows e)
  have hRowGraphs : Measurable rowGraphs :=
    measurable_pi_iff.mpr fun i => (measurable_graphOfBits V).comp (measurable_pi_apply i)
  have hTranspose : Measurable transpose :=
    measurable_pi_iff.mpr fun e => measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply e).comp (measurable_pi_apply i)
  have hCollapse : Measurable collapse :=
    measurable_pi_iff.mpr fun e => measurable_hasExposure.comp (measurable_pi_apply e)
  have hRows : (Measure.infinitePi (fun i => Measure.infinitePi (μ i))).map rowGraphs =
      Measure.infinitePi (fun i => SimpleGraph.binomialRandom V (p i)) := by
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_graphOfBits V)]
    simp_rw [binomialRandom_eq_map_exposure_bits, μ]
  have hComposed : union ∘ rowGraphs = graphOfBits V ∘ (collapse ∘ transpose) := by
    funext rows
    ext u v
    simp only [Function.comp_apply, union, SimpleGraph.iSup_adj, rowGraphs, graphOfBits,
      SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, collapse, transpose, hasExposure]
    exact exists_and_right
  change (Measure.pi (fun i => SimpleGraph.binomialRandom V (p i))).map union = _
  rw [← Measure.infinitePi_eq_pi, ← hRows, Measure.map_map hUnion hRowGraphs, hComposed,
    ← Measure.map_map (measurable_graphOfBits V) (hCollapse.comp hTranspose),
    ← Measure.map_map hCollapse hTranspose, map_transpose_product μ]
  change ((Measure.infinitePi fun e => Measure.infinitePi fun i => μ i e).map
    (fun rows e => hasExposure (rows e))).map (graphOfBits V) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_hasExposure)]
  simp_rw [μ, bernoulli_exposure_union_law, binomialRandom_eq_map_exposure_bits]

/-- Restriction to a fixed host commutes with the exposure union. Thus the
same law holds for independent random subgraphs of an arbitrary host. -/
theorem measurePreserving_subgraph_exposure_union {R V : Type*} [Fintype R] [Countable V]
    (host : SimpleGraph V) (p : R → I) :
    MeasurePreserving (fun A : R → SimpleGraph V => ⨆ i, A i)
      (Measure.pi (fun i => (SimpleGraph.binomialRandom V (p i)).map (host ⊓ ·)))
      ((SimpleGraph.binomialRandom V (unionProbability p)).map (host ⊓ ·)) := by
  let union := fun A : R → SimpleGraph V => ⨆ i, A i
  let mask := fun A : SimpleGraph V => host ⊓ A
  let maskRounds := fun A : R → SimpleGraph V => fun i => mask (A i)
  let μ (i : R) := SimpleGraph.binomialRandom V (p i)
  have hUnion := measurePreserving_graph_exposure_union (V := V) p
  have hMask : Measurable mask := by
    rw [SimpleGraph.measurable_iff_adj]
    intro u v
    change Measurable (fun A : SimpleGraph V => host.Adj u v ∧ A.Adj u v)
    exact measurable_const.and (SimpleGraph.measurable_iff_adj.mp measurable_id u v)
  have hMaskRounds : Measurable maskRounds :=
    measurable_pi_iff.mpr fun i => hMask.comp (measurable_pi_apply i)
  have hMaskedProb (i : R) : IsProbabilityMeasure ((μ i).map mask) :=
    Measure.isProbabilityMeasure_map hMask.aemeasurable
  have hMaskLaw : (Measure.pi μ).map maskRounds = Measure.pi (fun i => (μ i).map mask) := by
    simp only [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_pi μ (fun _ => hMask)
  have hComposed : union ∘ maskRounds = mask ∘ union := by
    funext A
    ext u v
    simp only [Function.comp_apply, union, SimpleGraph.iSup_adj, maskRounds, mask,
      SimpleGraph.inf_adj]
    exact exists_and_left
  refine ⟨hUnion.measurable, ?_⟩
  change (Measure.pi (fun i => (μ i).map mask)).map union = _
  rw [← hMaskLaw, Measure.map_map hUnion.measurable hMaskRounds, hComposed,
    ← Measure.map_map hMask hUnion.measurable, hUnion.map_eq]

#print axioms bernoulli_exposure_union_law
#print axioms measurePreserving_graph_exposure_union
#print axioms measurePreserving_subgraph_exposure_union

end Erdos559.CycleCounting
