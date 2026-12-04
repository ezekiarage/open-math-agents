import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
The fixed-vertex-set distribution in the sketch of Lemma 3.7 of
Conlon–Nenadov–Trujić (arXiv:2110.01897v2), and the corresponding pullback
identity for failure probabilities.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace Erdos559.CycleInducedCountingLaw

private def graphOfBits (V : Type*) (bits : Sym2 V → Prop) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | bits e}

private theorem measurable_graphOfBits (V : Type*) : Measurable (graphOfBits V) :=
  SimpleGraph.measurable_fromEdgeSet.comp measurable_setOfPred

private theorem binomialRandom_eq_map_bits (V : Type*) [Countable V] (p : I) :
    SimpleGraph.binomialRandom V p =
      (Measure.infinitePi (fun e : Sym2 V => bernoulliMeasure (¬ e.IsDiag) False p)).map
        (graphOfBits V) := by
  rw [SimpleGraph.binomialRandom_eq_map, setBernoulli_eq_map,
    Measure.map_map SimpleGraph.measurable_fromEdgeSet measurable_setOfPred]
  rfl

/-- Restricting a binomial random graph to a fixed vertex set preserves its law
with the same parameter and the smaller vertex type. -/
theorem measurePreserving_induce {V : Type*} [Countable V] (p : I) (S : Set V) :
    MeasurePreserving (fun A : SimpleGraph V => A.induce S)
      (SimpleGraph.binomialRandom V p) (SimpleGraph.binomialRandom S p) := by
  have hmeas : Measurable (fun A : SimpleGraph V => A.induce S) := by
    rw [SimpleGraph.measurable_iff_adj]
    intro u v
    simpa only [SimpleGraph.induce_adj, id_eq] using
      (SimpleGraph.measurable_iff_adj.mp measurable_id (u : V) (v : V))
  let restrictBits : (Sym2 V → Prop) → (Sym2 S → Prop) :=
    fun bits e => bits (e.map Subtype.val)
  have hrestrict : Measurable restrictBits :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (e.map Subtype.val)
  have heq : (fun A : SimpleGraph V => A.induce S) ∘ graphOfBits V =
      graphOfBits S ∘ restrictBits := by
    funext bits
    ext u v
    simp [graphOfBits, restrictBits, SimpleGraph.fromEdgeSet_adj, Subtype.coe_inj]
  refine ⟨hmeas, ?_⟩
  rw [binomialRandom_eq_map_bits V p, binomialRandom_eq_map_bits S p,
    Measure.map_map hmeas (measurable_graphOfBits V), heq,
    ← Measure.map_map (measurable_graphOfBits S) hrestrict]
  change ((Measure.infinitePi
    (fun e : Sym2 V => bernoulliMeasure (¬ e.IsDiag) False p)).map
      (fun bits (e : Sym2 S) => bits (e.map Subtype.val))).map (graphOfBits S) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective Subtype.val_injective)]
  simp only [Sym2.isDiag_map Subtype.val_injective]

/-- The probability of a fixed-set failure event can be computed in the smaller
binomial random graph, including for all events on a finite vertex type. -/
theorem measureReal_induce_preimage {V : Type*} [Finite V] (p : I) (S : Set V)
    (bad : Set (SimpleGraph S)) :
    (SimpleGraph.binomialRandom V p).real ((fun A : SimpleGraph V => A.induce S) ⁻¹' bad) =
      (SimpleGraph.binomialRandom S p).real bad := by
  let _ : MeasurableSingletonClass (SimpleGraph S) := ⟨fun A => by
    have h : SimpleGraph.edgeSet ⁻¹' {A.edgeSet} = {A} := by
      ext G
      simp [SimpleGraph.edgeSet_injective.eq_iff]
    rw [← h]
    exact (measurableSet_singleton _).preimage SimpleGraph.measurable_edgeSet⟩
  rw [measureReal_def, measureReal_def,
    (measurePreserving_induce p S).measure_preimage (Set.toFinite bad).measurableSet.nullMeasurableSet]

#print axioms measurePreserving_induce
#print axioms measureReal_induce_preimage

end Erdos559.CycleInducedCountingLaw
