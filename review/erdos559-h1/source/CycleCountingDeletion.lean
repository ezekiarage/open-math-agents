import CycleCommonNeighbors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
The disjoint-witness argument for the deletion upper tail in Schacht,
*Extremal results for random discrete structures*, Proposition 3.6.
Witness labels may repeat the same support, as happens for two extensions
of a graph edge. Only the supports selected for one sequence are disjoint.
-/

open MeasureTheory unitInterval
open scoped Classical BigOperators

namespace Erdos559.CycleCountingDeletion

variable {Ω E J : Type*} [Fintype J]

private def Fits (support : J → Finset E) (sample : Finset E) {t : ℕ}
    (f : Fin t → J) : Prop :=
  (∀ i, support (f i) ⊆ sample) ∧ Pairwise (fun i j => Disjoint (support (f i)) (support (f j)))

/-- If every small deletion leaves at least `B` witnesses, then there are
at least `B^t` ordered sequences of `t` witnesses with disjoint supports. -/
theorem count_disjoint_of_no_deletion [DecidableEq E] (support : J → Finset E) (sample : Finset E)
    (r D B t : ℕ) (hcard : ∀ i, (support i).card ≤ r) (ht : t * r ≤ D)
    (hremain : ∀ X ⊆ sample, X.card ≤ D →
      B ≤ Fintype.card {i : J // support i ⊆ sample \ X}) :
    B ^ t ≤ Fintype.card { f : Fin t → J // Fits support sample f } := by
  classical
  induction t with
  | zero =>
    rw [pow_zero]
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨Fin.elim0, ?_⟩⟩
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    let Valid (k : ℕ) := {f : Fin k → J // Fits support sample f}
    have hprefix : B ^ t ≤ Fintype.card (Valid t) := ih ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans ht)
    let used (f : Valid t) := (Finset.univ : Finset (Fin t)).biUnion fun i => support (f.val i)
    have hused (f : Valid t) : used f ⊆ sample := by
      intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact f.property.1 i hi
    have hbudget (f : Valid t) : (used f).card ≤ D := by
      have hu := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin t))
        (fun i => support (f.val i)) r (fun i _ => hcard (f.val i))
      have hs : (used f).card ≤ t * r := by simpa only [Finset.card_univ, Fintype.card_fin] using hu
      exact hs.trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans ht)
    let next (f : Valid t) : Fin B ↪ {j : J // support j ⊆ sample \ used f} :=
      (Function.Embedding.nonempty_of_card_le (by
        simpa only [Fintype.card_fin] using hremain (used f) (hused f) (hbudget f))).some
    let extend (a : Valid t × Fin B) : Valid (t + 1) := by
      let f := a.1
      let j := next f a.2
      refine ⟨Fin.cons j.val f.val, ?_⟩
      constructor
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa only [Fin.cons_zero] using j.property.trans Finset.sdiff_subset
        · simpa only [Fin.cons_succ] using f.property.1 k
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i <;> intro k <;>
          refine Fin.cases ?_ (fun k' => ?_) k <;> intro hik
        · exact (hik rfl).elim
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_left.mpr fun x hxj hxk =>
            (Finset.mem_sdiff.mp (j.property hxj)).2 (Finset.mem_biUnion.mpr ⟨k', Finset.mem_univ _, hxk⟩)
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_left.mpr fun x hxi hxj =>
            (Finset.mem_sdiff.mp (j.property hxj)).2 (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hxi⟩)
        · simp only [Fin.cons_succ]
          exact f.property.2 fun he => hik (congrArg Fin.succ he)
    have hextend : Function.Injective extend := by
      rintro ⟨f, i⟩ ⟨g, j⟩ he
      have hval := congrArg Subtype.val he
      have hfg : f = g := by
        apply Subtype.ext
        funext k
        simpa only [extend, Fin.cons_succ] using congrFun hval k.succ
      subst g
      have hij : i = j := (next f).injective (Subtype.ext (by
        simpa only [extend, Fin.cons_zero] using congrFun hval 0))
      exact congrArg (Prod.mk f) hij
    have hl := Fintype.card_le_of_injective extend hextend
    rw [Fintype.card_prod, Fintype.card_fin] at hl
    rw [pow_succ]
    exact (Nat.mul_le_mul_right B hprefix).trans hl

/-- A binomial sample in which every deletion of at most `D` elements leaves
at least `B` witnesses has the stated exponential upper tail. -/
theorem measure_no_deletion_le [DecidableEq E] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (sample : Ω → Finset E) (p : ℝ) (hp : 0 ≤ p)
    (hlaw : ∀ X : Finset E, μ.real {ω | X ⊆ sample ω} = p ^ X.card)
    (support : J → Finset E) (r D B t : ℕ) (hcard : ∀ i, (support i).card = r)
    (hB : 0 < B) (ht : t * r ≤ D) :
    μ.real {ω | ∀ X ⊆ sample ω, X.card ≤ D →
      B ≤ Fintype.card {i : J // support i ⊆ sample ω \ X}} ≤
        ((Fintype.card J : ℝ) * p ^ r / (B : ℝ)) ^ t := by
  classical
  let bad : Set Ω := {ω | ∀ X ⊆ sample ω, X.card ≤ D →
    B ≤ Fintype.card {i : J // support i ⊆ sample ω \ X}}
  let candidates (f : Fin t → J) : Set Ω := {ω | Fits support (sample ω) f}
  let X (f : Fin t → J) : Ω → ℝ := (candidates f).indicator (fun _ => 1)
  let Z (ω : Ω) : ℝ := ∑ f, X f ω
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hpoint (ω : Ω) : bad.indicator (fun _ => (B : ℝ) ^ t) ω ≤ Z ω := by
    have hZ : Z ω = (Fintype.card { f : Fin t → J // Fits support (sample ω) f } : ℝ) := by
      simp only [Z, X, candidates, Set.indicator_apply, Set.mem_ofPred_eq,
        Fintype.card_subtype]
      rw [← Finset.sum_filter]
      simp
    by_cases h : ω ∈ bad
    · rw [Set.indicator_of_mem h, hZ]
      exact_mod_cast count_disjoint_of_no_deletion support (sample ω) r D B t
        (fun i => (hcard i).le) ht h
    · rw [Set.indicator_of_notMem h, hZ]
      positivity
  have hcand (f : Fin t → J) : μ.real (candidates f) ≤ (p ^ r) ^ t := by
    by_cases hf : Pairwise (fun i j => Disjoint (support (f i)) (support (f j)))
    · let U := (Finset.univ : Finset (Fin t)).biUnion fun i => support (f i)
      have hU : U.card = t * r := by
        rw [Finset.card_biUnion (fun _ _ _ _ h => hf h)]
        simp [hcard]
      have hset : candidates f = {ω | U ⊆ sample ω} := by
        ext ω
        constructor
        · intro h x hx
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
          exact h.1 i hi
        · intro h
          exact ⟨fun i x hx => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩), hf⟩
      rw [hset, hlaw, hU, Nat.mul_comm, pow_mul]
    · have hset : candidates f = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.2 fun _ h => hf h.2
      rw [hset, measureReal_empty]
      positivity
  have hint (f : Fin t → J) : Integrable (X f) μ :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have hzint : Integrable Z μ := integrable_finsetSum Finset.univ (fun f _ => hint f)
  have hkey : μ.real bad * (B : ℝ) ^ t ≤
      ((Fintype.card J : ℝ) * p ^ r) ^ t := by
    calc
      _ = ∫ ω, bad.indicator (fun _ => (B : ℝ) ^ t) ω ∂μ := by
        rw [integral_indicator_const _ (Set.to_countable _).measurableSet, smul_eq_mul]
      _ ≤ ∫ ω, Z ω ∂μ := integral_mono
        ((integrable_const _).indicator (Set.to_countable _).measurableSet) hzint hpoint
      _ = ∑ f : Fin t → J, μ.real (candidates f) := by
        simp only [Z]
        rw [integral_finsetSum _ (fun f _ => hint f)]
        apply Finset.sum_congr rfl
        intro f _
        change (∫ ω, (candidates f).indicator (fun _ => (1 : ℝ)) ω ∂μ) = _
        rw [integral_indicator_const _ (Set.to_countable _).measurableSet, smul_eq_mul, mul_one]
      _ ≤ ∑ _f : Fin t → J, (p ^ r) ^ t := Finset.sum_le_sum (fun f _ => hcand f)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, mul_pow]
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hBreal t)).2 hkey

/-- The sampled edges, with their loop-free witnesses retained in the type. -/
noncomputable def sampledEdges {V : Type*} [Fintype V] (A : SimpleGraph V) :
    Finset {e : Sym2 V // ¬e.IsDiag} := A.edgeFinset.subtype (fun e => ¬e.IsDiag)

/-- The deletion upper tail applies to finite families of edge witnesses
in the binomial random graph. -/
theorem binomial_measure_no_deletion_le {V : Type*} [Fintype V]
    (p : I) (support : J → Finset {e : Sym2 V // ¬e.IsDiag})
    (r D B t : ℕ) (hcard : ∀ i, (support i).card = r) (hB : 0 < B) (ht : t * r ≤ D) :
    (SimpleGraph.binomialRandom V p).real {A | ∀ X ⊆ sampledEdges A, X.card ≤ D →
      B ≤ Fintype.card {i : J // support i ⊆ sampledEdges A \ X}} ≤
        ((Fintype.card J : ℝ) * (p : ℝ) ^ r / (B : ℝ)) ^ t := by
  let _ : MeasurableSingletonClass (SimpleGraph V) := ⟨fun A => by
    have hpre : SimpleGraph.edgeSet ⁻¹' ({A.edgeSet} : Set (Set (Sym2 V))) = {A} := by
      ext G
      exact SimpleGraph.edgeSet_injective.eq_iff
    rw [← hpre]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)⟩
  apply measure_no_deletion_le _ sampledEdges (p : ℝ) p.property.1 _ support r D B t hcard hB ht
  intro X
  let e : {e : Sym2 V // ¬e.IsDiag} ↪ Sym2 V := Function.Embedding.subtype _
  have hX : {A : SimpleGraph V | X ⊆ sampledEdges A} = CycleCommonNeighbors.containsEdges (X.map e) := by
    ext A
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_subtype.mp (h hy))
    · intro h y hy
      exact Finset.mem_subtype.mpr (SimpleGraph.mem_edgeFinset.mpr (h _ (Finset.mem_map.mpr ⟨y, hy, rfl⟩)))
  have hdiag : ∀ y ∈ X.map e, ¬ y.IsDiag := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  simp [hX, Measure.real, CycleCommonNeighbors.prob_containsEdges p _ hdiag]

/-- Apply the deletion bound simultaneously to several witness sizes. Taking
the union of the individual deletion sets preserves every witness cap. -/
theorem binomial_measure_no_grouped_deletion_le {V ι : Type*} [Fintype V]
    (p : I) (levels : Finset ι) (Witness : ι → Type*) [∀ i, Fintype (Witness i)]
    (support : ∀ i, Witness i → Finset {e : Sym2 V // ¬e.IsDiag})
    (r B : ι → ℕ) (D t : ℕ) (hcard : ∀ i w, (support i w).card = r i)
    (hB : ∀ i ∈ levels, 0 < B i) (hD : ∑ i ∈ levels, t * r i ≤ D) :
    (SimpleGraph.binomialRandom V p).real {A | ¬∃ X ⊆ sampledEdges A, X.card ≤ D ∧
      ∀ i ∈ levels, Fintype.card {w : Witness i // support i w ⊆ sampledEdges A \ X} < B i} ≤
        ∑ i ∈ levels, ((Fintype.card (Witness i) : ℝ) * (p : ℝ) ^ r i / (B i : ℝ)) ^ t := by
  classical
  let μ := SimpleGraph.binomialRandom V p
  let bad (i : ι) : Set (SimpleGraph V) := {A | ∀ X ⊆ sampledEdges A, X.card ≤ t * r i →
    B i ≤ Fintype.card {w : Witness i // support i w ⊆ sampledEdges A \ X}}
  have hcover : {A | ¬∃ X ⊆ sampledEdges A, X.card ≤ D ∧
      ∀ i ∈ levels, Fintype.card {w : Witness i // support i w ⊆ sampledEdges A \ X} < B i} ⊆
      ⋃ i ∈ levels, bad i := by
    intro A hA
    by_contra hbad
    have hgood (i : ι) (hi : i ∈ levels) : ∃ X ⊆ sampledEdges A, X.card ≤ t * r i ∧
        Fintype.card {w : Witness i // support i w ⊆ sampledEdges A \ X} < B i := by
      have h := fun h => hbad (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, h⟩⟩)
      change ¬ (∀ X ⊆ sampledEdges A, X.card ≤ t * r i →
        B i ≤ Fintype.card {w : Witness i // support i w ⊆ sampledEdges A \ X}) at h
      push Not at h
      exact h
    let X (i : ι) := if hi : i ∈ levels then (hgood i hi).choose else ∅
    have hX (i : ι) (hi : i ∈ levels) : X i ⊆ sampledEdges A ∧ (X i).card ≤ t * r i ∧
        Fintype.card {w : Witness i // support i w ⊆ sampledEdges A \ X i} < B i := by
      simpa only [X, dif_pos hi] using (hgood i hi).choose_spec
    let full := levels.biUnion X
    apply hA
    refine ⟨full, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
      exact (hX i hi).1 he
    · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i hi => (hX i hi).2.1)).trans hD)
    · intro i hi
      apply lt_of_le_of_lt ?_ (hX i hi).2.2
      apply Fintype.card_subtype_mono
      intro w hw e he
      have hmem := Finset.mem_sdiff.mp (hw he)
      exact Finset.mem_sdiff.mpr ⟨hmem.1, fun h => hmem.2 (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)⟩
  calc
    _ ≤ μ.real (⋃ i ∈ levels, bad i) := measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ i ∈ levels, μ.real (bad i) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => binomial_measure_no_deletion_le p
      (support i) (r i) (t * r i) (B i) t (hcard i) (hB i hi) le_rfl

#print axioms count_disjoint_of_no_deletion
#print axioms measure_no_deletion_le
#print axioms binomial_measure_no_deletion_le
#print axioms binomial_measure_no_grouped_deletion_le

end Erdos559.CycleCountingDeletion
