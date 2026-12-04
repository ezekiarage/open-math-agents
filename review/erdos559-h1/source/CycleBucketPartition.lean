import CycleCommonNeighborTail
import Mathlib.Probability.Distributions.Uniform

/-!
The simultaneous bucket partition used before the first-free argument
in Conlon–Nenadov–Trujić, Lemma 4.1.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Erdos559.CycleBucketPartition

open CycleCommonNeighborTail

/-- Under the usual union-bound condition, one partition leaves at least
half the mean size in each bucket of every prescribed neighbor list. -/
theorem exists_partition_with_large_slices {V J : Type*} [Fintype V] [Fintype J]
    (k : ℕ) (hk : 0 < k) (rows : J → Finset V) (m : ℝ)
    (hrows : ∀ i, m ≤ ((rows i).card : ℝ))
    (hbudget : (Fintype.card J : ℝ) * k * Real.exp (-(m / (16 * k))) < 1) :
    ∃ assign : V → Fin k, ∀ i a,
      m / (2 * k) < (((rows i).filter fun v => assign v = a).card : ℝ) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let law : Measure (Fin k) := (PMF.uniformOfFintype (Fin k)).toMeasure
  let μ : Measure (V → Fin k) := Measure.pi fun _ : V => law
  have : IsProbabilityMeasure law := by dsimp [law]; infer_instance
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let act (a : Fin k) (v : V) : Set (V → Fin k) := {ω | ω v = a}
  have hmeas (a : Fin k) (v : V) : MeasurableSet (act a v) :=
    (measurableSet_singleton a).preimage (measurable_pi_apply v)
  have hindep (a : Fin k) : iIndepSet (act a) μ := by
    have h := iIndepFun_pi (μ := fun _ : V => law)
      (X := fun _ => id) (fun _ => aemeasurable_id)
    apply (iIndepSet_iff_meas_biInter (hmeas a)).2
    intro s
    exact h.measure_inter_preimage_eq_mul s (sets := fun _ => {a})
      (fun _ _ => measurableSet_singleton _)
  have hprob (a : Fin k) (v : V) : μ.real (act a v) = (k : ℝ)⁻¹ := by
    have hmap := (measurePreserving_eval (fun _ : V => law) v).map_eq
    have heq : μ (act a v) = law {a} := calc
      _ = (Measure.map (fun f : V → Fin k => f v) μ) {a} := by
        rw [Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton a)]
        rfl
      _ = _ := congrArg (fun M : Measure (Fin k) => M {a}) hmap
    unfold Measure.real
    rw [heq]
    simp [law, PMF.uniformOfFintype_apply]
  let bad (t : J × Fin k) : Set (V → Fin k) :=
    {ω | (((rows t.1).filter fun v => ω v = t.2).card : ℝ) ≤ m / (2 * k)}
  have htail (t : J × Fin k) : μ.real (bad t) ≤ Real.exp (-(m / (16 * k))) := by
    have h := (indicator_count_tails (μ := μ) (rows t.1) (act t.2) (hmeas t.2)
      (hindep t.2) (k : ℝ)⁻¹ (1 / 2) (by positivity) (by norm_num) (by norm_num)
      (fun v _ => hprob t.2 v)).1
    have hscale := mul_le_mul_of_nonneg_left (hrows t.1) (inv_nonneg.mpr hkR.le)
    have hbound : m / (2 * k) ≤ (1 - 1 / 2) * ((k : ℝ)⁻¹ * (rows t.1).card) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv m]
      ring_nf at hscale ⊢
      linarith
    refine (measureReal_mono ?_).trans (h.trans ?_)
    · intro ω hω
      change (((rows t.1).filter fun v => ω v = t.2).card : ℝ) ≤ m / (2 * k) at hω
      change _ ≤ (1 - 1 / 2) * ((k : ℝ)⁻¹ * (rows t.1).card)
      convert hω.trans hbound using 1 <;> try rfl
      apply congrArg (fun S : Finset V => (S.card : ℝ))
      ext v
      simp only [Finset.mem_filter, act, Set.mem_ofPred_eq]
    · apply Real.exp_le_exp.mpr
      rw [div_mul_eq_div_div, div_eq_mul_inv m]
      ring_nf at hscale ⊢; linarith
  have hfail : μ.real (⋃ t, bad t) < 1 := by
    refine lt_of_le_of_lt (measureReal_iUnion_fintype_le bad) ?_
    calc
      _ ≤ ∑ _t : J × Fin k, Real.exp (-(m / (16 * k))) :=
        Finset.sum_le_sum (fun t _ => htail t)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Nat.cast_mul]
      _ < 1 := hbudget
  have hsome : Set.Nonempty (⋃ t, bad t)ᶜ := by
    by_contra hnone
    have huniv : (⋃ t, bad t) = Set.univ := Set.eq_univ_of_forall fun ω => by
      by_contra hω
      exact hnone ⟨ω, hω⟩
    simp [huniv] at hfail
  obtain ⟨assign, hasgn⟩ := hsome
  refine ⟨assign, fun i a => lt_of_not_ge ?_⟩
  intro hi
  exact hasgn (Set.mem_iUnion.mpr ⟨(i, a), hi⟩)

#print axioms exists_partition_with_large_slices

end Erdos559.CycleBucketPartition
