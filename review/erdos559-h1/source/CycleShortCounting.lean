import CycleLongH1
import CycleCountingInduceLists
import CycleInducedCountingLaw
import CycleShortCountingScales

/-!
Conlon–Nenadov–Trujić, Lemma 3.7, specialized to the short cycles of
Lemma 4.2 (https://arxiv.org/html/2110.01897v2#S3.SS2). The input is the
exponential KŁR embedding bound on a single vertex set partitioned into
equal classes. The subset union and the reduction to the exact nested
H1 are proved here.
-/

open MeasureTheory unitInterval
open scoped Classical

namespace Erdos559.CycleShortCounting

open CycleEmbedding CycleCountingInduceLists CycleShortCountingScales CycleInducedCountingLaw

/-- The exponentially small failure bound for one balanced set of classes.
The exponent cutoff is the reciprocal of the two-density of the cycle. -/
def SpanningExponentialBound (L : ℕ) (γ ε₀ C b : ℝ) (s₀ : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (m : ℕ) [NeZero L] (ε : ℝ) (p : I),
    Fintype.card V = L * m → s₀ ≤ Fintype.card V → 0 < m → 0 < ε → ε ≤ ε₀ →
    C ≤ (p : ℝ) * (Fintype.card V : ℝ) ^ cycleExponent L →
    (SimpleGraph.binomialRandom V p).real
      {A | ¬SpanningCycleCounting L m (p : ℝ) ε γ A} ≤
        Real.exp (-(b * (Fintype.card V : ℝ) ^ 2 * (p : ℝ)))

/-- The fixed-set part of Lemma 3.7, the cycle case of the sparse
embedding estimate used before taking the vertex-subset union. -/
def FixedSpanningCountingInput : Prop :=
  ∀ (L : ℕ) (γ : ℝ), 5 ≤ L → 0 < γ →
    ∃ ε₀ C b : ℝ, ∃ s₀ : ℕ, 0 < ε₀ ∧ 0 < C ∧ 0 < b ∧ SpanningExponentialBound L γ ε₀ C b s₀

private theorem size_exponent_le_size {L s : ℕ} (hL : 3 ≤ L) (hs : 1 ≤ s) :
    (s : ℝ) ^ cycleExponent L ≤ s := by
  have hl : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hdiv : cycleExponent L ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < (L : ℝ) - 1)).2 (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) hdiv).trans_eq (Real.rpow_one _)

set_option maxHeartbeats 1500000 in
/-- The fixed-set KŁR estimate implies the exact ambient counting event
for all cycle lengths in `[ℓ, 4*ℓ]`, simultaneously. -/
theorem bounded_counting_input_of_fixed_spanning (fixed : FixedSpanningCountingInput) :
    BoundedCountingInput := by
  intro ℓ _η γ hℓ _hη hγ
  have hfamily (L : ℕ) : ∃ ε₀ C b : ℝ, ∃ s₀ : ℕ, 0 < ε₀ ∧ 0 < C ∧ 0 < b ∧
      (5 ≤ L → SpanningExponentialBound L γ ε₀ C b s₀) := by
    by_cases hL : 5 ≤ L
    · obtain ⟨e, K, c, t, he, hK, hc, h⟩ := fixed L γ hL hγ
      exact ⟨e, K, c, t, he, hK, hc, fun _ => h⟩
    · exact ⟨1, 1, 1, 0, by norm_num, by norm_num, by norm_num, fun h => (hL h).elim⟩
  choose e C b t he hC hb hfixed using hfamily
  let lengths := Finset.Icc ℓ (4 * ℓ)
  let threshold (L : ℕ) := max (C L) (t L : ℝ)
  obtain ⟨ε, K₀, b₀, hε, hK₀, hb₀, hconstants⟩ := common_constants lengths e threshold b
    (fun L _ => ⟨he L, (hC L).trans_le (le_max_left _ _), hb L⟩)
  let K := max K₀ (3 / b₀)
  refine ⟨ε, K, max 9 (4 * ℓ + 1), hε, hK₀.trans_le (le_max_left _ _), ?_⟩
  intro N hN
  have hN₉ : 9 ≤ N := (le_max_left _ _).trans hN
  have hN₁ : 1 ≤ N := by omega
  have hlengthN : lengths.card ≤ N := by
    refine (Finset.card_le_card (t := Finset.range (4 * ℓ + 1)) ?_).trans ?_
    · intro L hL
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hL).2; omega)
    · rw [Finset.card_range]
      exact (le_max_right _ _).trans hN
  let localBad (p : I) (S : Finset (Fin N)) (L : ℕ) : Set (SimpleGraph (S : Set (Fin N))) :=
    if hL : 5 ≤ L then
      letI : NeZero L := ⟨by omega⟩
      let m := S.card / L
      if S.card = L * m ∧ 0 < m ∧ K ≤ (p : ℝ) * (m : ℝ) ^ cycleExponent ℓ ∧
          K * Real.log (N : ℝ) ≤ (m : ℝ) * (p : ℝ) then
        {A | ¬SpanningCycleCounting L m (p : ℝ) ε γ A}
      else ∅
    else ∅
  let bad (p : I) (S : Finset (Fin N)) : Set (SimpleGraph (Fin N)) :=
    ⋃ L ∈ lengths, (fun A : SimpleGraph (Fin N) => A.induce (S : Set (Fin N))) ⁻¹' localBad p S L
  let fail (p : I) : Set (SimpleGraph (Fin N)) := {A | ∃ S : Finset (Fin N), S.Nonempty ∧ A ∈ bad p S}
  refine ⟨fun p => (fail p)ᶜ, ?_⟩
  intro p _hp
  let μ := SimpleGraph.binomialRandom (Fin N) p
  have hbad (S : Finset (Fin N)) (hS : S.Nonempty) :
      μ.real (bad p S) ≤ (((N : ℝ)⁻¹) ^ 2) ^ S.card := by
    apply length_union_margin μ hN₁ (Finset.card_pos.mpr hS) lengths hlengthN
    intro L hL
    rw [measureReal_induce_preimage]
    have hℓL : ℓ ≤ L := (Finset.mem_Icc.mp hL).1
    have hL₅ : 5 ≤ L := hℓ.trans hℓL
    have hL₃ : 3 ≤ L := by omega
    let m := S.card / L
    let _ : NeZero L := ⟨by omega⟩
    by_cases hcase : S.card = L * (S.card / L) ∧ 0 < S.card / L ∧
        K ≤ (p : ℝ) * ((S.card / L : ℕ) : ℝ) ^ cycleExponent ℓ ∧
        K * Real.log (N : ℝ) ≤ ((S.card / L : ℕ) : ℝ) * (p : ℝ)
    · have hc := hcase.1
      have hm := hcase.2.1
      have hpower := hcase.2.2.1
      have hlog := hcase.2.2.2
      obtain ⟨heL, hCL, hbL⟩ := hconstants L hL
      have hmS : m ≤ S.card := Nat.div_le_self _ _
      have hscale := power_threshold_mono (by omega : 3 ≤ ℓ) hℓL hm hmS p.property.1 hpower
      have htS : t L ≤ S.card := by
        have hT : (t L : ℝ) ≤ K := (le_max_right _ _).trans (hCL.trans (le_max_left _ _))
        have hpow := size_exponent_le_size hL₃ (Finset.card_pos.mpr hS)
        have hupper : (p : ℝ) * (S.card : ℝ) ^ cycleExponent L ≤ S.card :=
          (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg S.card) _) p.property.2).trans hpow
        exact Nat.cast_le.mp (hT.trans (hscale.trans hupper))
      have hK : C L ≤ K := (le_max_left _ _).trans (hCL.trans (le_max_left _ _))
      let _ : Fintype (S : Set (Fin N)) := (inferInstance : Fintype ↥S)
      have hSC : Fintype.card (S : Set (Fin N)) = S.card := Fintype.card_coe S
      have hcount := hfixed L hL₅ (S : Set (Fin N)) m ε p
        (by rw [hSC]; exact hc)
        (by rw [hSC]; exact htS) hm hε heL
        (by rw [hSC]; exact hK.trans hscale)
      simp only [localBad, dif_pos hL₅, if_pos hcase]
      refine (hcount.trans ?_).trans (exponential_subset_margin hN₁ hmS hb₀
        (le_max_right _ _) hlog p.property.1)
      rw [hSC]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbL (sq_nonneg (S.card : ℝ))) p.property.1))
    · simp only [localBad, dif_pos hL₅, if_neg hcase, measureReal_empty]
      positivity
  have hfail : μ.real (fail p) ≤ 1 / 8 :=
    CycleCounting.subset_failure_bound μ N hN₉ (bad p) hbad
  refine ⟨?_, ?_⟩
  · rw [compl_compl]
    calc
      μ (fail p) = ENNReal.ofReal (μ.real (fail p)) := (ofReal_measureReal (μ := μ)).symm
      _ ≤ ENNReal.ofReal (1 / 8 : ℝ) := ENNReal.ofReal_le_ofReal hfail
      _ = 1 / 8 := by
        simp only [one_div]
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
  · intro A hA G hGA L _ hℓL hL m hpower hlog U hsize hdis hreg
    let S := (Finset.univ : Finset (Fin L)).biUnion U
    have hcard : S.card = L * m := card_union_cycle_lists U hsize hdis
    have hL₅ : 5 ≤ L := hℓ.trans hℓL
    have hLpos : 0 < L := by omega
    have hm : 0 < m := by
      have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hKpos : 0 < K := hK₀.trans_le (le_max_left _ _)
      by_contra! h
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero, zero_mul] at hlog
      exact (not_lt_of_ge hlog) (mul_pos hKpos hlogpos)
    have hS : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.mul_pos hLpos hm)
    have hquot : S.card / L = m := by rw [hcard, Nat.mul_div_cancel_left _ hLpos]
    have hcase : S.card = L * (S.card / L) ∧ 0 < S.card / L ∧
        K ≤ (p : ℝ) * ((S.card / L : ℕ) : ℝ) ^ cycleExponent ℓ ∧
        K * Real.log (N : ℝ) ≤ ((S.card / L : ℕ) : ℝ) * (p : ℝ) := by
      rw [hquot]
      exact ⟨hcard, hm, hpower, hlog⟩
    have hlocal : SpanningCycleCounting L m (p : ℝ) ε γ (A.induce (S : Set (Fin N))) := by
      by_contra! h
      apply hA
      refine ⟨S, hS, Set.mem_iUnion.mpr ⟨L, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hℓL, hL⟩, ?_⟩⟩⟩
      change A.induce (S : Set (Fin N)) ∈ localBad p S L
      simp only [localBad, dif_pos hL₅, if_pos hcase, Set.mem_ofPred_eq]
      simpa only [hquot] using h
    exact embed_of_induced_counting hGA U S (fun i _ h => Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, h⟩) hsize hdis hreg hlocal

/-- The fixed-set exponential cycle estimate is sufficient for the exact nested H1. -/
theorem nested_h1_of_fixed_spanning (fixed : FixedSpanningCountingInput) :
    OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H1 :=
  CycleLongH1.nested_h1_of_bounded_counting (bounded_counting_input_of_fixed_spanning fixed)

#print axioms bounded_counting_input_of_fixed_spanning
#print axioms nested_h1_of_fixed_spanning

end Erdos559.CycleShortCounting
