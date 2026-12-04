import CycleCommonNeighborFullUniform
import CycleSharedAnchorUniform
import CycleDensityThreshold

/-!
The joint ambient event used for the long-cycle argument in
Conlon–Nenadov–Trujić. A geometric sum controls both families of tests
with a common probability budget.
-/

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical ENNReal

namespace Erdos559.CycleLongAmbientEvent

open CycleCommonNeighborUniform CycleCommonNeighborFullUniform
  CycleSharedAnchorUniform CycleDensity

/-- An adjustable probability bound for ordered tests. The full geometric
sum records the dependence on the allowed ratio. -/
theorem measure_ordered_tests_le_geometric_of_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {N : ℕ} (hN : 2 ≤ N)
    {A : ℝ} (hA : 5 * Real.log (N : ℝ) ≤ A)
    {q : ℝ≥0∞} (hq : ((N : ℝ≥0∞)⁻¹)^2 ≤ q)
    (Bad : (k : ℕ) → OrderedPairTest N (k + 1) → Set Ω)
    (hbad : ∀ k f, μ.real (Bad k f) ≤ 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * A))) :
    μ (⋃ k, ⋃ f, Bad k f) ≤ q * (1 - q)⁻¹ := by
  have hnpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hmass (k : ℕ) (f : OrderedPairTest N (k + 1)) :
      μ (Bad k f) ≤ (((N : ℝ≥0∞)⁻¹)^4)^(k + 1) := by
    calc
      _ = ENNReal.ofReal (μ.real (Bad k f)) :=
        (ofReal_measureReal (μ := μ) (s := Bad k f)).symm
      _ ≤ ENNReal.ofReal ((((N : ℝ)⁻¹)^4)^(k + 1)) :=
        ENNReal.ofReal_le_ofReal ((hbad k f).trans
          (two_exp_neg_mul_le_inverse_power hN (by omega) hA))
      _ = _ := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast]
  have hratio : (N : ℝ≥0∞)^2 * ((N : ℝ≥0∞)⁻¹)^4 = ((N : ℝ≥0∞)⁻¹)^2 := by
    calc
      _ = ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹)^2 * ((N : ℝ≥0∞)⁻¹)^2 := by ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top N), one_pow, one_mul]
  calc
    _ ≤ ∑' k : ℕ, ((N : ℝ≥0∞)^2 * ((N : ℝ≥0∞)⁻¹)^4)^(k + 1) :=
      measure_ordered_pair_test_union_le μ _ Bad hmass
    _ ≤ ∑' k : ℕ, q^(k + 1) := by
      rw [hratio]
      exact ENNReal.tsum_le_tsum fun _ => pow_le_pow_left' hq _
    _ = _ := ENNReal.tsum_geometric_add_one q

private theorem measure_ordered_tests_le_one_eightieth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {N : ℕ} (hN : 9 ≤ N)
    {A : ℝ} (hA : 5 * Real.log (N : ℝ) ≤ A)
    (Bad : (k : ℕ) → OrderedPairTest N (k + 1) → Set Ω)
    (hbad : ∀ k f, μ.real (Bad k f) ≤ 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * A))) :
    μ (⋃ k, ⋃ f, Bad k f) ≤ 1 / 80 := by
  have hNcast : (9 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
  have hq : ((N : ℝ≥0∞)⁻¹)^2 ≤ 1 / 81 := calc
    _ ≤ ((9 : ℝ≥0∞)⁻¹)^2 := pow_le_pow_left' (ENNReal.inv_le_inv.mpr hNcast) _
    _ = 1 / 81 := by rw [← ENNReal.inv_pow]; norm_num
  refine (measure_ordered_tests_le_geometric_of_exp μ (by omega) hA hq Bad hbad).trans_eq ?_
  simp only [one_div]
  have hsub : (1 : ℝ≥0∞) - 81⁻¹ = 80 * 81⁻¹ := by
    apply ENNReal.sub_eq_of_eq_add' (by norm_num)
    calc
      (1 : ℝ≥0∞) = 81 * 81⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      _ = (80 + 1) * (81 : ℝ≥0∞)⁻¹ := by norm_num
      _ = 80 * 81⁻¹ + 81⁻¹ := by rw [add_mul, one_mul]
  rw [hsub, ENNReal.mul_inv (.inl (by norm_num : (80 : ℝ≥0∞) ≠ 0))
    (.inl (by norm_num : (80 : ℝ≥0∞) ≠ ∞)), inv_inv]
  calc
    (81 : ℝ≥0∞)⁻¹ * (80⁻¹ * 81) = (81 * 81⁻¹) * 80⁻¹ := by ac_rfl
    _ = 80⁻¹ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- At `N ≥ 9` the pair family event takes at most one eightieth of the probability budget. -/
theorem disjoint_failure_le {N : ℕ} (hN : 9 ≤ N) (p : I) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hVertices : 2 ≤ (δ / 8) * ((N : ℝ) * (p : ℝ)^2))
    (hmargin : 5 * Real.log (N : ℝ) ≤ (δ^2/256) * ((N : ℝ) * (p : ℝ)^2)) :
    SimpleGraph.binomialRandom (Fin N) p (CycleCommonNeighborFullUniform.goodGraphs p δ)ᶜ ≤ 1 / 80 := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  let C := (δ^2/256) * ((N : ℝ) * (p : ℝ)^2)
  let valid (k : ℕ) (f : OrderedPairTest N (k + 1)) : Prop :=
    f.family.card = k + 1 ∧ Eligible p δ f.family ∧ ∀ P ∈ f.family, P.card = 2
  let Bad (k : ℕ) (f : OrderedPairTest N (k + 1)) : Set (SimpleGraph (Fin N)) :=
    if valid k f then badFamily p δ f.family else ∅
  have htest (k : ℕ) (f : OrderedPairTest N (k + 1)) :
      μ.real (Bad k f) ≤ 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * C)) := by
    by_cases h : valid k f
    · dsimp only [Bad]
      rw [if_pos h]
      simpa only [h.1] using badFamily_measure p hδ hδ₁ hVertices f.family h.2.1 h.2.2
    · simp only [Bad, if_neg h, measureReal_empty]
      positivity
  refine (measure_mono ?_).trans (measure_ordered_tests_le_one_eightieth μ hN hmargin Bad htest)
  intro G hG
  by_contra hnone
  apply hG
  intro F hF hne hpair hbad
  obtain ⟨k, hk⟩ : ∃ k, F.card = k + 1 :=
    ⟨F.card - 1, by have := Finset.card_pos.mpr hne; omega⟩
  obtain ⟨f, hf⟩ := ordered_pair_test_enumerates F hk hpair
  have hv : valid k f := by dsimp only [valid]; rw [hf]; exact ⟨hk, hF, hpair⟩
  apply hnone
  refine Set.mem_iUnion₂.mpr ⟨k, f, ?_⟩
  dsimp only [Bad]
  rw [if_pos hv, hf]
  exact hbad

/-- The outside-neighbor bound for every small shared-anchor source set. -/
def starGood {N : ℕ} (p : I) (δ : ℝ) : Set (SimpleGraph (Fin N)) :=
  {G | ∀ (a : Fin N) (S : Finset (Fin N)), a ∉ S → S.Nonempty →
    (S.card : ℝ) * (p : ℝ) ≤ δ →
      (1 - δ) * ((S.card : ℝ) * N * (p : ℝ)^2) ≤ (outsideCount a S G : ℝ)}

/-- At `N ≥ 9` the shared-anchor event takes at most one eightieth of the probability budget. -/
theorem star_failure_le {N : ℕ} (hN : 9 ≤ N) (p : I) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hNp : 16 ≤ (N : ℝ) * (p : ℝ)) (hδN : 16 ≤ δ * (N : ℝ))
    (hmargin : 5 * Real.log (N : ℝ) ≤ δ^2 * (N : ℝ) * (p : ℝ)^2 / 256) :
    SimpleGraph.binomialRandom (Fin N) p (starGood p δ)ᶜ ≤ 1 / 80 := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  let C := δ^2 * (N : ℝ) * (p : ℝ)^2 / 256
  let source (k : ℕ) (f : OrderedPairTest N (k + 1)) : Finset (Fin N) :=
    Finset.univ.image fun i => (f i).2
  let anchor (k : ℕ) (f : OrderedPairTest N (k + 1)) : Fin N := (f 0).1
  let valid (k : ℕ) (f : OrderedPairTest N (k + 1)) : Prop :=
    (source k f).card = k + 1 ∧ anchor k f ∉ source k f ∧
      ((source k f).card : ℝ) * (p : ℝ) ≤ δ
  let Bad (k : ℕ) (f : OrderedPairTest N (k + 1)) : Set (SimpleGraph (Fin N)) :=
    if valid k f then
      {G | (outsideCount (anchor k f) (source k f) G : ℝ) <
        (1 - δ) * (((source k f).card : ℝ) * N * (p : ℝ)^2)}
    else ∅
  have htest (k : ℕ) (f : OrderedPairTest N (k + 1)) :
      μ.real (Bad k f) ≤ 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * C)) := by
    by_cases h : valid k f
    · have hsize := h.2.2
      have hfirst : 16 * ((source k f).card : ℝ) ≤ δ * (N : ℝ) := calc
        _ ≤ ((N : ℝ) * (p : ℝ)) * ((source k f).card : ℝ) :=
          mul_le_mul_of_nonneg_right hNp (Nat.cast_nonneg _)
        _ = (((source k f).card : ℝ) * (p : ℝ)) * (N : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg N)
      have hexcluded : (((source k f).card + 1 : ℕ) : ℝ) ≤ δ / 8 * (N : ℝ) := by
        push_cast
        nlinarith only [hfirst, hδN]
      have hfixed := fixed_star_lower_tail p (anchor k f) (source k f) hδ hδ₁ h.2.1
        hsize hexcluded
      dsimp only [Bad]
      rw [if_pos h, h.1]
      rw [h.1] at hfixed
      exact hfixed.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2))
    · simp only [Bad, if_neg h, measureReal_empty]
      positivity
  refine (measure_mono ?_).trans (measure_ordered_tests_le_one_eightieth μ hN hmargin Bad htest)
  intro G hG
  by_contra hnone
  apply hG
  intro a S ha hS hsize
  by_contra! hlow
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 :=
    ⟨S.card - 1, by have := Finset.card_pos.mpr hS; omega⟩
  let e : Fin (k + 1) ≃ ↥S := Fintype.equivOfCardEq (by simpa using hk.symm)
  let f : OrderedPairTest N (k + 1) := fun i => (a, (e i).val)
  have hf : source k f = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective (⟨x, hx⟩ : ↥S)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have hv : valid k f := by dsimp only [valid]; rw [hf]; exact ⟨hk, ha, hsize⟩
  apply hnone
  refine Set.mem_iUnion₂.mpr ⟨k, f, ?_⟩
  dsimp only [Bad]
  rw [if_pos hv, hf]
  exact hlow

/-- Both ambient common-neighborhood estimates hold on this event. -/
def jointGood {N : ℕ} (p : I) (δ : ℝ) : Set (SimpleGraph (Fin N)) :=
  CycleCommonNeighborFullUniform.goodGraphs p δ ∩ starGood p δ

theorem joint_failure_le {N : ℕ} (hN : 9 ≤ N) (p : I) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hVertices : 2 ≤ (δ / 8) * ((N : ℝ) * (p : ℝ)^2))
    (hNp : 16 ≤ (N : ℝ) * (p : ℝ)) (hδN : 16 ≤ δ * (N : ℝ))
    (hmargin : 5 * Real.log (N : ℝ) ≤ δ^2 * ((N : ℝ) * (p : ℝ)^2) / 256) :
    SimpleGraph.binomialRandom (Fin N) p (jointGood p δ)ᶜ ≤ 1 / 40 := by
  have hpairs : 5 * Real.log (N : ℝ) ≤ (δ^2/256) * ((N : ℝ) * (p : ℝ)^2) :=
    hmargin.trans_eq (by ring)
  have hstar : 5 * Real.log (N : ℝ) ≤ δ^2 * (N : ℝ) * (p : ℝ)^2 / 256 :=
    hmargin.trans_eq (by ring)
  rw [jointGood, Set.compl_inter]
  calc
    _ ≤ SimpleGraph.binomialRandom (Fin N) p (CycleCommonNeighborFullUniform.goodGraphs p δ)ᶜ +
        SimpleGraph.binomialRandom (Fin N) p (starGood p δ)ᶜ := measure_union_le _ _
    _ ≤ 1 / 80 + 1 / 80 := add_le_add
      (disjoint_failure_le hN p hδ hδ₁ hVertices hpairs)
      (star_failure_le hN p hδ hδ₁ hNp hδN hstar)
    _ = _ := by
      simp only [one_div]
      have h80 : (80 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      have h40 : (40 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h80, h80⟩) h40).mp
      rw [ENNReal.toReal_add h80 h80]
      norm_num

/-- The same event and probability budget work at every allowed density
once the number of ambient vertices exceeds a common threshold. -/
theorem eventually_joint_failure_le (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : I), (N : ℝ)^(-1 / 2 + η) ≤ (p : ℝ) →
      SimpleGraph.binomialRandom (Fin N) p (jointGood p δ)ᶜ ≤ 1 / 40 := by
  filter_upwards [eventually_uniform_neighbor_scales η δ hη hδ,
    eventually_ge_atTop (9 : ℕ)] with N hscale hN
  intro p hp
  obtain ⟨hmargin, hVertices, hNp, hδN⟩ := hscale p hp p.property.2
  exact joint_failure_le hN p hδ.le hδ₁ hVertices hNp hδN hmargin

#print axioms measure_ordered_tests_le_geometric_of_exp
#print axioms disjoint_failure_le
#print axioms star_failure_le
#print axioms joint_failure_le
#print axioms eventually_joint_failure_le

end Erdos559.CycleLongAmbientEvent
