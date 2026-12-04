import CycleSharedAnchor
import CycleCommonNeighborUniform

/-!
Uniform lower expansion for the ambient shared-anchor neighbor tests.
The growth of monochromatic subgraphs still requires a lower degree bound
and a comparison of deleted edges with the ambient common-neighbor counts.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped Classical ENNReal

namespace Erdos559.CycleSharedAnchorUniform

open CycleSharedAnchor CycleCommonNeighborTail CycleCommonNeighborUniform

private noncomputable abbrev excluded {N : ℕ} (a : Fin N) (S : Finset (Fin N)) : Finset (Fin N) := by
  letI : DecidableEq (Fin N) := fun x y => Classical.propDecidable (x = y)
  exact insert a S

/-- Count vertices outside the source set and its fixed shared anchor. -/
noncomputable def outsideCount {N : ℕ} (a : Fin N) (S : Finset (Fin N))
    (G : SimpleGraph (Fin N)) : ℕ :=
  (Finset.univ.filter fun w : {v : Fin N // v ∉ excluded a S} =>
    G ∈ sharedAnchor a S w.val).card

/-- The outside trials give a lower bound for the full ambient neighborhood
union. -/
theorem outsideCount_le_total {N : ℕ} (a : Fin N) (S : Finset (Fin N))
    (G : SimpleGraph (Fin N)) :
    outsideCount a S G ≤ (Finset.univ.filter fun w => G ∈ sharedAnchor a S w).card := by
  let hits := Finset.univ.filter fun w : {v : Fin N // v ∉ excluded a S} =>
    G ∈ sharedAnchor a S w.val
  let embedding : {v : Fin N // v ∉ excluded a S} ↪ Fin N :=
    ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  have hsub : hits.map embedding ⊆ Finset.univ.filter (fun w => G ∈ sharedAnchor a S w) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  exact (Finset.card_map embedding).symm.trans_le (Finset.card_le_card hsub)

private theorem candidate_card {N : ℕ} (a : Fin N) (S : Finset (Fin N)) (ha : a ∉ S) :
    (Finset.univ : Finset {v : Fin N // v ∉ excluded a S}).card = N - (S.card + 1) := by
  rw [Finset.card_univ, Fintype.card_subtype_compl (fun v => v ∈ excluded a S), Fintype.card_fin,
    Fintype.card_coe]
  let _ : DecidableEq (Fin N) := fun x y => Classical.propDecidable (x = y)
  unfold excluded
  rw [Finset.card_insert_of_notMem ha]

/-- At small source sizes the exact outside mean stays close to the linear
approximation, even after excluding all source vertices and the anchor. -/
private theorem outside_mean_lower {N k : ℕ} {p δ : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsize : (k : ℝ) * p ≤ δ)
    (hcard : k + 1 ≤ N) (hexcluded : ((k + 1 : ℕ) : ℝ) ≤ δ / 8 * (N : ℝ)) :
    let M := (k : ℝ) * (N : ℝ) * p^2
    let m := p * (1 - (1 - p)^k) * ((N - (k + 1) : ℕ) : ℝ)
    (1 - δ) * M ≤ (1 - δ / 4) * m ∧ M / 4 ≤ m := by
  let M := (k : ℝ) * (N : ℝ) * p^2
  let z := (k : ℝ) * p
  let q := 1 - (1 - p)^k
  let C := ((N - (k + 1) : ℕ) : ℝ)
  let m := p * q * C
  have hc : (1 - δ / 8) * (N : ℝ) ≤ C := by
    dsimp [C]
    rw [Nat.cast_sub hcard]
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hq : (1 - δ / 2) * z ≤ q := by
    refine le_trans ?_ (activation_sandwich p hp hp₁ k).1
    change (1 - δ / 2) * z ≤ z - z^2 / 2
    have hprod := mul_le_mul_of_nonneg_right hsize hz
    change z * z ≤ δ * z at hprod
    nlinarith only [hprod]
  have hq₀ : 0 ≤ q := by
    apply sub_nonneg.mpr
    exact pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self _ hp)
  have hlo : (1 - 5 * δ / 8) * M ≤ m := by
    calc
      _ ≤ ((1 - δ / 2) * (1 - δ / 8)) * M :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg δ]) hM
      _ = (p * ((1 - δ / 2) * z)) * ((1 - δ / 8) * (N : ℝ)) := by
        dsimp [M, z]
        ring
      _ ≤ p * q * C := mul_le_mul (mul_le_mul_of_nonneg_left hq hp) hc
        (mul_nonneg (by linarith) (Nat.cast_nonneg N)) (mul_nonneg hp hq₀)
  change (1 - δ) * M ≤ (1 - δ / 4) * m ∧ M / 4 ≤ m
  constructor
  · calc
      _ ≤ ((1 - δ / 4) * (1 - 5 * δ / 8)) * M :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hδ, sq_nonneg δ]) hM
      _ = (1 - δ / 4) * ((1 - 5 * δ / 8) * M) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by linarith)
  · calc
      M / 4 = (1 / 4) * M := by ring
      _ ≤ (1 - 5 * δ / 8) * M := mul_le_mul_of_nonneg_right (by linarith) hM
      _ ≤ m := hlo

/-- For a fixed eligible positive-size source set, the probability of falling
below the chosen linear lower estimate is exponential in `|S| N p²`. -/
theorem fixed_star_lower_tail {N : ℕ} (p : I) (a : Fin N) (S : Finset (Fin N))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ha : a ∉ S)
    (hsize : (S.card : ℝ) * (p : ℝ) ≤ δ)
    (hexcluded : ((S.card + 1 : ℕ) : ℝ) ≤ δ / 8 * (N : ℝ)) :
    (SimpleGraph.binomialRandom (Fin N) p).real
      {G | (outsideCount a S G : ℝ) < (1 - δ) * ((S.card : ℝ) * N * (p : ℝ)^2)} ≤
      Real.exp (-((S.card : ℝ) * (δ^2 * N * (p : ℝ)^2 / 256))) := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  let M := (S.card : ℝ) * N * (p : ℝ)^2
  let m := (p : ℝ) * (1 - (1 - (p : ℝ))^S.card) * ((N - (S.card + 1) : ℕ) : ℝ)
  let W : Finset {v : Fin N // v ∉ excluded a S} := Finset.univ
  have hWcard : W.card = N - (S.card + 1) := candidate_card a S ha
  have hcard : S.card + 1 ≤ N := by
    simpa only [Finset.card_insert_of_notMem ha, Fintype.card_fin] using
      Finset.card_le_univ (insert a S)
  obtain ⟨hlower, hmean⟩ :=
    outside_mean_lower p.property.1 p.property.2 hδ hδ₁ hsize hcard hexcluded
  change (1 - δ) * M ≤ (1 - δ / 4) * m at hlower
  change M / 4 ≤ m at hmean
  have ht := (sharedAnchor_tails p a S ha W (δ / 4) (by linarith) (by linarith)).1
  dsimp only at ht
  rw [hWcard] at ht
  have ht' : μ.real {G | (outsideCount a S G : ℝ) ≤ (1 - δ / 4) * m} ≤
      Real.exp (-((δ / 4)^2 / 4) * m) := ht
  refine ((measureReal_mono (μ := μ) ?_).trans ht').trans ?_
  · intro G hG
    exact (le_of_lt hG).trans hlower
  · apply Real.exp_le_exp.mpr
    have hs := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ (δ / 4)^2 / 4)
    dsimp [M] at hs
    nlinarith only [hs]

/-- The probability that some small source set violates shared-anchor growth
is at most one eighth. The logarithmic margin pays for all ordered tests. -/
theorem uniform_star_lower_event {N : ℕ} (hN : 3 ≤ N) (p : I) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hNp : 16 ≤ (N : ℝ) * (p : ℝ)) (hδN : 16 ≤ δ * (N : ℝ))
    (hmargin : 5 * Real.log N ≤ δ^2 * N * (p : ℝ)^2 / 256) :
    SimpleGraph.binomialRandom (Fin N) p
      {G | ∃ a : Fin N, ∃ S : Finset (Fin N), a ∉ S ∧ S.Nonempty ∧
        (S.card : ℝ) * (p : ℝ) ≤ δ ∧
        (outsideCount a S G : ℝ) < (1 - δ) * ((S.card : ℝ) * N * (p : ℝ)^2)} ≤ 1 / 8 := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  let A := δ^2 * N * (p : ℝ)^2 / 256
  let source (k : ℕ) (f : OrderedPairTest N (k + 1)) : Finset (Fin N) :=
    Finset.univ.image fun i => (f i).2
  let anchor (k : ℕ) (f : OrderedPairTest N (k + 1)) : Fin N := (f 0).1
  let good (k : ℕ) (f : OrderedPairTest N (k + 1)) : Prop :=
    (source k f).card = k + 1 ∧ anchor k f ∉ source k f ∧
      ((source k f).card : ℝ) * (p : ℝ) ≤ δ
  let bad (k : ℕ) (f : OrderedPairTest N (k + 1)) : Set (SimpleGraph (Fin N)) :=
    if good k f then
      {G | (outsideCount (anchor k f) (source k f) G : ℝ) <
        (1 - δ) * (((source k f).card : ℝ) * N * (p : ℝ)^2)}
    else ∅
  have htest (k : ℕ) (f : OrderedPairTest N (k + 1)) :
      μ.real (bad k f) ≤ 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * A)) := by
    by_cases h : good k f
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
      dsimp only [bad]
      rw [if_pos h, h.1]
      rw [h.1] at hfixed
      exact hfixed.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2))
    · simp only [bad, if_neg h, measureReal_empty]
      positivity
  refine (measure_mono ?_).trans
    (measure_ordered_pair_test_union_le_one_eighth_of_exp μ hN hmargin bad htest)
  intro G hG
  obtain ⟨a, S, ha, hS, hsize, hlow⟩ := hG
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
  have hg : good k f := by
    dsimp only [good]
    rw [hf]
    exact ⟨hk, ha, hsize⟩
  refine Set.mem_iUnion₂.mpr ⟨k, f, ?_⟩
  dsimp only [bad]
  rw [if_pos hg, hf]
  exact hlow

#print axioms fixed_star_lower_tail
#print axioms uniform_star_lower_event
#print axioms outsideCount_le_total

end Erdos559.CycleSharedAnchorUniform
