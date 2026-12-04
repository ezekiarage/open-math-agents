import CycleCommonNeighbors
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two-sided Chernoff concentration for the common-neighbor union outside the
anchor sets, for a fixed family in Conlon–Nenadov–Trujić Lemma 3.1.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical

namespace Erdos559.CycleCommonNeighborTail

open Erdos559.CycleCommonNeighbors

private theorem indicator_mgf_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A μ)
    (q t : ℝ) (hq : 0 ≤ q) (ht : |t| ≤ 1) (hprob : ∀ i ∈ S, μ.real (A i) = q) :
    let X : Ω → ℝ := ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ))
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      mgf X μ t ≤ Real.exp ((t + t^2) * (q * (S.card : ℝ))) := by
  let X (i : ι) := (A i).indicator (fun _ => (1 : ℝ))
  have hmeas (i : ι) : Measurable (X i) := measurable_const.indicator (hA i)
  have heq (i : ι) :
      (fun ω => Real.exp (t * X i ω)) =
        fun ω => 1 + (A i).indicator (fun _ => Real.exp t - 1) ω := by
    funext ω
    by_cases h : ω ∈ A i <;> simp [X, h]
  have hInt (i : ι) : Integrable (fun ω => Real.exp (t * X i ω)) μ := by
    rw [heq]
    exact (integrable_const 1).add ((integrable_const _).indicator (hA i))
  have hi : iIndepFun X μ := hind.iIndepFun_indicator
  change Integrable (fun ω => Real.exp (t * (∑ i ∈ S, X i) ω)) μ ∧
    mgf (∑ i ∈ S, X i) μ t ≤ _
  refine ⟨hi.integrable_exp_mul_sum hmeas (fun i _ => hInt i), ?_⟩
  have hrem : Real.exp t - 1 ≤ t + t^2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2]
  have hsingle (i : ι) (hiS : i ∈ S) :
      mgf (X i) μ t ≤ Real.exp ((t + t^2) * q) := by
    rw [mgf, heq, integral_add (integrable_const 1)
      ((integrable_const _).indicator (hA i)), integral_const,
      integral_indicator_const _ (hA i), hprob i hiS]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left hrem hq]
  rw [hi.mgf_sum (t := t) hmeas]
  calc
    _ ≤ ∏ i ∈ S, Real.exp ((t + t^2) * q) :=
      Finset.prod_le_prod (fun _ _ => mgf_nonneg) hsingle
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Two-sided relative Chernoff bounds for a finite sum of independent indicators. -/
theorem indicator_count_tails {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A μ)
    (q γ : ℝ) (hq : 0 ≤ q) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hprob : ∀ i ∈ S, μ.real (A i) = q) :
    let m := q * (S.card : ℝ)
    let X : Ω → ℝ := fun ω => ((S.filter fun i => ω ∈ A i).card : ℝ)
    μ.real {ω | X ω ≤ (1 - γ) * m} ≤ Real.exp (-(γ^2 / 4) * m) ∧
      μ.real {ω | (1 + γ) * m ≤ X ω} ≤ Real.exp (-(γ^2 / 4) * m) := by
  let m := q * (S.card : ℝ)
  let X : Ω → ℝ := ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ))
  have hcount_eq (ω : Ω) : X ω = ((S.filter fun i => ω ∈ A i).card : ℝ) := by
    simp only [X, Finset.sum_apply, Set.indicator_apply]
    rw [← Finset.sum_filter]
    simp
  change μ.real {ω | ((S.filter fun i => ω ∈ A i).card : ℝ) ≤ (1 - γ) * m} ≤ _ ∧
    μ.real {ω | (1 + γ) * m ≤ ((S.filter fun i => ω ∈ A i).card : ℝ)} ≤ _
  simp_rw [← hcount_eq]
  have hsmall : |γ / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨hIntLower, hMgfLower⟩ := indicator_mgf_bound S A hA hind q (-(γ / 2)) hq
    (by simpa only [abs_neg] using hsmall) hprob
  obtain ⟨hIntUpper, hMgfUpper⟩ := indicator_mgf_bound S A hA hind q (γ / 2) hq hsmall hprob
  constructor
  · have hb := measure_le_le_exp_mul_mgf (X := X) ((1 - γ) * m)
      (show -(γ / 2) ≤ 0 by linarith) hIntLower
    calc
      _ ≤ _ := hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hMgfLower (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [m]; ring
  · have hb := measure_ge_le_exp_mul_mgf (X := X) ((1 + γ) * m)
      (show 0 ≤ γ / 2 by positivity) hIntUpper
    calc
      _ ≤ _ := hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hMgfUpper (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [m]; ring

private noncomputable def commonNeighborCount {V ι : Type*} [Fintype ι]
    (anchors : ι → Finset V)
    (S : Finset {v : V // v ∉ (Finset.univ : Finset ι).biUnion anchors})
    (G : SimpleGraph V) : ℕ :=
  (S.filter fun w => ∃ i, ∀ a ∈ anchors i, G.Adj a w.val).card

/-- For a fixed disjoint family of anchor sets, the count among any prescribed set
of outside candidates has upper and lower tails at the exact independent-trials mean. -/
theorem commonNeighbor_union_tails {V ι : Type*} [Countable V] [Fintype ι]
    (p : I) (anchors : ι → Finset V)
    (hdisj : Pairwise fun i j => Disjoint (anchors i) (anchors j))
    (S : Finset {v : V // v ∉ (Finset.univ : Finset ι).biUnion anchors})
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let μ := SimpleGraph.binomialRandom V p
    let m := (1 - ∏ i, (1 - (p : ℝ) ^ (anchors i).card)) * (S.card : ℝ)
    let X := fun G : SimpleGraph V => (commonNeighborCount anchors S G : ℝ)
    μ.real {G | X G ≤ (1 - γ) * m} ≤ Real.exp (-(γ^2 / 4) * m) ∧
      μ.real {G | (1 + γ) * m ≤ X G} ≤ Real.exp (-(γ^2 / 4) * m) := by
  let μ := SimpleGraph.binomialRandom V p
  let q := 1 - ∏ i, (1 - (p : ℝ) ^ (anchors i).card)
  let A (w : {v : V // v ∉ (Finset.univ : Finset ι).biUnion anchors}) : Set (SimpleGraph V) :=
    ⋃ i, commonNeighbor (anchors i) w.val
  have hq : 0 ≤ q := by
    apply sub_nonneg.mpr
    apply Finset.prod_le_one
    · intro i _
      exact sub_nonneg.mpr (pow_le_one₀ p.property.1 p.property.2)
    · intro i _
      exact sub_le_self _ (pow_nonneg p.property.1 _)
  have hind : iIndepSet A μ := by
    simpa [A] using indep_commonNeighbor_union p (Finset.univ : Finset ι) anchors
  have hA (w : {v : V // v ∉ (Finset.univ : Finset ι).biUnion anchors}) : MeasurableSet (A w) :=
    MeasurableSet.iUnion fun i => measurable_commonNeighbor (anchors i) w.val
  have hprob (w : {v : V // v ∉ (Finset.univ : Finset ι).biUnion anchors}) : μ.real (A w) = q := by
    have houtside (i : ι) : w.val ∉ anchors i := fun hi =>
      w.property (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simpa [μ, A, q] using
      prob_commonNeighbor_union_real p Finset.univ anchors houtside hdisj
  simpa [μ, A, q, commonNeighbor, commonNeighborCount] using
    indicator_count_tails S A hA hind q γ hq hγ hγ₁ (fun w _ => hprob w)

/-- If each anchor set has the same size, compare the exact activation
probability with the first-order term used in CNT Lemma 3.1. -/
theorem activation_sandwich (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (k : ℕ) :
    (k : ℝ) * x - ((k : ℝ) * x)^2 / 2 ≤ 1 - (1 - x)^k ∧
      1 - (1 - x)^k ≤ (k : ℝ) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := (k : ℝ) * x
    let q := 1 - (1 - x)^k
    have hq₀ : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hx₁) (sub_le_self _ hx₀))
    have hlo : a - a^2 / 2 ≤ q := ih.1
    have hhi : q ≤ a := ih.2
    have hnext : 1 - (1 - x)^(k + 1) = q + x - x * q := by
      dsimp [q]
      rw [pow_succ]
      ring
    rw [hnext, Nat.cast_succ, show ((k : ℝ) + 1) * x = a + x by dsimp [a]; ring]
    constructor
    · nlinarith only [hlo, mul_le_mul_of_nonneg_left hhi hx₀, sq_nonneg x]
    · nlinarith only [hhi, mul_nonneg hx₀ hq₀]

noncomputable def anchorUnion {V ι : Type*} [Fintype ι]
    (anchors : ι → Finset V) : Finset V :=
  Finset.univ.biUnion anchors

theorem card_anchorUnion {V ι : Type*} [Fintype ι] (anchors : ι → Finset V) (d : ℕ)
    (hsize : ∀ i, (anchors i).card = d) (hdis : Pairwise fun i j => Disjoint (anchors i) (anchors j)) :
    (anchorUnion anchors).card = Fintype.card ι * d := by
  rw [anchorUnion, Finset.card_biUnion (fun _ _ _ _ hij => hdis hij)]
  simp [hsize]

noncomputable def outsideCandidates {V ι : Type*} [Fintype V] [Fintype ι]
    (anchors : ι → Finset V) : Finset {v : V // v ∉ anchorUnion anchors} :=
  Finset.univ

theorem card_outsideCandidates {V ι : Type*} [Fintype V] [Fintype ι]
    (anchors : ι → Finset V) :
    (outsideCandidates anchors).card = Fintype.card V - (anchorUnion anchors).card := by
  rw [outsideCandidates, Finset.card_univ, Fintype.card_subtype_compl
    (fun v => v ∈ anchorUnion anchors), Fintype.card_coe]

/-- The number of vertices outside the anchor union that are common neighbors
of at least one of the anchor sets. -/
noncomputable def outsideCommonNeighborCount {V ι : Type*} [Fintype V] [Fintype ι]
    (anchors : ι → Finset V) (G : SimpleGraph V) : ℕ :=
  commonNeighborCount anchors (outsideCandidates anchors) G

set_option maxHeartbeats 1200000 in
/-- Uniform failure bound at one fixed family size. The graph count excludes
the anchor union, and the bound sums over all ordered families of `r` sets of size `d`. -/
theorem commonNeighbor_union_uniform_at_size (N r d : ℕ) (p : I)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let μ := SimpleGraph.binomialRandom (Fin N) p
    let m := (1 - (1 - (p : ℝ)^d)^r) * ((N - r*d : ℕ) : ℝ)
    μ.real {G | ∃ anchors : Fin r → Finset (Fin N),
      (∀ i, (anchors i).card = d) ∧ (Pairwise fun i j => Disjoint (anchors i) (anchors j)) ∧
        ((outsideCommonNeighborCount anchors G : ℝ) ≤ (1 - γ) * m ∨
          (1 + γ) * m ≤ (outsideCommonNeighborCount anchors G : ℝ))} ≤
      2 * (N.choose d : ℝ)^r * Real.exp (-(γ^2 / 4) * m) := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  let m := (1 - (1 - (p : ℝ)^d)^r) * ((N - r*d : ℕ) : ℝ)
  let Families := Fin r → ↥((Finset.univ : Finset (Fin N)).powersetCard d)
  let A (f : Families) (i : Fin r) : Finset (Fin N) := (f i).val
  let bad (f : Families) : Set (SimpleGraph (Fin N)) :=
    {G | (Pairwise fun i j => Disjoint (A f i) (A f j)) ∧
        ((outsideCommonNeighborCount (A f) G : ℝ) ≤ (1 - γ) * m ∨
          (1 + γ) * m ≤ (outsideCommonNeighborCount (A f) G : ℝ))}
  have hsize (f : Families) (i : Fin r) : (A f i).card = d :=
    (Finset.mem_powersetCard.mp (f i).property).2
  have hevents :
      {G | ∃ anchors : Fin r → Finset (Fin N),
        (∀ i, (anchors i).card = d) ∧ (Pairwise fun i j => Disjoint (anchors i) (anchors j)) ∧
          ((outsideCommonNeighborCount anchors G : ℝ) ≤ (1 - γ) * m ∨
            (1 + γ) * m ≤ (outsideCommonNeighborCount anchors G : ℝ))} = ⋃ f, bad f := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, bad]
    constructor
    · rintro ⟨anchors, hd, hdis, hbad⟩
      exact ⟨fun i => ⟨anchors i, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hd i⟩⟩,
        hdis, hbad⟩
    · rintro ⟨f, hdis, hbad⟩
      exact ⟨A f, hsize f, hdis, hbad⟩
  have htail (f : Families) : μ.real (bad f) ≤ 2 * Real.exp (-(γ^2 / 4) * m) := by
    by_cases hdis : Pairwise fun i j => Disjoint (A f i) (A f j)
    · let S := outsideCandidates (A f)
      have hB : (anchorUnion (A f)).card = r*d := by
        simpa using card_anchorUnion (A f) d (hsize f) hdis
      have hS : (S.card : ℝ) = ((N - r*d : ℕ) : ℝ) := by
        change (((outsideCandidates (A f)).card : ℕ) : ℝ) = _
        rw [card_outsideCandidates, hB, Fintype.card_fin]
      have hq : (1 - ∏ i : Fin r, (1 - (p : ℝ)^(A f i).card)) = 1 - (1 - (p : ℝ)^d)^r := by
        simp [hsize]
      let Q := 1 - ∏ i : Fin r, (1 - (p : ℝ)^(A f i).card)
      have hm : Q * (S.card : ℝ) = m := by
        dsimp only [Q, m]
        rw [hq, hS]
      obtain ⟨hl, hu⟩ := commonNeighbor_union_tails p (A f) hdis S γ hγ hγ₁
      change μ.real {G | (outsideCommonNeighborCount (A f) G : ℝ) ≤
          (1 - γ) * (Q * (S.card : ℝ))} ≤ Real.exp (-(γ^2 / 4) * (Q * (S.card : ℝ))) at hl
      change μ.real {G | (1 + γ) * (Q * (S.card : ℝ)) ≤
          (outsideCommonNeighborCount (A f) G : ℝ)} ≤
        Real.exp (-(γ^2 / 4) * (Q * (S.card : ℝ))) at hu
      rw [hm] at hl hu
      simp only [bad, hdis, true_and, Set.ofPred_or]
      exact (measureReal_union_le _ _).trans (by linarith)
    · simp [bad, hdis, Real.exp_nonneg]
  have hcard : Fintype.card Families = (N.choose d)^r := by
    dsimp [Families]
    rw [Fintype.card_fun, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
    simp
  change μ.real _ ≤ _
  rw [hevents]
  calc
    _ ≤ ∑ f, μ.real (bad f) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _f : Families, 2 * Real.exp (-(γ^2 / 4) * m) :=
      Finset.sum_le_sum (fun f _ => htail f)
    _ = _ := by
      change (∑ _f : Families, 2 * Real.exp (-(γ^2 / 4) * m)) =
        2 * (N.choose d : ℝ)^r * Real.exp (-(γ^2 / 4) * m)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard, Nat.cast_pow]
      ring

set_option maxHeartbeats 1500000 in
/-- Including the anchor union adds at most the number of anchor vertices to
the outside count. -/
theorem compare_outside_total {V ι : Type*} [Fintype V] [Fintype ι]
    (anchors : ι → Finset V) (G : SimpleGraph V) (d : ℕ)
    (hsize : ∀ i, (anchors i).card = d) (hdis : Pairwise fun i j => Disjoint (anchors i) (anchors j)) :
    let T := Finset.univ.filter fun w : V => ∃ i, ∀ a ∈ anchors i, G.Adj a w
    outsideCommonNeighborCount anchors G ≤ T.card ∧
      T.card ≤ outsideCommonNeighborCount anchors G + Fintype.card ι * d := by
  let T := Finset.univ.filter fun w : V => ∃ i, ∀ a ∈ anchors i, G.Adj a w
  let B := anchorUnion anchors
  let C := (outsideCandidates anchors).filter (fun w => ∃ i, ∀ a ∈ anchors i, G.Adj a w.val)
  have hc (w : {v : V // v ∉ B}) : w ∈ C ↔ ∃ i, ∀ a ∈ anchors i, G.Adj a w.val := by
    simp only [C, outsideCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcount : outsideCommonNeighborCount anchors G = C.card := by
    unfold outsideCommonNeighborCount commonNeighborCount
    dsimp only [C]
    apply congrArg (fun s : Finset {v : V // v ∉ B} => s.card)
    exact Finset.filter_congr_decidable _ _ _
  have heq : outsideCommonNeighborCount anchors G = (T \ B).card := by
    rw [hcount]
    refine Finset.card_bij (s := C) (t := T \ B) (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_sdiff]
      refine ⟨?_, w.property⟩
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using (hc w).mp hw
    · intro w₁ _ w₂ _ he
      exact Subtype.ext he
    · intro w hw
      obtain ⟨hwT, hwB⟩ := Finset.mem_sdiff.mp hw
      refine ⟨⟨w, hwB⟩, (hc ⟨w, hwB⟩).mpr ?_, rfl⟩
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hwT
  change outsideCommonNeighborCount anchors G ≤ T.card ∧ T.card ≤ _
  rw [heq]
  refine ⟨Finset.card_le_card Finset.sdiff_subset, ?_⟩
  have h := Finset.card_le_card_sdiff_add_card (s := T) (t := B)
  rwa [show B.card = Fintype.card ι * d from card_anchorUnion anchors d hsize hdis] at h

set_option maxHeartbeats 600000 in
/-- Translate bounds around the exact outside mean into the interval used by
CNT Lemma 3.1, allowing for the possible contribution of the anchor vertices. -/
theorem mean_window (N r d : ℕ) {x δ : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hrx : (r : ℝ) * x ≤ δ) (hN : (d : ℝ) ≤ (δ / 8) * ((N : ℝ) * x)) (hcard : r*d ≤ N) :
    let M := (r : ℝ) * (N : ℝ) * x
    let m := (1 - (1 - x)^r) * ((N - r*d : ℕ) : ℝ)
    (1 - δ) * M ≤ (1 - δ/4) * m ∧
      (1 + δ/4) * m + ((r*d : ℕ) : ℝ) ≤ (1 + δ) * M ∧ M/4 ≤ m := by
  let z := (r : ℝ) * x
  let M := z * (N : ℝ)
  let q := 1 - (1 - x)^r
  let o := ((N - r*d : ℕ) : ℝ)
  let m := q * o
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hM : 0 ≤ M := mul_nonneg hz (Nat.cast_nonneg N)
  have hz₁ : z ≤ 1 := hrx.trans hδ₁
  have hNo : 0 ≤ o := Nat.cast_nonneg _
  have hCast : o = (N : ℝ) - ((r*d : ℕ) : ℝ) := Nat.cast_sub hcard
  have ha : ((r*d : ℕ) : ℝ) ≤ (δ / 8) * M := by
    rw [Nat.cast_mul]
    dsimp [M, z]
    nlinarith only [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg r)]
  have ho : (1 - δ/8) * (N : ℝ) ≤ o := by
    rw [hCast]
    have hMN : M ≤ (N : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg N) hz₁
    have ha' := ha.trans (mul_le_mul_of_nonneg_left hMN (by positivity : 0 ≤ δ/8))
    linarith
  have ho' : o ≤ (N : ℝ) := by rw [hCast]; exact sub_le_self _ (Nat.cast_nonneg _)
  have hs := activation_sandwich x hx₀ hx₁ r
  have hq : (1 - δ/2) * z ≤ q := by
    refine le_trans ?_ hs.1
    change (1 - δ/2) * z ≤ z - z^2 / 2
    nlinarith only [mul_le_mul_of_nonneg_right hrx hz]
  have hq' : q ≤ z := hs.2
  have hq₀ : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hx₁) (sub_le_self _ hx₀))
  have hmlo : (1 - 5*δ/8) * M ≤ m := by
    calc
      _ ≤ ((1 - δ/2)*(1 - δ/8)) * M :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg δ]) hM
      _ = ((1 - δ/2)*z) * ((1 - δ/8)*(N : ℝ)) := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul hq ho
        (mul_nonneg (by linarith) (Nat.cast_nonneg N)) hq₀
  have hmhi : m ≤ M := mul_le_mul hq' ho' hNo hz
  have hmain : (1 - δ) * M ≤ (1 - δ/4) * m := by
    calc
      _ ≤ ((1 - δ/4)*(1 - 5*δ/8)) * M :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg δ, hδ₀]) hM
      _ = (1 - δ/4) * ((1 - 5*δ/8) * M) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmlo (by linarith)
  have hu : (1 + δ/4) * m + ((r*d : ℕ) : ℝ) ≤ (1 + δ) * M := by
    calc
      _ ≤ (1 + δ/4) * M + (δ/8) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hmhi (by positivity)) ha
      _ ≤ _ := by nlinarith only [mul_nonneg hδ₀ hM]
  have hquarter : M/4 ≤ m := by
    calc
      _ = (1/4) * M := by ring
      _ ≤ (1 - 5*δ/8) * M := mul_le_mul_of_nonneg_right (by linarith) hM
      _ ≤ _ := hmlo
  have hmain_eq : (r : ℝ) * (N : ℝ) * x = M := by dsimp [M, z]; ring
  simpa only [hmain_eq] using And.intro hmain (And.intro hu hquarter)

#print axioms indicator_count_tails
#print axioms commonNeighbor_union_tails
#print axioms activation_sandwich
#print axioms commonNeighbor_union_uniform_at_size
#print axioms compare_outside_total
#print axioms mean_window

end Erdos559.CycleCommonNeighborTail
