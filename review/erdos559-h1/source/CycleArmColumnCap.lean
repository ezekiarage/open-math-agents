import CycleCommonNeighborTail
import CycleDensityThreshold
import CycleLongAmbientEvent
import Mathlib.Combinatorics.SimpleGraph.Density

/-!
The binomial small-column edge cap for the penultimate arm layer.
The fixed column budget remains on the right-hand side for every tested
smaller column, so the estimate also applies to a small forward image.
-/

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical ENNReal

namespace Erdos559.CycleArmColumnCap

open CycleCommonNeighbors CycleCommonNeighborTail CycleDensity

/-- View the cross-edge count as the sum of the row degrees. -/
theorem interedges_eq_row_sum {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    ((G.interedges X Y).card : ℝ) = ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ) := by
  unfold SimpleGraph.interedges
  rw [Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · push_cast
    simp only [Finset.card_map]
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨_, _, h₁⟩ := Finset.mem_map.mp hz
    obtain ⟨_, _, h₂⟩ := Finset.mem_map.mp hz'
    exact hxy ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm)

/-- In a disjoint rectangle each possible unordered edge occurs once. -/
theorem rectangle_tail {V : Type*} [Countable V] (p : I) (X Y : Finset V)
    (hdisj : Disjoint X Y) :
    (SimpleGraph.binomialRandom V p).real
      {G | 2 * (p : ℝ) * X.card * Y.card ≤ ((G.interedges X Y).card : ℝ)} ≤
      Real.exp (-(p : ℝ) * X.card * Y.card / 4) := by
  let μ := SimpleGraph.binomialRandom V p
  let R := X ×ˢ Y
  let E (i : ↥R) : Finset (Sym2 V) := {s(i.val.1, i.val.2)}
  have hE (i : ↥R) (e : Sym2 V) (he : e ∈ E i) : ¬e.IsDiag := by
    have hm := Finset.mem_product.mp i.property
    have he' : e = s(i.val.1, i.val.2) := Finset.mem_singleton.mp he
    rw [he', Sym2.mk_isDiag_iff]
    intro h
    exact (Finset.disjoint_left.mp hdisj) hm.1 (h.symm ▸ hm.2)
  have hi : Pairwise fun i j : ↥R => Disjoint (E i) (E j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    have he : s(i.val.1, i.val.2) = s(j.val.1, j.val.2) :=
      (Finset.mem_singleton.mp hei).symm.trans (Finset.mem_singleton.mp hej)
    rcases Sym2.mk_eq_mk_iff.mp he with he | he
    · exact hij (Subtype.ext he)
    · have h := congrArg Prod.fst he
      exact (Finset.disjoint_left.mp hdisj) (Finset.mem_product.mp i.property).1
        (h.symm ▸ (Finset.mem_product.mp j.property).2)
  have hprob (i : ↥R) : μ.real (containsEdges (E i)) = (p : ℝ) := by
    rw [Measure.real, prob_containsEdges p _ (hE i)]
    simp [E]
  have hcount (G : SimpleGraph V) :
      ((Finset.univ.filter fun i : ↥R => G ∈ containsEdges (E i)).card) =
        (G.interedges X Y).card := by
    refine Finset.card_bij (fun i _ => (i : V × V)) ?_ ?_ ?_
    · intro i hi
      have hm := Finset.mem_product.mp i.property
      have ha := (Finset.mem_filter.mp hi).2
      refine (G.mem_interedges_iff).mpr ⟨hm.1, hm.2, ?_⟩
      exact G.mem_edgeSet.mp (ha _ (Finset.mem_singleton_self _))
    · intro i _ j _ h
      exact Subtype.ext h
    · intro e he
      obtain ⟨hx, hy, ha⟩ := (G.mem_interedges_iff).mp he
      let i : ↥R := ⟨e, Finset.mem_product.mpr ⟨hx, hy⟩⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro q hq
      have : q = s(e.1, e.2) := Finset.mem_singleton.mp hq
      rw [this]
      exact G.mem_edgeSet.mpr ha
  have ht := (indicator_count_tails (μ := μ) (Finset.univ : Finset ↥R)
    (fun i => containsEdges (E i)) (fun i => measurable_containsEdges (E i))
    (indep_containsEdges p E hE hi) (p : ℝ) 1 p.property.1 (by norm_num) (by norm_num)
    (fun i _ => hprob i)).2
  dsimp only at ht
  simp_rw [hcount] at ht
  have he : -(p : ℝ) * X.card * Y.card / 4 = -(1 / 4 * ((p : ℝ) * X.card * Y.card)) := by ring
  rw [he]
  simpa only [Finset.card_univ, Fintype.card_coe, Finset.card_product, Nat.cast_mul,
    one_add_one_eq_two, one_pow, mul_assoc, neg_div, neg_mul, one_mul, R] using ht

/-- The good event holds for every tested row set and every disjoint column
set of size at most the fixed budget. -/
def goodGraphs {N : ℕ} (p : I) (k B : ℕ) : Set (SimpleGraph (Fin N)) :=
  {G | ∀ X Y : Finset (Fin N), X.card = k → Y.card ≤ B → Disjoint X Y →
    (∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)) ≤ 2 * (p : ℝ) * k * B}

/-- There are at most `N^(k+B)` tests of size `k` by `B`. Smaller columns
can always be padded to size `B` inside the complement of the row set. -/
theorem uniform_failure_real {N : ℕ} (p : I) (k B : ℕ) (hspace : k + B ≤ N) :
    (SimpleGraph.binomialRandom (Fin N) p).real (goodGraphs p k B)ᶜ ≤
      (N : ℝ)^(k + B) * Real.exp (-(p : ℝ) * k * B / 4) := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  let Xs := (Finset.univ : Finset (Fin N)).powersetCard k
  let Ys := (Finset.univ : Finset (Fin N)).powersetCard B
  let Tests := ↥Xs × ↥Ys
  let Bad (t : Tests) : Set (SimpleGraph (Fin N)) :=
    if Disjoint t.1.val t.2.val then
      {G | 2 * (p : ℝ) * k * B ≤ ((G.interedges t.1.val t.2.val).card : ℝ)}
    else ∅
  have ht (t : Tests) : μ.real (Bad t) ≤ Real.exp (-(p : ℝ) * k * B / 4) := by
    by_cases hd : Disjoint t.1.val t.2.val
    · have hX := (Finset.mem_powersetCard.mp t.1.property).2
      have hY := (Finset.mem_powersetCard.mp t.2.property).2
      simpa only [Bad, if_pos hd, hX, hY] using rectangle_tail p t.1.val t.2.val hd
    · simp [Bad, hd, Real.exp_nonneg]
  have hcover : (goodGraphs p k B)ᶜ ⊆ ⋃ t, Bad t := by
    intro G hG
    by_contra htG
    apply hG
    intro X Y hX hY hd
    have hsub : Y ⊆ Finset.univ \ X := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyX => (Finset.disjoint_left.mp hd) hyX hy⟩
    have hsize : B ≤ ((Finset.univ : Finset (Fin N)) \ X).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin, hX]
      omega
    obtain ⟨Y', hYY', hY', hYcard⟩ := Finset.exists_subsuperset_card_eq hsub hY hsize
    have hd' : Disjoint X Y' :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (hY' hy)).2 hx
    let t : Tests :=
      (⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hX⟩⟩,
       ⟨Y', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hYcard⟩⟩)
    have hbad : G ∉ Bad t := fun h => htG (Set.mem_iUnion.mpr ⟨t, h⟩)
    simp only [Bad, t, if_pos hd', Set.mem_ofPred_eq, not_le] at hbad
    rw [← interedges_eq_row_sum]
    have hmono : (G.interedges X Y).card ≤ (G.interedges X Y').card :=
      Finset.card_le_card (G.interedges_mono (Finset.Subset.rfl) hYY')
    exact (by exact_mod_cast hmono :
      ((G.interedges X Y).card : ℝ) ≤ ((G.interedges X Y').card : ℝ)).trans hbad.le
  have htest_card : Fintype.card Tests ≤ N^(k+B) := by
    dsimp [Tests]
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    simp only [Xs, Ys, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.choose_le_pow N k) (Nat.choose_le_pow N B)
  calc
    _ ≤ μ.real (⋃ t, Bad t) := measureReal_mono hcover
    _ ≤ ∑ t, μ.real (Bad t) := measureReal_iUnion_fintype_le Bad
    _ ≤ ∑ _t : Tests, Real.exp (-(p : ℝ) * k * B / 4) :=
      Finset.sum_le_sum (fun t _ => ht t)
    _ = (Fintype.card Tests : ℝ) * Real.exp (-(p : ℝ) * k * B / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast htest_card) (Real.exp_nonneg _)

/-- The logarithmic margins pay for both vertex choices. -/
theorem uniform_failure_le {N : ℕ} (hN : 10 ≤ N) (p : I) (k B : ℕ)
    (hspace : k + B ≤ N) (hsize : 0 < k + B)
    (hrows : 16 * Real.log (N : ℝ) ≤ (p : ℝ) * k)
    (hcols : 16 * Real.log (N : ℝ) ≤ (p : ℝ) * B) :
    SimpleGraph.binomialRandom (Fin N) p (goodGraphs p k B)ᶜ ≤ 1 / 10 := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  have hNreal : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hszreal : (1 : ℝ) ≤ (k + B : ℕ) := by exact_mod_cast hsize
  have hmargin : 2 * (k + B : ℕ) * Real.log (N : ℝ) ≤ (p : ℝ) * k * B / 4 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hrows (Nat.cast_nonneg B),
      mul_le_mul_of_nonneg_right hcols (Nat.cast_nonneg k)]
  have he : (N : ℝ)^(k + B) * Real.exp (-(p : ℝ) * k * B / 4) ≤ 1 / 10 := by
    calc
      _ = Real.exp ((k + B : ℕ) * Real.log (N : ℝ) - (p : ℝ) * k * B / 4) := by
        have harg : -(p : ℝ) * k * B / 4 = -((p : ℝ) * k * B / 4) := by ring
        rw [harg, Real.exp_neg, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hpos]
        exact (div_eq_mul_inv _ _).symm
      _ ≤ Real.exp (-Real.log (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith only [hmargin, mul_le_mul_of_nonneg_right hszreal hlog]
      _ = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hpos]
      _ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by norm_num) hNreal
  calc
    _ = ENNReal.ofReal (μ.real (goodGraphs p k B)ᶜ) :=
      (ofReal_measureReal (μ := μ) (s := (goodGraphs p k B)ᶜ)).symm
    _ ≤ ENNReal.ofReal (1 / 10 : ℝ) := ENNReal.ofReal_le_ofReal ((uniform_failure_real p k B hspace).trans he)
    _ = _ := by
      simp only [one_div]
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num

/-- The row threshold grows only logarithmically compared with `1/p`. -/
noncomputable def rowTarget (N : ℕ) (p : I) : ℕ :=
  ⌈16 * Real.log (N : ℝ) / (p : ℝ)⌉₊

/-- A fixed fraction of the ambient neighbor scale. -/
noncomputable def columnTarget (β : ℝ) (N : ℕ) (p : I) : ℕ :=
  ⌈β * (N : ℝ) * (p : ℝ)⌉₊

/-- The same row and column margins hold eventually at every allowed edge
density, provided the chosen column scale fits in the ambient set. -/
theorem eventually_parameters (η β : ℝ) (hη : 0 < η) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, 10 ≤ N ∧ ∀ (p : I), (N : ℝ)^(-1 / 2 + η) ≤ (p : ℝ) →
      β * (p : ℝ) ≤ 1 / 4 →
      0 < rowTarget N p ∧ rowTarget N p + columnTarget β N p ≤ N ∧
      16 * Real.log (N : ℝ) ≤ (p : ℝ) * rowTarget N p ∧
      16 * Real.log (N : ℝ) ≤ (p : ℝ) * columnTarget β N p := by
  have h64 := eventually_counting_log_threshold 1 η 64 (by norm_num) hη
  have h16 := eventually_counting_log_threshold 1 η (16 / β) (by norm_num) hη
  filter_upwards [h64, h16, eventually_ge_atTop (10 : ℕ)] with N hrow hcol hN
  refine ⟨hN, ?_⟩
  intro p hpow hfit
  have hNreal : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpos : (0 : ℝ) < p := (Real.rpow_pos_of_pos hNpos _).trans_le hpow
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hp₁ : (p : ℝ) ≤ 1 := p.property.2
  have hra : 64 * Real.log (N : ℝ) ≤ (N : ℝ) * (p : ℝ) * p :=
    hrow p ((N : ℝ) * (p : ℝ)) hpow (by rw [one_mul])
  have hca : (16 / β) * Real.log (N : ℝ) ≤ (N : ℝ) * (p : ℝ) * p :=
    hcol p ((N : ℝ) * (p : ℝ)) hpow (by rw [one_mul])
  have hrs : 16 * Real.log (N : ℝ) / (p : ℝ) ≤ (N : ℝ) / 4 := by
    rw [div_le_iff₀ hpos]
    have hb : (N : ℝ) * (p : ℝ) * p ≤ (N : ℝ) * (p : ℝ) :=
      mul_le_of_le_one_right (by positivity) hp₁
    linarith only [hra, hb,
      show (N : ℝ) / 4 * (p : ℝ) = (N : ℝ) * (p : ℝ) / 4 by ring]
  have hcs : β * (N : ℝ) * (p : ℝ) ≤ (N : ℝ) / 4 := by
    calc
      _ = (N : ℝ) * (β * (p : ℝ)) := by ring
      _ ≤ (N : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hfit hNpos.le
      _ = _ := by ring
  have hrup : (rowTarget N p : ℝ) ≤ (N : ℝ) / 4 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hrs])
  have hcup : (columnTarget β N p : ℝ) ≤ (N : ℝ) / 4 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hcs])
  have hrs' : 16 * Real.log (N : ℝ) ≤ (p : ℝ) * rowTarget N p := by
    rw [mul_comm (p : ℝ)]
    exact (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hcs' : 16 * Real.log (N : ℝ) ≤ (p : ℝ) * columnTarget β N p := by
    have hβca := mul_le_mul_of_nonneg_left hca hβ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hβ.ne'] at hβca
    have hceil := mul_le_mul_of_nonneg_left (Nat.le_ceil (β * (N : ℝ) * (p : ℝ))) hpos.le
    exact hβca.trans ((by ring :
      β * ((N : ℝ) * (p : ℝ) * p) = (p : ℝ) * (β * (N : ℝ) * p)) ▸ hceil)
  refine ⟨?_, ?_, hrs', hcs'⟩
  · by_contra! hz
    have hrzero : rowTarget N p = 0 := Nat.eq_zero_of_le_zero hz
    rw [hrzero, Nat.cast_zero, mul_zero] at hrs'
    linarith
  · exact_mod_cast (show (rowTarget N p : ℝ) + (columnTarget β N p : ℝ) ≤ N by linarith)

theorem eventually_uniform_failure_le (η β : ℝ) (hη : 0 < η) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : I), (N : ℝ)^(-1 / 2 + η) ≤ (p : ℝ) → β * (p : ℝ) ≤ 1 / 4 →
      SimpleGraph.binomialRandom (Fin N) p (goodGraphs p (rowTarget N p) (columnTarget β N p))ᶜ ≤ 1 / 10 := by
  filter_upwards [eventually_parameters η β hη hβ] with N h
  intro p hpow hfit
  obtain ⟨hpos, hspace, hrows, hcols⟩ := h.2 p hpow hfit
  exact uniform_failure_le h.1 p _ _ hspace (by omega) hrows hcols

/-- The long-cycle event has both common-neighbor bounds and the fixed
small-column cap. -/
def longGood {N : ℕ} (p : I) (δ β : ℝ) : Set (SimpleGraph (Fin N)) :=
  CycleLongAmbientEvent.jointGood p δ ∩ goodGraphs p (rowTarget N p) (columnTarget β N p)

/-- The simultaneous ambient event uses just one eighth of the probability
budget. The three properties need no independence from one another. -/
theorem eventually_long_failure_le (η δ β : ℝ) (hη : 0 < η) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : I), (N : ℝ)^(-1 / 2 + η) ≤ (p : ℝ) → β * (p : ℝ) ≤ 1 / 4 →
      SimpleGraph.binomialRandom (Fin N) p (longGood p δ β)ᶜ ≤ 1 / 8 := by
  filter_upwards [CycleLongAmbientEvent.eventually_joint_failure_le η δ hη hδ hδ₁,
    eventually_uniform_failure_le η β hη hβ] with N hpair hcap
  intro p hpow hfit
  rw [longGood, Set.compl_inter]
  calc
    _ ≤ SimpleGraph.binomialRandom (Fin N) p (CycleLongAmbientEvent.jointGood p δ)ᶜ +
        SimpleGraph.binomialRandom (Fin N) p (goodGraphs p (rowTarget N p) (columnTarget β N p))ᶜ :=
      measure_union_le _ _
    _ ≤ 1 / 40 + 1 / 10 := add_le_add (hpair p hpow) (hcap p hpow hfit)
    _ = _ := by
      simp only [one_div]
      have h40 : (40 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      have h10 : (10 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      have h8 : (8 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h40, h10⟩) h8).mp
      rw [ENNReal.toReal_add h40 h10]
      norm_num

/-- Densities outside the feasible column budget may use the whole sample
space. No original list profile can occur there when `β ≤ α / 4`. -/
noncomputable def longProfileGood {N : ℕ} (p : I) (δ β : ℝ) : Set (SimpleGraph (Fin N)) :=
  if β * (p : ℝ) ≤ 1 / 4 then longGood p δ β else Set.univ

theorem column_fits_of_list {N : ℕ} (hN : 0 < N) (p : I) {α β : ℝ} (hβα : β ≤ α / 4)
    {S : Finset (Fin N)} (hS : ⌈α * (N : ℝ) * (p : ℝ)⌉₊ ≤ S.card) :
    β * (p : ℝ) ≤ 1 / 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hS' : (⌈α * (N : ℝ) * (p : ℝ)⌉₊ : ℝ) ≤ N := by
    exact_mod_cast (hS.trans (by simpa using Finset.card_le_univ S))
  have hsize := (Nat.le_ceil (α * (N : ℝ) * (p : ℝ))).trans hS'
  have hαp : α * (p : ℝ) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hNpos).mp
    calc
      _ = α * (N : ℝ) * (p : ℝ) := by ring
      _ ≤ _ := by simpa only [mul_one] using hsize
  calc
    _ ≤ (α / 4) * (p : ℝ) := mul_le_mul_of_nonneg_right hβα p.property.1
    _ = (α * (p : ℝ)) / 4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hαp (by norm_num)

theorem longGood_of_profile {N : ℕ} (hN : 0 < N) (p : I) {δ α β : ℝ} (hβα : β ≤ α / 4)
    {S : Finset (Fin N)} (hS : ⌈α * (N : ℝ) * (p : ℝ)⌉₊ ≤ S.card)
    {A : SimpleGraph (Fin N)} (hA : A ∈ longProfileGood p δ β) : A ∈ longGood p δ β := by
  simpa only [longProfileGood, if_pos (column_fits_of_list hN p hβα hS)] using hA

/-- The profile event has the required failure bound uniformly at every
density, including densities where the original profile is vacuous. -/
theorem eventually_long_profile_failure_le (η δ β : ℝ) (hη : 0 < η) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : I), (N : ℝ)^(-1 / 2 + η) ≤ (p : ℝ) →
      SimpleGraph.binomialRandom (Fin N) p (longProfileGood p δ β)ᶜ ≤ 1 / 8 := by
  filter_upwards [eventually_long_failure_le η δ β hη hδ hδ₁ hβ] with N hgood
  intro p hpow
  by_cases hfit : β * (p : ℝ) ≤ 1 / 4
  · simpa only [longProfileGood, if_pos hfit] using hgood p hpow hfit
  · rw [longProfileGood, if_neg hfit]
    simp

#print axioms interedges_eq_row_sum
#print axioms rectangle_tail
#print axioms uniform_failure_real
#print axioms uniform_failure_le
#print axioms eventually_parameters
#print axioms eventually_uniform_failure_le
#print axioms eventually_long_failure_le
#print axioms column_fits_of_list
#print axioms longGood_of_profile
#print axioms eventually_long_profile_failure_le

end Erdos559.CycleArmColumnCap
