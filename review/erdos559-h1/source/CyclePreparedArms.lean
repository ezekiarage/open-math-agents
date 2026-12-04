import CycleArmCleaning
import CycleArmStarGrowth
import CycleAmbientBounds
import CycleDensityThreshold

/-!
Prepare the reserved arms in the long-cycle case of Conlon–Nenadov–Trujić,
Lemma 4.2 (https://arxiv.org/html/2110.01897v2#S4). Backwards cleaning
gives a minimum degree between the reserved lists. Shared-anchor growth
gets to a sample large enough for a fixed column budget. That budget
then forces enough reachable vertices for the final regularity step.
-/

open Filter unitInterval
open scoped BigOperators Classical

namespace Erdos559.CyclePreparedArms

open CycleArmCleaning CycleArmReachability CycleArmStarGrowth
open CycleAmbientBounds CycleCommonNeighborFullUniform CycleFirstFreeBuckets
open CycleRegularSlicing CycleSharedAnchorUniform

variable {V : Type*}

/-- Good roots in the first reserved layer, and reachable endpoints in the
last layer, with the corresponding injective paths. -/
structure PreparedArm (G : SimpleGraph V) (ε : ℝ) {n : ℕ}
    (T : Fin (n + 1) → Finset V) where
  roots : Finset V
  rootSubset : roots ⊆ T 0
  rootSize : (1 - ε) * ((T 0).card : ℝ) ≤ (roots.card : ℝ)
  endpoints : V → Finset V
  endpointSubset : ∀ x ∈ roots, endpoints x ⊆ T (Fin.last n)
  endpointSize : ∀ x ∈ roots,
    (1 - 2 * ε) * ((T (Fin.last n)).card : ℝ) ≤ ((endpoints x).card : ℝ)
  path : ∀ x ∈ roots, ∀ y ∈ endpoints x, ∃ f : Fin (n + 1) ↪ V,
    f 0 = x ∧ f (Fin.last n) = y ∧
      (∀ i, f i ∈ T i) ∧ ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)

private noncomputable def extend {n : ℕ} (T : Fin n → Finset V) (j : ℕ) : Finset V :=
  if h : j < n then T ⟨j, h⟩ else ∅

private theorem extend_val {n : ℕ} (T : Fin n → Finset V) (i : Fin n) :
    extend T i.val = T i := by
  simp [extend, i.isLt]

/-- A fixed upper budget on the columns forces many reached columns if every
row has enough neighbors. -/
private theorem forward_threshold_of_column_cap (A G : SimpleGraph V) (hGA : G ≤ A)
    (X Y : Finset V) (hX : X.Nonempty) {degree bound threshold budget : ℝ}
    (hmin : ∀ x ∈ X, degree ≤ ((Y.filter (G.Adj x)).card : ℝ))
    (hbudget : threshold ≤ budget) (hstrict : bound < degree)
    (hcap : ∀ Z : Finset V, Z ⊆ Y → (Z.card : ℝ) ≤ budget →
      (∑ x ∈ X, ((Z.filter (A.Adj x)).card : ℝ)) ≤ (X.card : ℝ) * bound) :
    threshold ≤ ((forward G X Y).card : ℝ) := by
  let Z := forward G X Y
  change threshold ≤ (Z.card : ℝ)
  by_contra! hsmall
  have hedge (x : V) (hx : x ∈ X) :
      degree ≤ ((Z.filter (A.Adj x)).card : ℝ) := by
    refine (hmin x hx).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro y hy
    obtain ⟨hyY, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr
      ⟨(mem_forward G X Y y).mpr ⟨hyY, x, hx, hxy⟩, hGA hxy⟩
  have hlo : (X.card : ℝ) * degree ≤ ∑ x ∈ X, ((Z.filter (A.Adj x)).card : ℝ) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun x hx => hedge x hx)
  have hhi := hcap Z (fun z hz => ((mem_forward G X Y z).mp hz).1) (hsmall.le.trans hbudget)
  have hstrict' := mul_lt_mul_of_pos_left hstrict
    (show 0 < (X.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hX)
  exact (not_lt_of_ge (hlo.trans hhi)) hstrict'

/-- The first `k` edges grow to a large sample using shared-anchor bounds.
The next edge clears the regularity size threshold by the column budget.
The final edge reaches nearly all of the terminal layer. -/
theorem prepare_arm {N k m factor bigCut : ℕ} (p : I)
    (A G : SimpleGraph (Fin N)) (hGA : G ≤ A) {ε γ δ budget C : ℝ}
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hεγ : 2 * ε < γ - ε)
    (hp : 0 < (p : ℝ)) (hδ : 0 ≤ δ)
    (T : Fin (k + 2 + 1) → Finset (Fin N)) (anchor : Fin (k + 2 + 1) → Fin N)
    (hm : 0 < m) (hsize : ∀ i, (T i).card = m)
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (hanchor : ∀ i, ∀ v ∈ T i, G.Adj (anchor i) v)
    (houtside : ∀ i : Fin (k + 2), anchor i.succ ∉ T i.castSucc)
    (hreg : ∀ i : Fin (k + 2),
      γ * p ≤ (G.edgeDensity (T i.castSucc) (T i.succ) : ℝ) ∧
        SparseRegular G ε p (T i.castSucc) (T i.succ))
    (hGood : A ∈ goodGraphs p δ)
    (hStar : ∀ (a : Fin N) (S : Finset (Fin N)), a ∉ S → S.Nonempty →
      (S.card : ℝ) * (p : ℝ) ≤ δ →
      (1 - δ) * ((S.card : ℝ) * N * (p : ℝ)^2) ≤ (outsideCount a S A : ℝ))
    (hfactor : 1 ≤ factor) (hbigPos : 0 < bigCut) (hbigPower : bigCut ≤ factor ^ k)
    (hsmallJump : bigCut ≤ factor * max 1 ⌊δ / (p : ℝ)⌋₊)
    (hgain : (factor : ℝ) ≤
      (γ - ε) * (p : ℝ) * ((1 - ε) * m) - 2 * δ * ((N : ℝ) * (p : ℝ)^2))
    (hbudget : 2 * ε * (m : ℝ) ≤ budget)
    (hbudgetStrict : C * budget < (γ - ε) * ((1 - ε) * m))
    (hcolumn : ∀ (X Y : Finset (Fin N)), X.card = bigCut → Disjoint X Y → (Y.card : ℝ) ≤ budget →
      (∑ x ∈ X, ((Y.filter (A.Adj x)).card : ℝ)) ≤ C * p * X.card * budget) :
    Nonempty (PreparedArm G ε T) := by
  have hnonempty (i : Fin (k + 2 + 1)) : (T i).Nonempty :=
    Finset.card_pos.mp (by simpa only [hsize i] using hm)
  obtain ⟨U, hUlast, hU, hUdeg⟩ := clean_arm_backwards G hε hεhalf T hnonempty hreg
  let E := extend U
  have hE (i : Fin (k + 2 + 1)) : E i.val = U i := extend_val U i
  have hE0 : E 0 = U 0 := hE 0
  have hEend : E (k + 2) = T (Fin.last (k + 2)) := (hE (Fin.last (k + 2))).trans hUlast
  let degree := (γ - ε) * (p : ℝ) * ((1 - ε) * (m : ℝ))
  have hcoef : 0 ≤ (γ - ε) * (p : ℝ) := mul_nonneg (by linarith) hp.le
  have hdeg (i : Fin (k + 2)) (v : Fin N) (hv : v ∈ U i.castSucc) :
      degree ≤ (((U i.succ).filter (G.Adj v)).card : ℝ) :=
    (mul_le_mul_of_nonneg_left (by simpa only [hsize] using (hU i.succ).2) hcoef).trans
      (hUdeg i v hv)
  let smallCut := max 1 ⌊δ / (p : ℝ)⌋₊
  let ambientScale := (N : ℝ) * (p : ℝ)^2
  have hsmall (j : ℕ) (hj : j ≤ k) (X : Finset (Fin N)) (hX : X ⊆ E j)
      (hcut : X.card ≤ smallCut) : factor * X.card ≤ (forward G X (E (j + 1))).card := by
    let i : Fin (k + 2) := ⟨j, by omega⟩
    have hs : E j = U i.castSucc := hE i.castSucc
    have ht : E (j + 1) = U i.succ := hE i.succ
    have hX' : X ⊆ U i.castSucc := hs ▸ hX
    have hu : anchor i.succ ∉ U i.castSucc := fun hu => houtside i ((hU _).1 hu)
    have hGold := forward_card_of_shared_anchor_bounds A G hGA X (U i.succ) (anchor i.succ)
      (lo := (1 - δ) * ambientScale) (hi := (1 + δ) * ambientScale) (degree := degree)
      (fun v hv => hanchor _ v ((hU _).1 hv)) (fun v hv => hdeg i v (hX' hv))
      (fun v hv => (one_pair_window p δ hp hδ hGood
        (show v ≠ anchor i.succ from fun eq => hu (eq ▸ hX' hv))).2)
      (shared_anchor_window p δ hp hδ hGood hStar _ X (fun ha => hu (hX' ha)) hcut)
    have hgain' : (factor : ℝ) ≤ degree - ((1 + δ) * ambientScale - (1 - δ) * ambientScale) := by
      rw [show (1 + δ) * ambientScale - (1 - δ) * ambientScale = 2 * δ * ambientScale by ring]
      exact hgain
    have hreal : (factor : ℝ) * (X.card : ℝ) ≤ ((forward G X (U i.succ)).card : ℝ) := calc
      _ = (X.card : ℝ) * (factor : ℝ) := mul_comm _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hgain' (Nat.cast_nonneg _)).trans hGold
    rw [ht]
    exact_mod_cast hreal
  have hiterate (x : Fin N) (hx : x ∈ U 0) : bigCut ≤ (reachable G E x k).card := by
    have h := reachable_card_min G E x (hE0.symm ▸ hx) hfactor (k := k) (cap := bigCut) (by
      intro j hj X hX
      by_cases h : X.card ≤ smallCut
      · exact (min_le_right _ _).trans (hsmall j hj.le X hX h)
      · obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (le_of_not_ge h)
        have hnext := hsmall j hj.le S (hS.trans hX) hScard.le
        rw [hScard] at hnext
        exact (min_le_left _ _).trans (hsmallJump.trans (hnext.trans
          (Finset.card_le_card (forward_mono_left G _ hS)))))
    simpa only [min_eq_left hbigPower] using h
  let penultimate : Fin (k + 2 + 1) := (Fin.last (k + 1)).castSucc
  have hEpen : E (k + 1) = U penultimate := hE penultimate
  have hM (i : Fin (k + 2 + 1)) :
      (1 / 2 : ℝ) * ((T i).card : ℝ) ≤ ((U i).card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - ε) (Nat.cast_nonneg _)).trans
      (hU i).2
  have hfinalReg := hreg (Fin.last (k + 1))
  have hslice := slice_fraction G hε.le hp.le hεhalf (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    hfinalReg.2 hfinalReg.1 (hU penultimate).1 (hU (Fin.last (k + 2))).1
    (hM penultimate) (hM (Fin.last (k + 2)))
  have hlastEq : E (k + 2) = U (Fin.last (k + 2)) := hE (Fin.last (k + 2))
  have hregEnd : SparseRegular G (2 * ε) (p : ℝ) (E (k + 1)) (E (k + 2)) := by
    rw [hEpen, hlastEq, show 2 * ε = ε / (1 / 2) by ring]
    exact hslice.2
  have hdensity : (γ - ε) * (p : ℝ) ≤
      (G.edgeDensity (E (k + 1)) (E (k + 2)) : ℝ) := by
    rw [hEpen, hlastEq]
    exact hslice.1
  have hlarge (x : Fin N) (hx : x ∈ U 0) :
      2 * ε * ((E (k + 1)).card : ℝ) ≤ ((reachable G E x (k + 1)).card : ℝ) := by
    obtain ⟨X, hX, hXsize⟩ := Finset.exists_subset_card_eq (hiterate x hx)
    let i : Fin (k + 2) := ⟨k, by omega⟩
    have hEpre : E k = U i.castSucc := hE i.castSucc
    have hi : i.succ = penultimate := Fin.ext rfl
    have hposX : X.Nonempty := Finset.card_pos.mp (hXsize.symm ▸ hbigPos)
    have hmin (v : Fin N) (hv : v ∈ X) :
        degree ≤ (((E (k + 1)).filter (G.Adj v)).card : ℝ) := by
      rw [hEpen, ← hi]
      exact hdeg i v (hEpre ▸ reachable_subset G E x k (hX hv))
    have hbound : 2 * ε * ((E (k + 1)).card : ℝ) ≤ budget := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hbudget
      rw [hEpen, ← hsize penultimate]
      exact_mod_cast Finset.card_le_card (hU penultimate).1
    have hstrict : C * (p : ℝ) * budget < degree := by
      dsimp [degree]
      calc
        _ = (C * budget) * (p : ℝ) := by ring
        _ < ((γ - ε) * ((1 - ε) * (m : ℝ))) * (p : ℝ) :=
          mul_lt_mul_of_pos_right hbudgetStrict hp
        _ = _ := by ring
    have hXsub : X ⊆ T i.castSucc := by
      intro v hv
      exact (hU _).1 (hEpre ▸ reachable_subset G E x k (hX hv))
    have hYsub : E (k + 1) ⊆ T i.succ := by
      rw [hEpen, ← hi]
      exact (hU _).1
    have hsep : Disjoint (T i.castSucc) (T i.succ) :=
      hdisj (fun h => by have hval := congrArg Fin.val h; simp at hval)
    have hreach := forward_threshold_of_column_cap A G hGA X (E (k + 1)) hposX
      hmin hbound hstrict (fun Y hSub hY =>
        (hcolumn X Y hXsize (hsep.mono hXsub (hSub.trans hYsub)) hY).trans_eq (by ring))
    exact hreach.trans (Nat.cast_le.mpr (Finset.card_le_card (forward_mono_left G _ hX)))
  refine ⟨⟨U 0, (hU 0).1, (hU 0).2, fun x => reachable G E x (k + 2), ?_, ?_, ?_⟩⟩
  · intro x _
    rw [← hEend]
    exact reachable_subset G E x (k + 2)
  · intro x hx
    let _ : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
    have h := forward_missing_lt_of_regular G hp hεγ
      (reachable_subset G E x (k + 1)) (hlarge x hx) hdensity hregEnd
    change ((E (k + 2) \ reachable G E x (k + 2)).card : ℝ) <
      2 * ε * ((E (k + 2)).card : ℝ) at h
    have hsub := reachable_subset G E x (k + 2)
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hEend] at h
    nlinarith only [h]
  · intro x _ y hy
    obtain ⟨f, hf0, hfend, hfmem, hfedge⟩ := exists_layered_path_of_mem G E x hy (by
      intro i j hi hj hij
      let i' : Fin (k + 2 + 1) := ⟨i, by omega⟩
      let j' : Fin (k + 2 + 1) := ⟨j, by omega⟩
      rw [show E i = U i' from hE i', show E j = U j' from hE j']
      exact (hdisj (fun h => hij (congrArg Fin.val h))).mono (hU i').1 (hU j').1)
    exact ⟨f, hf0, hfend, fun i => (hU i).1 (hE i ▸ hfmem i), hfedge⟩

/-- Two prepared arms with the same initial layer have a common good root. -/
theorem common_prepared_root {G : SimpleGraph V} {ε : ℝ} {a b : ℕ}
    {L : Fin (a + 1) → Finset V} {R : Fin (b + 1) → Finset V}
    (left : PreparedArm G ε L) (right : PreparedArm G ε R)
    (hsame : L 0 = R 0) (hnonempty : (L 0).Nonempty) (hε : ε < 1 / 2) :
    ∃ root, root ∈ left.roots ∧ root ∈ right.roots := by
  by_contra! hno
  have hdisjoint : Disjoint left.roots right.roots :=
    Finset.disjoint_left.mpr fun x hx hx' => hno x hx hx'
  have hunion : left.roots ∪ right.roots ⊆ L 0 :=
    Finset.union_subset left.rootSubset (hsame.symm ▸ right.rootSubset)
  have hsum : (left.roots.card : ℝ) + (right.roots.card : ℝ) ≤ ((L 0).card : ℝ) := by
    exact_mod_cast ((Finset.card_union_of_disjoint hdisjoint).ge.trans
      (Finset.card_le_card hunion))
  have hpos : 0 < ((L 0).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hnonempty
  have hr := right.rootSize
  rw [← hsame] at hr
  have := mul_pos (show 0 < 1 - 2 * ε by linarith) hpos
  nlinarith only [left.rootSize, hr, hsum, this]

/-- The strict density slack also absorbs a logarithmic sample size.
The two bounds let an arm reach that sample before its final two edges. -/
theorem eventually_logarithmic_arm_cuts (ℓ : ℕ) (η K c δ : ℝ)
    (hℓ : 5 ≤ ℓ) (hη : 1 < η * (4 * ℓ - 6))
    (hK : 0 < K) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      let factor := ⌊c * n * p ^ 2⌋₊
      let bigCut := ⌈K * Real.log n / p⌉₊
      1 ≤ factor ∧ 0 < bigCut ∧ bigCut ≤ factor ^ (ℓ - 2) ∧
        bigCut ≤ factor * max 1 ⌊δ / p⌋₊ := by
  let d : ℝ := 4 * (ℓ : ℝ) - 6
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd : 0 < d := by dsimp [d]; linarith
  have hηR : 0 < η := (div_pos zero_lt_one hd).trans ((div_lt_iff₀ hd).mpr hη)
  let η' := (η + 1 / d) / 2
  have h1 : 1 / d < η := (div_lt_iff₀ hd).mpr hη
  have hη' : 1 < η' * d := by
    have hunit := div_mul_cancel₀ (1 : ℝ) hd.ne'
    dsimp [η']
    nlinarith only [hη, hunit]
  let ξ := η - η'
  have hξ : 0 < ξ := by dsimp [ξ, η']; linarith
  have hlog := ((isLittleO_log_rpow_rpow_atTop 1 hξ).const_mul_left K).bound zero_lt_one
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * η)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * η)).comp tendsto_natCast_atTop_atTop
  filter_upwards [
    CycleDensity.eventually_rounded_arm_frontier ℓ η' 1 c hℓ hη' hc,
    CycleDensity.eventually_rounded_arm_cut ℓ η δ c hℓ hη hδ hc,
    CycleDensity.eventually_counting_log_threshold (c * δ / 4) η K (by positivity) hηR,
    Tendsto.eventually tendsto_natCast_atTop_atTop hlog,
    hpow.eventually (eventually_ge_atTop (2 / c)), eventually_gt_atTop (1 : ℕ)]
    with n hfront hcut hlogSmall hlogLarge hlarge hn
  intro p hp
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hnR
  have hp0 : 0 < p := (Real.rpow_pos_of_pos hn0 _).trans_le hp
  let w := (n : ℝ) ^ ξ
  let q := p / w
  have hw : 0 < w := Real.rpow_pos_of_pos hn0 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hnR.le hξ.le
  have hq0 : 0 < q := div_pos hp0 hw
  have hqle : q ≤ p := div_le_self hp0.le hw1
  have hq : (n : ℝ) ^ (-1 / 2 + η') ≤ q := by
    apply (le_div_iff₀ hw).mpr
    dsimp only [w]
    rw [← Real.rpow_add hn0, show -1 / 2 + η' + ξ = -1 / 2 + η by dsimp [ξ]; ring]
    exact hp
  let factor := ⌊c * n * p ^ 2⌋₊
  let bigCut := ⌈K * Real.log n / p⌉₊
  let smallCut := max 1 ⌊δ / p⌋₊
  have hfactorMono : ⌊c * n * q ^ 2⌋₊ ≤ factor :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqle 2) (by positivity))
  have hfront' : w ≤ p * (factor : ℝ) ^ (ℓ - 2) := calc
    w = w * 1 := (mul_one _).symm
    _ ≤ w * (q * (⌊c * n * q ^ 2⌋₊ : ℝ) ^ (ℓ - 2)) :=
      mul_le_mul_of_nonneg_left (hfront q hq) hw.le
    _ = p * (⌊c * n * q ^ 2⌋₊ : ℝ) ^ (ℓ - 2) := by
      rw [← mul_assoc, show w * q = p by simp [q, mul_div_cancel₀, hw.ne']]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hfactorMono) _) hp0.le
  have hlogw : K * Real.log n ≤ w := by
    have habs : |K * Real.log n| ≤ w := by
      simpa [w, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK.le,
        abs_of_nonneg (Real.rpow_nonneg hn0.le ξ)] using hlogLarge
    exact (le_abs_self _).trans habs
  have hmass : 2 ≤ c * n * p ^ 2 := by
    have h := (div_le_iff₀ hc).1 (hlarge.trans (CycleDensity.codegree_scale_le (by omega) η hp))
    nlinarith only [h]
  have hfloor := Nat.lt_floor_add_one (c * n * p ^ 2)
  have hfactorLower : c * n * p ^ 2 / 2 ≤ (factor : ℝ) := by
    change c * n * p ^ 2 / 2 ≤ (⌊c * n * p ^ 2⌋₊ : ℝ)
    linarith only [hmass, hfloor]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (1 : ℝ) ≤ (factor : ℝ) := by linarith only [hmass, hfactorLower]
    exact_mod_cast h
  · exact Nat.ceil_pos.mpr (div_pos (mul_pos hK (Real.log_pos hnR)) hp0)
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp0).mpr
    simpa only [Nat.cast_pow, mul_comm p] using hlogw.trans hfront'
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp0).mpr
    change K * Real.log n ≤ ((factor * smallCut : ℕ) : ℝ) * p
    rw [Nat.cast_mul]
    calc
      K * Real.log n ≤ ((c * δ / 4) * n * p) * p := hlogSmall p _ hp le_rfl
      _ = (c * n * p ^ 2 / 2) * (δ / 2) := by ring
      _ ≤ (factor : ℝ) * ((smallCut : ℝ) * p) :=
        mul_le_mul hfactorLower (hcut p hp).2 (by positivity) (Nat.cast_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm

#print axioms prepare_arm
#print axioms common_prepared_root
#print axioms eventually_logarithmic_arm_cuts

end Erdos559.CyclePreparedArms
