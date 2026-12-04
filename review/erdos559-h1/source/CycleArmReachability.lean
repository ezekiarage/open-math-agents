import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

/-!
Deterministic reachability along the layers of an arm in Conlon–Nenadov–Trujić,
Lemma 4.2 (https://arxiv.org/html/2110.01897v2#S4). The paper obtains its
uniform expanding-chain input from a variant of Draganić–Krivelevich–Nenadov,
Corollary 2.5 (https://arxiv.org/html/2004.14139#S2). Here the expansion bounds
are inputs to the iteration.
-/

namespace Erdos559.CycleArmReachability

open scoped Classical

variable {V : Type*}

/-- The vertices of the next layer adjacent to at least one current vertex. -/
noncomputable def forward (G : SimpleGraph V) (S T : Finset V) : Finset V :=
  T.filter (fun y => ∃ x ∈ S, G.Adj x y)

@[simp] theorem mem_forward (G : SimpleGraph V) (S T : Finset V) (y : V) :
    y ∈ forward G S T ↔ y ∈ T ∧ ∃ x ∈ S, G.Adj x y := by
  simp [forward]

theorem forward_mono_left (G : SimpleGraph V) {S S' : Finset V} (T : Finset V)
    (hS : S ⊆ S') : forward G S T ⊆ forward G S' T := by
  intro y hy
  obtain ⟨hyT, x, hx, hxy⟩ := (mem_forward G S T y).mp hy
  exact (mem_forward G S' T y).mpr ⟨hyT, x, hS hx, hxy⟩

/-- Endpoints reached from the root after exactly one edge per layer. -/
noncomputable def reachable (G : SimpleGraph V) (T : ℕ → Finset V) (root : V) :
    ℕ → Finset V
  | 0 => (T 0).filter (· = root)
  | k + 1 => forward G (reachable G T root k) (T (k + 1))

theorem reachable_subset (G : SimpleGraph V) (T : ℕ → Finset V) (root : V) (k : ℕ) :
    reachable G T root k ⊆ T k := by
  cases k with
  | zero => exact Finset.filter_subset _ _
  | succ k => exact Finset.filter_subset _ _

/-- Every computed endpoint is realized by a walk with one vertex in each
prescribed layer. -/
theorem exists_layered_walk_of_mem (G : SimpleGraph V) (T : ℕ → Finset V) (root : V)
    {k : ℕ} {y : V} (hy : y ∈ reachable G T root k) :
    ∃ f : Fin (k + 1) → V, f 0 = root ∧ f (Fin.last k) = y ∧
      (∀ i, f i ∈ T i.val) ∧ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ) := by
  induction k generalizing y with
  | zero =>
    have hy' : y ∈ T 0 ∧ y = root := Finset.mem_filter.mp hy
    refine ⟨fun _ => root, rfl, hy'.2.symm, ?_, fun i => i.elim0⟩
    intro i
    have hi : i.val = 0 := by have := i.isLt; omega
    simpa only [hi, hy'.2] using hy'.1
  | succ k ih =>
    obtain ⟨hTy, z, hz, hzy⟩ := (mem_forward G _ _ y).1 hy
    obtain ⟨f, hstart, hend, hmem, hedge⟩ := ih hz
    let g : Fin (k + 1 + 1) → V := Fin.snoc f y
    refine ⟨g, by simpa only [g, Fin.snoc_apply_zero] using hstart,
      by simp [g], ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_)
      · simpa only [g, Fin.snoc_last, Fin.val_last] using hTy
      · simpa only [g, Fin.snoc_castSucc, Fin.val_castSucc] using hmem i
    · refine Fin.lastCases ?_ (fun i => ?_)
      · change G.Adj (g (Fin.last k).castSucc) (g (Fin.last (k + 1)))
        simpa only [g, Fin.snoc_castSucc, Fin.snoc_last, hend] using hzy
      · simpa only [g, Fin.succ_castSucc, Fin.snoc_castSucc] using hedge i

/-- Disjoint layers turn a layered walk into an injective path, as needed
for the reserved arms. -/
theorem exists_layered_path_of_mem (G : SimpleGraph V) (T : ℕ → Finset V) (root : V)
    {k : ℕ} {y : V} (hy : y ∈ reachable G T root k)
    (disjointLayers : ∀ i j : ℕ, i ≤ k → j ≤ k → i ≠ j → Disjoint (T i) (T j)) :
    ∃ f : Fin (k + 1) ↪ V, f 0 = root ∧ f (Fin.last k) = y ∧
      (∀ i, f i ∈ T i.val) ∧ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ) := by
  obtain ⟨f, hstart, hend, hmem, hedge⟩ := exists_layered_walk_of_mem G T root hy
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdisjoint := disjointLayers i.val j.val
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) (fun h => hne (Fin.ext h))
    exact Finset.disjoint_left.mp hdisjoint (hmem i) (hij ▸ hmem j)
  exact ⟨⟨f, hinj⟩, hstart, hend, hmem, hedge⟩

/-- Sparse regularity gives the large-set coverage input. A sufficiently
large subset of the first layer has a neighbor in all but an `ε` fraction
of the next layer. -/
theorem forward_missing_lt_of_regular (G : SimpleGraph V) {S T X : Finset V}
    {ε γ p : ℝ} (hp : 0 < p) (hεγ : ε < γ) (hX : X ⊆ S)
    (hXsize : ε * (S.card : ℝ) ≤ (X.card : ℝ))
    (hdensity : γ * p ≤ (G.edgeDensity S T : ℝ))
    (hregular : ∀ A ⊆ S, ∀ B ⊆ T, ε * (S.card : ℝ) ≤ (A.card : ℝ) →
      ε * (T.card : ℝ) ≤ (B.card : ℝ) →
      |(G.edgeDensity A B : ℝ) - G.edgeDensity S T| ≤ ε * p) :
    ((T \ forward G X T).card : ℝ) < ε * (T.card : ℝ) := by
  let M := T \ forward G X T
  change (M.card : ℝ) < ε * (T.card : ℝ)
  apply lt_of_not_ge
  intro hMsize
  have hEdgeEmpty : G.interedges X M = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro e he
    obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.mp he
    have hy' := Finset.mem_sdiff.mp hy
    exact hy'.2 ((mem_forward G X T e.2).mpr ⟨hy'.1, e.1, hx, hxy⟩)
  have hzero : (G.edgeDensity X M : ℝ) = 0 := by
    simp [SimpleGraph.edgeDensity_def, hEdgeEmpty]
  have hreg := hregular X hX M Finset.sdiff_subset hXsize hMsize
  have hdensity_nonneg : 0 ≤ (G.edgeDensity S T : ℝ) :=
    Rat.cast_nonneg.mpr (G.edgeDensity_nonneg S T)
  rw [hzero, zero_sub, abs_neg, abs_of_nonneg hdensity_nonneg] at hreg
  exact (not_lt_of_ge (hdensity.trans hreg)) (mul_lt_mul_of_pos_right hεγ hp)

/-- If each step multiplies a small current set by `factor` and supplies at
least `cap` vertices beyond that threshold, the reachable endpoints grow
at the corresponding exponential rate up to the cap. -/
theorem reachable_card_min (G : SimpleGraph V) (T : ℕ → Finset V) (root : V)
    {k cap factor : ℕ} (hroot : root ∈ T 0) (hfactor : 1 ≤ factor)
    (growth : ∀ i < k, ∀ S ⊆ T i,
      min cap (factor * S.card) ≤ (forward G S (T (i + 1))).card) :
    min cap (factor ^ k) ≤ (reachable G T root k).card := by
  have aux : ∀ j ≤ k, min cap (factor ^ j) ≤ (reachable G T root j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      have hzero : reachable G T root 0 = {root} := by
        ext x
        simp only [reachable, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.right, fun hx => ⟨hx.symm ▸ hroot, hx⟩⟩
      rw [hzero, Finset.card_singleton, pow_zero]
      exact min_le_right _ _
    | succ j ih =>
      intro hj
      have previous := ih (by omega)
      have next := growth j (by omega) _ (reachable_subset G T root j)
      have enough : min cap (factor ^ (j + 1)) ≤
          min cap (factor * (reachable G T root j).card) := by
        by_cases hp : factor ^ j ≤ cap
        · rw [min_eq_right hp] at previous
          rw [pow_succ']
          exact min_le_min_left cap (Nat.mul_le_mul_left factor previous)
        · rw [min_eq_left (le_of_not_ge hp)] at previous
          have hm : (reachable G T root j).card ≤ factor * (reachable G T root j).card := by
            simpa only [one_mul] using Nat.mul_le_mul_right (reachable G T root j).card hfactor
          rw [min_eq_left (previous.trans hm)]
          exact min_le_left _ _
      exact enough.trans next
  exact aux k le_rfl

/-- Once the growth threshold is reached, at most the allowed number of
vertices in the terminal layer are missed. -/
theorem terminal_exceptions_le (G : SimpleGraph V) (T : ℕ → Finset V) (root : V)
    {k bad factor : ℕ} (hroot : root ∈ T 0) (hfactor : 1 ≤ factor)
    (hthreshold : (T k).card - bad ≤ factor ^ k)
    (growthSmall : ∀ i < k, ∀ S ⊆ T i, factor * S.card ≤ (T k).card - bad →
      factor * S.card ≤ (forward G S (T (i + 1))).card)
    (coverageLarge : ∀ i < k, ∀ S ⊆ T i, (T k).card - bad ≤ factor * S.card →
      (T k).card - bad ≤ (forward G S (T (i + 1))).card) :
    ((T k) \ reachable G T root k).card ≤ bad := by
  have reached := reachable_card_min G T root hroot hfactor (cap := (T k).card - bad)
    (k := k) (fun i hi S hS => by
      by_cases h : factor * S.card ≤ (T k).card - bad
      · rw [min_eq_right h]
        exact growthSmall i hi S hS h
      · rw [min_eq_left (le_of_not_ge h)]
        exact coverageLarge i hi S hS (le_of_not_ge h))
  rw [min_eq_left hthreshold] at reached
  rw [Finset.card_sdiff_of_subset (reachable_subset G T root k)]
  omega

/-- Grow for `k` edges to reach a small-set cutoff. One more edge yields a
regularity-sized subset of the penultimate layer. The final edge then reaches
all but an `ε`-fraction of the terminal layer. Set `k = ℓ - 2` for an arm with
`ℓ` edges. -/
theorem terminal_exceptions_lt_of_two_stage_growth (G : SimpleGraph V) (T : ℕ → Finset V)
    (root : V) {k cut factor : ℕ} {ε γ p : ℝ} (hroot : root ∈ T 0)
    (hfactor : 1 ≤ factor) (hcut : cut ≤ factor ^ k) (hp : 0 < p) (hεγ : ε < γ)
    (growth : ∀ i < k, ∀ S ⊆ T i, S.card ≤ cut →
      factor * S.card ≤ (forward G S (T (i + 1))).card)
    (thresholdStep : ∀ S ⊆ T k, S.card = cut →
      ε * ((T (k + 1)).card : ℝ) ≤ ((forward G S (T (k + 1))).card : ℝ))
    (hdensity : γ * p ≤ (G.edgeDensity (T (k + 1)) (T (k + 2)) : ℝ))
    (hregular : ∀ A ⊆ T (k + 1), ∀ B ⊆ T (k + 2),
      ε * ((T (k + 1)).card : ℝ) ≤ (A.card : ℝ) →
      ε * ((T (k + 2)).card : ℝ) ≤ (B.card : ℝ) →
      |(G.edgeDensity A B : ℝ) - G.edgeDensity (T (k + 1)) (T (k + 2))| ≤ ε * p) :
    ((T (k + 2) \ reachable G T root (k + 2)).card : ℝ) < ε * ((T (k + 2)).card : ℝ) := by
  have hreach := reachable_card_min G T root hroot hfactor (cap := cut) (k := k) (by
    intro i hi S hS
    by_cases h : S.card ≤ cut
    · exact (min_le_right _ _).trans (growth i hi S hS h)
    · obtain ⟨small, hsmall, hcard⟩ := Finset.exists_subset_card_eq (le_of_not_ge h)
      have hnext := growth i hi small (hsmall.trans hS) hcard.le
      rw [hcard] at hnext
      have hmul : cut ≤ factor * cut := by
        simpa only [one_mul] using Nat.mul_le_mul_right cut hfactor
      exact (min_le_left _ _).trans (hmul.trans (hnext.trans
        (Finset.card_le_card (forward_mono_left G _ hsmall)))))
  rw [min_eq_left hcut] at hreach
  obtain ⟨S, hsub, hsize⟩ := Finset.exists_subset_card_eq hreach
  have hlarge : ε * ((T (k + 1)).card : ℝ) ≤ ((reachable G T root (k + 1)).card : ℝ) :=
    (thresholdStep S (hsub.trans (reachable_subset G T root k)) hsize).trans
      (Nat.cast_le.mpr (Finset.card_le_card (forward_mono_left G _ hsub)))
  exact forward_missing_lt_of_regular G hp hεγ (reachable_subset G T root (k + 1))
    hlarge hdensity hregular

/-- Two arm properties with a total of fewer exceptions than root candidates
can be enforced at the same root. -/
theorem exists_shared_root [DecidableEq V] (S : Finset V) (leftGood rightGood : V → Prop)
    (hbad : (S.filter fun x => ¬leftGood x).card +
      (S.filter fun x => ¬rightGood x).card < S.card) :
    ∃ root ∈ S, leftGood root ∧ rightGood root := by
  by_contra h
  have hcover : S ⊆ (S.filter fun x => ¬leftGood x) ∪ (S.filter fun x => ¬rightGood x) := by
    intro x hx
    by_cases hleft : leftGood x
    · have hright : ¬rightGood x := fun hr => h ⟨x, hx, hleft, hr⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hx, hright⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hx, hleft⟩))
  exact (not_le_of_gt hbad) ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _))

end Erdos559.CycleArmReachability

#print axioms Erdos559.CycleArmReachability.exists_layered_path_of_mem
#print axioms Erdos559.CycleArmReachability.forward_missing_lt_of_regular
#print axioms Erdos559.CycleArmReachability.reachable_card_min
#print axioms Erdos559.CycleArmReachability.terminal_exceptions_le
#print axioms Erdos559.CycleArmReachability.terminal_exceptions_lt_of_two_stage_growth
#print axioms Erdos559.CycleArmReachability.exists_shared_root
