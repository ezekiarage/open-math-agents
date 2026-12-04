import CycleCountingOverlap
import CycleCommonNeighbors
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
The expected number of ordered pairs of canonical partial-cycle copies
sharing a distinguished edge's endpoints. The agreement mask gives a
finite partition with at most `2 ^ L` classes.
-/

open SimpleGraph MeasureTheory unitInterval
open scoped BigOperators Classical ENNReal

namespace Erdos559.CycleCountingSecondMoment

open CycleCommonNeighbors CycleCountingOverlap

/-- Choose one vertex in each layer of the blowup. -/
abbrev Choice {L : ℕ} {V : Type*} (T : Fin L → Finset V) := ∀ i, ↥(T i)

abbrev ChoicePair {L : ℕ} {V : Type*} (T : Fin L → Finset V) := Choice T × Choice T

private def vertex {L : ℕ} {V : Type*} {T : Fin L → Finset V} (f : Choice T) (i : Fin L) : V :=
  (f i).val

/-- Positions at which the two ordered vertex choices agree. -/
noncomputable def overlapMask {L : ℕ} {V : Type*} {T : Fin L → Finset V}
    (x : ChoicePair T) : Finset (Fin L) :=
  Finset.univ.filter fun i => x.1 i = x.2 i

private theorem overlapMask_coe {L : ℕ} {V : Type*} {T : Fin L → Finset V} (x : ChoicePair T) :
    (overlapMask x : Set (Fin L)) = sharedPositions (vertex x.1) (vertex x.2) := by
  ext i
  simp only [Finset.mem_coe, overlapMask, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

/-- Specifying an agreement mask leaves one whole vertex choice and one
restricted to the complementary positions. -/
theorem card_pairs_of_mask_le {L m : ℕ} {V : Type*} {T : Fin L → Finset V}
    (hSize : ∀ i, (T i).card = m) (S : Finset (Fin L)) (Q : Finset (ChoicePair T))
    (hQ : ∀ x ∈ Q, ∀ i ∈ S, x.1 i = x.2 i) :
    Q.card ≤ m ^ (2 * L - S.card) := by
  let restrict (x : ChoicePair T) : Choice T × (∀ i : ↥(Sᶜ), ↥(T i.val)) :=
    (x.1, fun i => x.2 i.val)
  have hInj : Set.InjOn restrict (Q : Set (ChoicePair T)) := by
    intro x hx y hy he
    have hFirst := congrArg Prod.fst he
    change x.1 = y.1 at hFirst
    apply Prod.ext hFirst
    funext i
    by_cases hi : i ∈ S
    · exact (hQ x hx i hi).symm.trans ((congrFun hFirst i).trans (hQ y hy i hi))
    · have hComp : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      have hRest := congrArg Prod.snd he
      exact congrFun hRest ⟨i, hComp⟩
  have hBound := Finset.card_le_card_of_injOn restrict
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hInj
  calc
    _ ≤ Fintype.card (Choice T × (∀ i : ↥(Sᶜ), ↥(T i.val))) := by
      simpa only [Finset.card_univ] using hBound
    _ = m ^ L * m ^ (L - S.card) := by
      simp only [Choice, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, hSize,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_compl]
    _ = _ := by
      rw [← pow_add]
      have hS : S.card ≤ L := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
      congr 1
      omega

/-- Ordered choices agreeing at both endpoints of the distinguished edge. -/
noncomputable def rootedPairs {L : ℕ} {V : Type*} (T : Fin L → Finset V) (a b : Fin L) :
    Finset (ChoicePair T) :=
  Finset.univ.filter fun x => x.1 a = x.2 a ∧ x.1 b = x.2 b

/-- All distinct required edges from both canonical choices. -/
noncomputable def requiredUnion {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (R : (cycleGraph L).Subgraph) (x : ChoicePair T) : Finset (Sym2 V) :=
  ((Sym2.map (vertex x.1) '' R.edgeSet) ∪ (Sym2.map (vertex x.2) '' R.edgeSet)).toFinset

private theorem requiredImage_nondiag {L : ℕ} {V : Type*} {T : Fin L → Finset V}
    (hT : Pairwise fun i j => Disjoint ((T i : Finset V) : Set V) (T j : Set V))
    (R : (cycleGraph L).Subgraph) (f : Choice T) {e : Sym2 V}
    (he : e ∈ Sym2.map (vertex f) '' R.edgeSet) : ¬ e.IsDiag := by
  obtain ⟨d, hd, rfl⟩ := he
  induction d using Sym2.ind with | h i j =>
  change R.Adj i j at hd
  rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
  intro heq
  have hi : vertex f i ∈ (T i : Set V) := (f i).property
  have hj : vertex f j ∈ (T j : Set V) := (f j).property
  exact (Set.disjoint_left.mp (hT hd.ne)) hi (heq.symm ▸ hj)

/-- A canonical choice through disjoint layers yields no diagonal required edge. -/
theorem requiredUnion_nondiag {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (hT : Pairwise fun i j => Disjoint ((T i : Finset V) : Set V) (T j : Set V))
    (R : (cycleGraph L).Subgraph) (x : ChoicePair T) {e : Sym2 V}
    (he : e ∈ requiredUnion R x) : ¬ e.IsDiag := by
  simp only [requiredUnion, Set.mem_toFinset, Set.mem_union] at he
  exact he.elim (requiredImage_nondiag hT R x.1) (requiredImage_nondiag hT R x.2)

/-- The two edge images contain at most twice as many edges as the template. -/
theorem requiredUnion_card_le {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (R : (cycleGraph L).Subgraph) (x : ChoicePair T) :
    (requiredUnion R x).card ≤ 2 * R.edgeSet.ncard := by
  unfold requiredUnion
  rw [← Set.ncard_eq_toFinset_card', two_mul]
  exact (Set.ncard_union_le _ _).trans
    (add_le_add (Set.ncard_image_le (Set.toFinite R.edgeSet))
      (Set.ncard_image_le (Set.toFinite R.edgeSet)))

private theorem requiredUnion_probability {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (hT : Pairwise fun i j => Disjoint ((T i : Finset V) : Set V) (T j : Set V))
    (p : I) (R : (cycleGraph L).Subgraph) (x : ChoicePair T) :
    (SimpleGraph.binomialRandom V p).real (containsEdges (requiredUnion R x)) =
      (p : ℝ) ^ (requiredUnion R x).card := by
  rw [Measure.real, prob_containsEdges p _ (fun _ => requiredUnion_nondiag hT R x), ENNReal.toReal_pow]
  rfl

/-- Sum of the exact survival probabilities over the rooted choices. -/
theorem probability_sum_le {L m : ℕ} (hL : 3 ≤ L) {V : Type*} [Fintype V]
    {T : Fin L → Finset V} (hSize : ∀ i, (T i).card = m)
    (hT : Pairwise fun i j => Disjoint ((T i : Finset V) : Set V) (T j : Set V))
    (R : (cycleGraph L).Subgraph) {a b : Fin L} (hab : (cycleGraph L).Adj a b)
    (hMissing : ¬ R.Adj a b) (p : I) (hm : 1 ≤ m)
    (hp : (m : ℝ) ^ (-(((L : ℝ) - 2) / ((L : ℝ) - 1))) ≤ (p : ℝ)) :
    (∑ x ∈ rootedPairs T a b, (p : ℝ) ^ (requiredUnion R x).card) ≤
      (2 : ℝ) ^ L * (m : ℝ) ^ (2 * L - 2) * (p : ℝ) ^ (2 * R.edgeSet.ncard) := by
  let B := (m : ℝ) ^ (2 * L - 2) * (p : ℝ) ^ (2 * R.edgeSet.ncard)
  let w (x : ChoicePair T) := (p : ℝ) ^ (requiredUnion R x).card
  let fiber (S : Finset (Fin L)) := (rootedPairs T a b).filter fun x => overlapMask x = S
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp₀ : 0 ≤ (p : ℝ) := p.property.1
  have hMask (S : Finset (Fin L)) : (∑ x ∈ fiber S, w x) ≤ B := by
    let M := (m : ℝ) ^ (2 * L - S.card)
    have hM : 0 < M := by dsimp [M]; positivity
    have hCount : ((fiber S).card : ℝ) ≤ M := by
      have h := card_pairs_of_mask_le hSize S (fiber S) (by
        intro x hx i hi
        have hxs : overlapMask x = S := (Finset.mem_filter.mp hx).2
        have hi' : i ∈ overlapMask x := hxs.symm ▸ hi
        exact (Finset.mem_filter.mp hi').2)
      dsimp only [M]
      exact_mod_cast h
    have hPoint (x : ChoicePair T) (hx : x ∈ fiber S) : w x ≤ B / M := by
      have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
      have hxs : overlapMask x = S := (Finset.mem_filter.mp hx).2
      have hShared : (sharedPositions (vertex x.1) (vertex x.2)).ncard = S.card := by
        rw [← overlapMask_coe x, Set.ncard_coe_finset, hxs]
      have hPair := canonical_pair_contribution_le hL R hT
        (f := vertex x.1) (g := vertex x.2)
        (fun i => (x.1 i).property) (fun i => (x.2 i).property)
        hab hMissing (congrArg Subtype.val ha) (congrArg Subtype.val hb) hmR hp
      rw [hShared, Set.ncard_eq_toFinset_card'] at hPair
      apply (le_div_iff₀ hM).mpr
      rw [mul_comm]
      exact hPair
    calc
      _ ≤ ∑ _x ∈ fiber S, B / M := Finset.sum_le_sum hPoint
      _ = ((fiber S).card : ℝ) * (B / M) := by simp [nsmul_eq_mul]
      _ ≤ M * (B / M) := mul_le_mul_of_nonneg_right hCount (by dsimp [B]; positivity)
      _ = B := by rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  calc
    _ = ∑ S : Finset (Fin L), ∑ x ∈ fiber S, w x :=
      (Finset.sum_fiberwise (rootedPairs T a b) overlapMask w).symm
    _ ≤ ∑ _S : Finset (Fin L), B := Finset.sum_le_sum fun S _ => hMask S
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, B]
      ring

/-- Number of ordered pairs whose required edges are present in `A`. -/
noncomputable def rootedPairCount {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (R : (cycleGraph L).Subgraph) (a b : Fin L) (A : SimpleGraph V) : ℝ :=
  ∑ x ∈ rootedPairs T a b, (containsEdges (requiredUnion R x)).indicator 1 A

/-- The expected rooted pair count is at most the no-overlap bound times
the number of possible agreement masks. -/
theorem expected_rooted_pair_count_le {L m : ℕ} (hL : 3 ≤ L) {V : Type*} [Fintype V]
    {T : Fin L → Finset V} (hSize : ∀ i, (T i).card = m)
    (hT : Pairwise fun i j => Disjoint ((T i : Finset V) : Set V) (T j : Set V))
    (R : (cycleGraph L).Subgraph) {a b : Fin L} (hab : (cycleGraph L).Adj a b)
    (hMissing : ¬ R.Adj a b) (p : I) (hm : 1 ≤ m)
    (hp : (m : ℝ) ^ (-(((L : ℝ) - 2) / ((L : ℝ) - 1))) ≤ (p : ℝ)) :
    (∫ A, rootedPairCount (T := T) R a b A ∂SimpleGraph.binomialRandom V p) ≤
      (2 : ℝ) ^ L * (m : ℝ) ^ (2 * L - 2) * (p : ℝ) ^ (2 * R.edgeSet.ncard) := by
  let μ := SimpleGraph.binomialRandom V p
  have hIntegrable (x : ChoicePair T) :
      Integrable ((containsEdges (requiredUnion R x)).indicator (1 : SimpleGraph V → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurable_containsEdges _)
  calc
    _ = ∑ x ∈ rootedPairs T a b, ∫ A, (containsEdges (requiredUnion R x)).indicator 1 A ∂μ :=
      integral_finsetSum _ (fun x _ => hIntegrable x)
    _ = ∑ x ∈ rootedPairs T a b, (p : ℝ) ^ (requiredUnion R x).card := by
      apply Finset.sum_congr rfl
      intro x _
      rw [integral_indicator_one (measurable_containsEdges _)]
      exact requiredUnion_probability hT p R x
    _ ≤ _ := probability_sum_le hL hSize hT R hab hMissing p hm hp

#print axioms card_pairs_of_mask_le
#print axioms expected_rooted_pair_count_le

end Erdos559.CycleCountingSecondMoment
