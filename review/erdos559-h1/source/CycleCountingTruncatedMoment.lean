import CycleCountingDeletion
import CycleCountingSecondMoment

/-!
Apply the grouped deletion bound to the required-edge supports of rooted
canonical pairs. Groups are indexed by the size of the union of the two
required edge images.
-/

open SimpleGraph MeasureTheory unitInterval
open scoped BigOperators Classical

namespace Erdos559.CycleCountingTruncatedMoment

open CycleCountingDeletion CycleCountingSecondMoment

/-- Loop-free required edges in the same representation as `sampledEdges`. -/
noncomputable def requiredSupport {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (R : (cycleGraph L).Subgraph) (x : ChoicePair T) : Finset {e : Sym2 V // ¬ e.IsDiag} :=
  (requiredUnion R x).subtype fun e => ¬ e.IsDiag

private theorem requiredSupport_card {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (hT : Pairwise fun i j => Disjoint ((T i : Finset V) : Set V) (T j : Set V))
    (R : (cycleGraph L).Subgraph) (x : ChoicePair T) :
    (requiredSupport R x).card = (requiredUnion R x).card := by
  rw [requiredSupport, Finset.card_subtype,
    Finset.filter_true_of_mem (fun _ he => requiredUnion_nondiag hT R x he)]

private abbrev SizeGroup {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (R : (cycleGraph L).Subgraph) (a b : Fin L) (r : ℕ) :=
  {x : ChoicePair T // x ∈ rootedPairs T a b ∧ (requiredUnion R x).card = r}

private theorem size_group_weight_le {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (R : (cycleGraph L).Subgraph) (a b : Fin L) (r : ℕ) (p : I) :
    (Fintype.card (SizeGroup (T := T) R a b r) : ℝ) * (p : ℝ) ^ r ≤
      ∑ x ∈ rootedPairs T a b, (p : ℝ) ^ (requiredUnion R x).card := by
  let F := (rootedPairs T a b).filter fun x => (requiredUnion R x).card = r
  have hCard : Fintype.card (SizeGroup (T := T) R a b r) = F.card := by
    simp only [SizeGroup, Fintype.card_subtype, F, ← Finset.filter_filter]
    simp
  rw [hCard]
  calc
    _ = ∑ _x ∈ F, (p : ℝ) ^ r := by simp [nsmul_eq_mul]
    _ = ∑ x ∈ F, (p : ℝ) ^ (requiredUnion R x).card := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => pow_nonneg p.property.1 _)

private theorem remaining_count_le {L : ℕ} {V : Type*} [Fintype V] {T : Fin L → Finset V}
    (R : (cycleGraph L).Subgraph) (a b : Fin L) (B : ℕ) {A : SimpleGraph V}
    {X : Finset {e : Sym2 V // ¬ e.IsDiag}}
    (hCap : ∀ r : Fin (2 * R.edgeSet.ncard + 1),
      Fintype.card {w : SizeGroup (T := T) R a b r.val //
        requiredSupport R w.val ⊆ sampledEdges A \ X} < B) :
    Fintype.card {x : ChoicePair T // x ∈ rootedPairs T a b ∧
      requiredSupport R x ⊆ sampledEdges A \ X} ≤ (2 * R.edgeSet.ncard + 1) * B := by
  let q := 2 * R.edgeSet.ncard + 1
  let W (r : Fin q) := {w : SizeGroup (T := T) R a b r.val //
    requiredSupport R w.val ⊆ sampledEdges A \ X}
  letI : ∀ r, Fintype (W r) := fun r => inferInstanceAs (Fintype
    {w : SizeGroup (T := T) R a b r.val // requiredSupport R w.val ⊆ sampledEdges A \ X})
  let classify (x : {x : ChoicePair T // x ∈ rootedPairs T a b ∧
      requiredSupport R x ⊆ sampledEdges A \ X}) : Sigma W :=
    ⟨⟨(requiredUnion R x.val).card, Nat.lt_succ_of_le (requiredUnion_card_le R x.val)⟩,
      ⟨⟨x.val, x.property.1, rfl⟩, x.property.2⟩⟩
  have hInj : Function.Injective classify := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : Sigma W => z.2.val.val) h
  have h := Fintype.card_le_of_injective classify hInj
  rw [Fintype.card_sigma] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ _r : Fin q, B := Finset.sum_le_sum fun r _ => (hCap r).le
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]

/-- At the cycle threshold a small deletion leaves at most `(2e+1)B` rooted
pair witnesses, outside the stated exceptional probability. Here `e` is
the number of required template edges. -/
theorem binomial_measure_no_rooted_pair_deletion_le {L m : ℕ} (hL : 3 ≤ L)
    {V : Type*} [Fintype V] {T : Fin L → Finset V} (hSize : ∀ i, (T i).card = m)
    (hT : Pairwise fun i j => Disjoint ((T i : Finset V) : Set V) (T j : Set V))
    (R : (cycleGraph L).Subgraph) {a b : Fin L} (hab : (cycleGraph L).Adj a b)
    (hMissing : ¬ R.Adj a b) (p : I) (hm : 1 ≤ m)
    (hp : (m : ℝ) ^ (-(((L : ℝ) - 2) / ((L : ℝ) - 1))) ≤ (p : ℝ))
    (B D t : ℕ) (hB : 0 < B) (hD : t * (2 * R.edgeSet.ncard) * (2 * R.edgeSet.ncard + 1) ≤ D) :
    (SimpleGraph.binomialRandom V p).real {A | ¬ ∃ X ⊆ sampledEdges A, X.card ≤ D ∧
      Fintype.card {x : ChoicePair T // x ∈ rootedPairs T a b ∧
        requiredSupport R x ⊆ sampledEdges A \ X} ≤ (2 * R.edgeSet.ncard + 1) * B} ≤
      ((2 * R.edgeSet.ncard + 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ L * (m : ℝ) ^ (2 * L - 2) * (p : ℝ) ^ (2 * R.edgeSet.ncard) / B) ^ t := by
  let q := 2 * R.edgeSet.ncard
  let W (r : Fin (q + 1)) := SizeGroup (T := T) R a b r.val
  letI : ∀ r, Fintype (W r) := fun r => inferInstanceAs (Fintype (SizeGroup (T := T) R a b r.val))
  let supp (r : Fin (q + 1)) (w : W r) := requiredSupport R w.val
  let M := (2 : ℝ) ^ L * (m : ℝ) ^ (2 * L - 2) * (p : ℝ) ^ (2 * R.edgeSet.ncard)
  let μ := SimpleGraph.binomialRandom V p
  let groupedBad : Set (SimpleGraph V) := {A | ¬ ∃ X ⊆ sampledEdges A, X.card ≤ D ∧
    ∀ r ∈ (Finset.univ : Finset (Fin (q + 1))),
      Fintype.card {w : W r // supp r w ⊆ sampledEdges A \ X} < B}
  have hBudget : (∑ r : Fin (q + 1), t * r.val) ≤ D := by
    calc
      _ ≤ ∑ _r : Fin (q + 1), t * q := Finset.sum_le_sum fun r _ =>
        Nat.mul_le_mul_left t (Nat.le_of_lt_succ r.isLt)
      _ = t * q * (q + 1) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      _ ≤ D := hD
  have hGrouped : μ.real groupedBad ≤
      ∑ r : Fin (q + 1), ((Fintype.card (W r) : ℝ) * (p : ℝ) ^ r.val / B) ^ t := by
    exact binomial_measure_no_grouped_deletion_le p Finset.univ W supp Fin.val (fun _ => B) D t
      (fun r w => (requiredSupport_card hT R w.val).trans w.property.2) (fun _ _ => hB) hBudget
  have hCover : {A | ¬ ∃ X ⊆ sampledEdges A, X.card ≤ D ∧
      Fintype.card {x : ChoicePair T // x ∈ rootedPairs T a b ∧
        requiredSupport R x ⊆ sampledEdges A \ X} ≤ (q + 1) * B} ⊆ groupedBad := by
    intro A hA h
    obtain ⟨X, hX, hD', hCap⟩ := h
    exact hA ⟨X, hX, hD', remaining_count_le R a b B (fun r => hCap r (Finset.mem_univ _))⟩
  have hp₀ : 0 ≤ (p : ℝ) := p.property.1
  have hB₀ : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  have hExp := probability_sum_le hL hSize hT R hab hMissing p hm hp
  calc
    _ ≤ μ.real groupedBad := measureReal_mono hCover (measure_ne_top μ _)
    _ ≤ _ := hGrouped
    _ ≤ ∑ _r : Fin (q + 1), (M / (B : ℝ)) ^ t := by
      refine Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (div_nonneg (by positivity) hB₀) ?_ t
      exact div_le_div_of_nonneg_right ((size_group_weight_le R a b r.val p).trans hExp) hB₀
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, q, M]

#print axioms binomial_measure_no_rooted_pair_deletion_le

end Erdos559.CycleCountingTruncatedMoment
