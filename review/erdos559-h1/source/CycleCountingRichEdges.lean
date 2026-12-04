import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The Cauchy–Schwarz step in Claim 2.6 of Conlon–Gowers–Samotij–Schacht,
*On the KŁR conjecture in random graphs*. An upper bound for the ambient
edge count also works when some potential edges have already been removed.
-/

open scoped BigOperators

namespace Erdos559.CycleCounting

/-- A first moment of at least `ξ * P` and a second moment of at most
`K * P² / M` force at least `ξ² * M / (4 * K)` weights of size at least
`ξ * P / (2 * M)`. The set being tested can have fewer than `M` elements. -/
theorem rich_edge_count {E : Type*} (S : Finset E) (weight : E → ℝ)
    {M P ξ K : ℝ} (hM : 0 < M) (hP : 0 < P) (hξ : 0 ≤ ξ) (hK : 0 < K)
    (hCard : (S.card : ℝ) ≤ M)
    (hFirst : ξ * P ≤ ∑ e ∈ S, weight e)
    (hSecond : (∑ e ∈ S, weight e ^ 2) ≤ K * P ^ 2 / M) :
    ξ ^ 2 * M / (4 * K) ≤ ((S.filter fun e => ξ * P / (2 * M) ≤ weight e).card : ℝ) := by
  let threshold := ξ * P / (2 * M)
  let rich := S.filter fun e => threshold ≤ weight e
  let small := S.filter fun e => ¬ threshold ≤ weight e
  have hThreshold : 0 ≤ threshold := by dsimp [threshold]; positivity
  have hSmallCard : (small.card : ℝ) ≤ M :=
    (by exact_mod_cast Finset.card_filter_le S _ : (small.card : ℝ) ≤ S.card).trans hCard
  have hSmall : (∑ e ∈ small, weight e) ≤ ξ * P / 2 := by
    calc
      _ ≤ ∑ _e ∈ small, threshold := Finset.sum_le_sum fun e he =>
        le_of_not_ge (Finset.mem_filter.mp he).2
      _ = (small.card : ℝ) * threshold := by simp
      _ ≤ M * threshold := mul_le_mul_of_nonneg_right hSmallCard hThreshold
      _ = _ := by dsimp [threshold]; field_simp [hM.ne']
  have hSplit : (∑ e ∈ rich, weight e) + (∑ e ∈ small, weight e) = ∑ e ∈ S, weight e :=
    Finset.sum_filter_add_sum_filter_not S (fun e => threshold ≤ weight e) weight
  have hRich : ξ * P / 2 ≤ ∑ e ∈ rich, weight e := by linarith only [hFirst, hSmall, hSplit]
  have hSecondRich : (∑ e ∈ rich, weight e ^ 2) ≤ K * P ^ 2 / M :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans
      hSecond
  have hCS : (∑ e ∈ rich, weight e) ^ 2 ≤ (rich.card : ℝ) * ∑ e ∈ rich, weight e ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq rich (fun _ => (1 : ℝ)) weight
  have hMass : (ξ * P / 2) ^ 2 ≤ (rich.card : ℝ) * (K * P ^ 2 / M) :=
    ((pow_le_pow_left₀ (by positivity) hRich 2).trans hCS).trans
      (mul_le_mul_of_nonneg_left hSecondRich (by positivity))
  change ξ ^ 2 * M / (4 * K) ≤ (rich.card : ℝ)
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ = (ξ * P / 2) ^ 2 * (4 * M / P ^ 2) := by
      field_simp [hP.ne']
      ring
    _ ≤ (rich.card : ℝ) * (K * P ^ 2 / M) * (4 * M / P ^ 2) :=
      mul_le_mul_of_nonneg_right hMass (by positivity)
    _ = _ := by field_simp [hP.ne', hM.ne']

#print axioms rich_edge_count

end Erdos559.CycleCounting
