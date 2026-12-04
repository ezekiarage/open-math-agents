import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The closing-pair estimate for the cycle case of the KŁR conjecture. Once
the path layers have been fixed, a cycle-free closing layer may use only
endpoint pairs outside the reachability relation. This is the cycle-free
case of the last step of Gerke–Kohayakawa–Rödl–Steger, Theorem 5.10.
-/

open scoped BigOperators Classical

namespace Erdos559.CycleCounting

/-- Restriction to a fraction of the available elements costs at least that
fraction for each element of a fixed-size subset. -/
theorem choose_le_pow_ratio_mul_choose {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (k : ℕ) :
    (a.choose k : ℝ) ≤ ((a : ℝ) / b) ^ k * (b.choose k : ℝ) := by
  by_cases hka : k ≤ a
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hsub (i : ℕ) (hi : i ≤ a) :
        (↑(a - i) : ℝ) ≤ ((a : ℝ) / b) * (↑(b - i) : ℝ) := by
      rw [Nat.cast_sub hi, Nat.cast_sub (hi.trans hab), div_mul_eq_mul_div]
      apply (le_div_iff₀ hb').2
      have h := mul_le_mul_of_nonneg_right hab' (Nat.cast_nonneg i)
      nlinarith only [h]
    have hdesc (m : ℕ) (hm : m ≤ a) :
        (a.descFactorial m : ℝ) ≤ ((a : ℝ) / b) ^ m * (b.descFactorial m : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
        calc
          _ ≤ (((a : ℝ) / b) * (↑(b - m) : ℝ)) *
              (((a : ℝ) / b) ^ m * (b.descFactorial m : ℝ)) :=
            mul_le_mul (hsub m (by omega)) (ih (by omega)) (by positivity) (by positivity)
          _ = _ := by ring
    have hfactorial (n : ℕ) :
        (n.descFactorial k : ℝ) = (n.choose k : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
    have h := hdesc k hka
    rw [hfactorial a, hfactorial b, ← mul_assoc] at h
    have hfactorialPos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    exact (mul_le_mul_iff_left₀ hfactorialPos).1 h
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < k), Nat.cast_zero]
    positivity

/-- In the marked-neighborhood enumeration of Gerke–Kohayakawa–Rödl–Steger,
Lemma 5.8, choosing a support of size `d` before `m` edges into that support
costs at most `exp m` over choosing `m` edges in the full rectangle. -/
theorem choose_neighborhood_support_le {n d : ℕ} (hdn : d ≤ n) (hn : 0 < n)
    (w m : ℕ) (hw : 0 < w) (hdm : d ≤ m) :
    (n.choose d : ℝ) * ((d * w).choose m : ℝ) ≤
      Real.exp (m : ℝ) * ((n * w).choose m : ℝ) := by
  let r : ℝ := (d : ℝ) / n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_one hnR).2 (by exact_mod_cast hdn)
  have hRatio : ((d * w).choose m : ℝ) ≤ r ^ m * ((n * w).choose m : ℝ) := by
    simpa only [Nat.cast_mul, mul_div_mul_right _ _ hwR.ne', r] using
      choose_le_pow_ratio_mul_choose (Nat.mul_le_mul_right w hdn) (Nat.mul_pos hn hw) m
  have hSupport : (n.choose d : ℝ) * r ^ m ≤ Real.exp (m : ℝ) := by
    calc
      _ ≤ ((n : ℝ) ^ d / d.factorial) * r ^ d :=
        mul_le_mul (Nat.choose_le_pow_div d n) (pow_le_pow_of_le_one hr₀ hr₁ hdm)
          (pow_nonneg hr₀ _) (by positivity)
      _ = (d : ℝ) ^ d / d.factorial := by
        dsimp only [r]
        rw [div_pow]
        field_simp [hnR.ne']
      _ ≤ Real.exp (d : ℝ) := Real.pow_div_factorial_le_exp (d : ℝ) (by positivity) d
      _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast hdm)
  calc
    _ ≤ (n.choose d : ℝ) * (r ^ m * ((n * w).choose m : ℝ)) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = ((n.choose d : ℝ) * r ^ m) * ((n * w).choose m : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hSupport (by positivity)

private theorem product_choose_le_choose_sum {ι : Type*} (s : Finset ι) (capacity size : ι → ℕ) :
    (∏ i ∈ s, (capacity i).choose (size i)) ≤
      (∑ i ∈ s, capacity i).choose (∑ i ∈ s, size i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    rw [Nat.add_choose_eq]
    have hmem : (size i, ∑ j ∈ s, size j) ∈ Finset.antidiagonal (size i + ∑ j ∈ s, size j) :=
      Finset.mem_antidiagonal.mpr rfl
    exact Finset.single_le_sum (f := fun ij : ℕ × ℕ =>
      (capacity i).choose ij.1 * (∑ j ∈ s, capacity j).choose ij.2)
      (fun _ _ => Nat.zero_le _) hmem

/-- For fixed disjoint groups of rows, multiply the marked-support saving
over the groups and compare with choosing the same number of edges in the
entire rectangle. The group widths, support sizes and edge counts are fixed. -/
theorem marked_neighborhood_choices_le {ι : Type*} (s : Finset ι) {n : ℕ} (hn : 0 < n)
    (width support edges marked : ι → ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hWidth : ∀ i ∈ s, 0 < width i) (hSupport : ∀ i ∈ s, support i ≤ n)
    (hEdges : ∀ i ∈ s, support i ≤ edges i)
    (hMarked : ∀ i ∈ s, (marked i : ℝ) ≤ γ ^ support i * (n.choose (support i) : ℝ)) :
    (∏ i ∈ s, (marked i : ℝ) * ((support i * width i).choose (edges i) : ℝ)) ≤
      γ ^ (∑ i ∈ s, support i) * Real.exp ((∑ i ∈ s, edges i : ℕ) : ℝ) *
        ((n * ∑ i ∈ s, width i).choose (∑ i ∈ s, edges i) : ℝ) := by
  have hChoices : (∏ i ∈ s, ((n * width i).choose (edges i) : ℝ)) ≤
      ((n * ∑ i ∈ s, width i).choose (∑ i ∈ s, edges i) : ℝ) := by
    rw [Finset.mul_sum]
    exact_mod_cast product_choose_le_choose_sum s (fun i => n * width i) edges
  calc
    _ ≤ ∏ i ∈ s, γ ^ support i * Real.exp (edges i : ℝ) *
        ((n * width i).choose (edges i) : ℝ) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
      calc
        _ ≤ γ ^ support i * (n.choose (support i) : ℝ) *
            ((support i * width i).choose (edges i) : ℝ) :=
          mul_le_mul_of_nonneg_right (hMarked i hi) (by positivity)
        _ = γ ^ support i * ((n.choose (support i) : ℝ) *
            ((support i * width i).choose (edges i) : ℝ)) := mul_assoc _ _ _
        _ ≤ γ ^ support i * (Real.exp (edges i : ℝ) *
            ((n * width i).choose (edges i) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (choose_neighborhood_support_le (hSupport i hi) hn (width i) (edges i)
              (hWidth i hi) (hEdges i hi)) (pow_nonneg hγ _)
        _ = _ := (mul_assoc _ _ _).symm
    _ = γ ^ (∑ i ∈ s, support i) * Real.exp ((∑ i ∈ s, edges i : ℕ) : ℝ) *
        (∏ i ∈ s, ((n * width i).choose (edges i) : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Real.exp_sum, Nat.cast_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hChoices (by positivity)

/-- If disjoint bad groups cover at most `b` rows, deleting at most `b` rows
eliminates every nonempty bad group. This is the packing step after the
marked-neighborhood estimate in Lemma 5.8. -/
theorem exists_deletion_of_bad_group_bound {V : Type*} (X : Finset V)
    (bad : Finset V → Prop) (b : ℕ)
    (hBound : ∀ F : Finset (Finset V), (∀ S ∈ F, S ⊆ X ∧ S.Nonempty ∧ bad S) →
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) → (F.biUnion id).card ≤ b) :
    ∃ B ⊆ X, B.card ≤ b ∧ ∀ S ⊆ X \ B, S.Nonempty → ¬ bad S := by
  let valid (F : Finset (Finset V)) := (∀ S ∈ F, S ⊆ X ∧ S.Nonempty ∧ bad S) ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)
  let families := X.powerset.powerset.filter valid
  have hEmpty : ∅ ∈ families := by simp [families, valid]
  obtain ⟨F, hF, hMax⟩ := Finset.exists_max_image families Finset.card ⟨∅, hEmpty⟩
  have hValid : valid F := (Finset.mem_filter.mp hF).2
  let B := F.biUnion id
  have hBX : B ⊆ X := by
    intro x hx
    obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
    exact (hValid.1 S hS).1 hxS
  refine ⟨B, hBX, hBound F hValid.1 hValid.2, ?_⟩
  intro S hS hSNonempty hSBad
  have hDisjoint (T : Finset V) (hT : T ∈ F) : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun _ hxS hxT => ?_
    exact (Finset.mem_sdiff.mp (hS hxS)).2 (Finset.subset_biUnion_of_mem id hT hxT)
  have hSNotMem : S ∉ F := by
    intro hSF
    obtain ⟨x, hx⟩ := hSNonempty
    exact (Finset.disjoint_left.mp (hDisjoint S hSF)) hx hx
  have hInsertValid : valid (insert S F) := by
    constructor
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact ⟨hS.trans Finset.sdiff_subset, hSNonempty, hSBad⟩
      · exact hValid.1 T hT
    · intro T hT U hU hTU
      rcases Finset.mem_insert.mp hT with rfl | hTF
      · rcases Finset.mem_insert.mp hU with rfl | hUF
        · exact False.elim (hTU rfl)
        · exact hDisjoint U hUF
      · rcases Finset.mem_insert.mp hU with rfl | hUF
        · exact (hDisjoint T hTF).symm
        · exact hValid.2 T hTF U hUF hTU
  have hInsert : insert S F ∈ families := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hInsertValid⟩
    exact fun T hT => Finset.mem_powerset.mpr (hInsertValid.1 T hT).1
  have h := hMax _ hInsert
  rw [Finset.card_insert_of_notMem hSNotMem] at h
  omega

/-- With the earlier path layers fixed, a closing layer can only choose edges
from the complement of the reachability relation. If that complement is at
most a `θ` fraction of all endpoint pairs, its `k`-edge choices cost `θ^k`. -/
theorem closing_choices_le {V : Type*} (X Y exceptional : Finset V)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hExceptional : exceptional ⊆ X)
    (reachable : V → V → Prop) (q k : ℕ) (θ : ℝ)
    (hReach : ∀ x ∈ X, x ∉ exceptional → (Y.filter fun y => ¬ reachable x y).card ≤ q)
    (hFraction : (exceptional.card * Y.card + (X \ exceptional).card * q : ℝ) ≤
      θ * (X.card * Y.card)) :
    (((((X ×ˢ Y).filter fun xy => ¬ reachable xy.1 xy.2).powersetCard k).card) : ℝ) ≤
      θ ^ k * (Nat.choose (X.card * Y.card) k : ℝ) := by
  let allowed := (X ×ˢ Y).filter fun xy => ¬ reachable xy.1 xy.2
  let misses (x : V) := (Y.filter fun y => ¬ reachable x y).card
  have hRows : allowed.card = ∑ x ∈ X, misses x := by
    simp only [allowed, misses, Finset.card_filter, Finset.sum_product]
  have hCap : allowed.card ≤ exceptional.card * Y.card + (X \ exceptional).card * q := by
    have hDisjoint : Disjoint (X \ exceptional) exceptional := by
      exact Finset.disjoint_left.mpr fun _ hx he => (Finset.mem_sdiff.mp hx).2 he
    rw [hRows]
    calc
      _ = (∑ x ∈ X \ exceptional, misses x) + ∑ x ∈ exceptional, misses x := by
        rw [← Finset.sum_union hDisjoint, Finset.sdiff_union_of_subset hExceptional]
      _ ≤ (∑ _x ∈ X \ exceptional, q) + ∑ _x ∈ exceptional, Y.card := by
        apply add_le_add
        · exact Finset.sum_le_sum fun x hx =>
            hReach x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
        · exact Finset.sum_le_sum fun x _ => Finset.card_filter_le _ _
      _ = _ := by simp [add_comm]
  have hTotal : 0 < X.card * Y.card := Nat.mul_pos hX.card_pos hY.card_pos
  have hSubset : allowed.card ≤ X.card * Y.card := by
    simpa [allowed] using Finset.card_filter_le (X ×ˢ Y) (fun xy => ¬ reachable xy.1 xy.2)
  have hRatio : (allowed.card : ℝ) / (X.card * Y.card : ℝ) ≤ θ := by
    apply (div_le_iff₀ (by exact_mod_cast hTotal)).2
    exact (by exact_mod_cast hCap : (allowed.card : ℝ) ≤ _).trans hFraction
  change ((allowed.powersetCard k).card : ℝ) ≤ _
  rw [Finset.card_powersetCard]
  calc
    _ ≤ ((allowed.card : ℝ) / (X.card * Y.card : ℝ)) ^ k *
        (Nat.choose (X.card * Y.card) k : ℝ) := by
      simpa only [Nat.cast_mul] using choose_le_pow_ratio_mul_choose hSubset hTotal k
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hRatio k) (by positivity)

#print axioms choose_le_pow_ratio_mul_choose
#print axioms choose_neighborhood_support_le
#print axioms marked_neighborhood_choices_le
#print axioms exists_deletion_of_bad_group_bound
#print axioms closing_choices_le

end Erdos559.CycleCounting
