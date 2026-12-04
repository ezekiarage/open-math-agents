import CycleLongGeometry
import CyclePreparedArms

/-!
Choose one good root for both reserved arms and restrict the two middle
endpoint lists to their reachable vertices.
-/

open scoped Classical

namespace Erdos559.CycleMiddleProfile

open CyclePathClosure CycleLongClosure CycleLongGeometry CyclePreparedArms

variable {V : Type*} {a b c L : ℕ}

/-- The original middle positions, with both endpoint lists restricted to
vertices reachable from the same root. -/
structure MiddleProfile (G : SimpleGraph V) (ℓ m : ℕ)
    (hL : (a + 1) + (b + 1) + (c + 1) = L) (T : Fin L → Finset V) where
  B : Fin (b + 1) → Finset V
  sub : ∀ i, B i ⊆ T (middleIndex hL i)
  retain : ∀ i, (m : ℝ) ≤ (16 * ℓ : ℝ) * (B i).card
  root : V
  leftReach : Finset V
  rightReach : Finset V
  leftReserve : Set V
  rightReserve : Set V
  disjoint : Disjoint leftReserve rightReserve
  avoid : ∀ i, ∀ v ∈ B i, v ∉ leftReserve ∧ v ∉ rightReserve
  startReach : B 0 ⊆ leftReach
  endReach : B (Fin.last b) ⊆ rightReach
  leftArm : ∀ x ∈ leftReach, ∃ f : Fin (a + 2) ↪ V,
    f 0 = root ∧ f (Fin.last (a + 1)) = x ∧ Along G f ∧
    (∀ i, f i ∈ T (leftIndex hL i)) ∧ ∀ i : Fin (a + 1), f i.castSucc ∈ leftReserve
  rightArm : ∀ y ∈ rightReach, ∃ f : Fin (c + 3) ↪ V,
    f 0 = root ∧ f (Fin.last (c + 2)) = y ∧ Along G f ∧
    (∀ i, f i ∈ T (rightIndex hL i)) ∧ ∀ i : Fin (c + 1), f (rightInterior i) ∈ rightReserve

theorem middle_profile_of_prepared_arms [NeZero L]
    (G : SimpleGraph V) (ℓ m : ℕ) {ε : ℝ}
    (hε : ε ≤ 1 / 4) (hm : 0 < m) (hb : 0 < b)
    (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (T U : Fin L → Finset V)
    (hU : ∀ i, U i ⊆ T i ∧ m ≤ 8 * ℓ * (U i).card)
    (hdis : ∀ i ∈ reservedIndices hL, ∀ j, i ≠ j → Disjoint (U i) (U j))
    (left : PreparedArm G ε (U ∘ leftIndex hL))
    (right : PreparedArm G ε (U ∘ rightIndex hL)) :
    Nonempty (MiddleProfile G ℓ m hL T) := by
  have hrootSame : (U ∘ leftIndex hL) 0 = (U ∘ rightIndex hL) 0 := by
    simp only [Function.comp_apply, leftIndex_zero, rightIndex_zero]
  have hne : ((U ∘ leftIndex hL) 0).Nonempty := by
    apply Finset.card_pos.mp
    have := (hU (leftIndex hL 0)).2
    change 0 < (U (leftIndex hL 0)).card
    by_contra! h
    rw [Nat.le_zero.mp h, mul_zero] at this
    omega
  obtain ⟨root, hrootl, hrootr⟩ :=
    common_prepared_root left right hrootSame hne (by linarith)
  let LR := left.endpoints root
  let RR := right.endpoints root
  let LS : Set V := ⋃ i : Fin (a + 1), (U (leftIndex hL i.castSucc) : Set V)
  let RS : Set V := ⋃ i : Fin (c + 1), (U (rightIndex hL (rightInterior i)) : Set V)
  let B (i : Fin (b + 1)) :=
    if i = 0 then LR else if i = Fin.last b then RR else U (middleIndex hL i)
  have hlam : (Fin.last b : Fin (b + 1)) ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  have hB0 : B 0 = LR := by simp [B]
  have hBlast : B (Fin.last b) = RR := by simp [B, hlam]
  have hsubset (i : Fin (b + 1)) : B i ⊆ U (middleIndex hL i) := by
    by_cases h0 : i = 0
    · subst i
      rw [hB0]
      simpa only [LR, Function.comp_apply, leftIndex_endpoint] using left.endpointSubset root hrootl
    · by_cases hl : i = Fin.last b
      · subst i
        rw [hBlast]
        simpa only [RR, Function.comp_apply, rightIndex_endpoint] using right.endpointSubset root hrootr
      · simp only [B, if_neg h0, if_neg hl, Finset.Subset.rfl]
  have hcard (i : Fin (b + 1)) :
      ((U (middleIndex hL i)).card : ℝ) / 2 ≤ ((B i).card : ℝ) := by
    by_cases h0 : i = 0
    · subst i
      have hh := left.endpointSize root hrootl
      simp only [Function.comp_apply, leftIndex_endpoint] at hh
      rw [hB0]
      dsimp only [LR]
      nlinarith only [hh, mul_nonneg (show 0 ≤ 1 / 2 - 2 * ε by linarith)
        (Nat.cast_nonneg (U (middleIndex hL 0)).card)]
    · by_cases hl : i = Fin.last b
      · subst i
        have hh := right.endpointSize root hrootr
        simp only [Function.comp_apply, rightIndex_endpoint] at hh
        rw [hBlast]
        dsimp only [RR]
        nlinarith only [hh, mul_nonneg (show 0 ≤ 1 / 2 - 2 * ε by linarith)
          (Nat.cast_nonneg (U (middleIndex hL (Fin.last b))).card)]
      · simp only [B, if_neg h0, if_neg hl]
        linarith only [Nat.cast_nonneg (α := ℝ) (U (middleIndex hL i)).card]
  refine ⟨⟨B, fun i => (hsubset i).trans (hU _).1, ?_, root, LR, RR, LS, RS,
    ?_, ?_, by rw [hB0], by rw [hBlast], ?_, ?_⟩⟩
  · intro i
    have h := (hU (middleIndex hL i)).2
    have hc : (m : ℝ) ≤ 8 * (ℓ : ℝ) * ((U (middleIndex hL i)).card : ℝ) := by
      exact_mod_cast h
    have hs := mul_le_mul_of_nonneg_left (hcard i) (show (0 : ℝ) ≤ 16 * ℓ by positivity)
    linarith only [hc, hs]
  · apply Set.disjoint_left.mpr
    intro v hvL hvR
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hvL
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvR
    exact Finset.disjoint_left.mp (hdis _ (left_protected hL _) _ (left_interior_ne_right hL i j)) hi hj
  · intro i v hv
    have huv := hsubset i hv
    constructor
    · intro hvL
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvL
      exact Finset.disjoint_left.mp
        (hdis _ (left_protected hL _) _ (left_interior_ne_middle hL j i)) hj huv
    · intro hvR
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvR
      exact Finset.disjoint_left.mp
        (hdis _ (right_protected hL _) _ (right_interior_ne_middle hL j i)) hj huv
  · intro x hx
    obtain ⟨f, h0, hlast, hmem, hedge⟩ := left.path root hrootl x hx
    exact ⟨f, h0, hlast, along_of_ordered_edges G f hedge, fun i => (hU _).1 (hmem i),
      fun i => Set.mem_iUnion.mpr ⟨i, hmem i.castSucc⟩⟩
  · intro y hy
    obtain ⟨f, h0, hlast, hmem, hedge⟩ := right.path root hrootr y hy
    exact ⟨f, h0, hlast, along_of_ordered_edges G f hedge, fun i => (hU _).1 (hmem i),
      fun i => Set.mem_iUnion.mpr ⟨i, hmem (rightInterior i)⟩⟩

#print axioms middle_profile_of_prepared_arms

end Erdos559.CycleMiddleProfile
