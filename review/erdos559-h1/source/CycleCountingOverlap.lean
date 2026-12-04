import CycleTwoDensity
import Mathlib.Data.Fintype.Order

/-!
The overlap estimate for a distinguished missing edge in the cycle case of
Conlon–Gowers–Samotij–Schacht, Lemma 2.3. Adding that edge to the shared
required edges gives a cycle subgraph whose 2-density bounds the overlap.
-/

open SimpleGraph
open scoped Classical

namespace Erdos559.CycleCountingOverlap

open CycleTwoDensity

/-- Positions at which the two canonical vertex choices agree. -/
def sharedPositions {L : ℕ} {V : Type*} (f g : Fin L → V) : Set (Fin L) :=
  {i | f i = g i}

/-- The required edges whose two endpoints agree in both choices. -/
def sharedRequired {L : ℕ} {V : Type*} (R : (cycleGraph L).Subgraph)
    (f g : Fin L → V) : (cycleGraph L).Subgraph :=
  R.induce (sharedPositions f g)

/-- In disjoint layers the required edge images coincide exactly on the
required edges whose corresponding endpoints agree. -/
theorem canonical_edge_overlap {L : ℕ} {V : Type*} (R : (cycleGraph L).Subgraph)
    {T : Fin L → Set V} (hT : Pairwise fun i j => Disjoint (T i) (T j))
    {f g : Fin L → V} (hf : ∀ i, f i ∈ T i) (hg : ∀ i, g i ∈ T i) :
    (Sym2.map f '' R.edgeSet) ∩ (Sym2.map g '' R.edgeSet) =
      Sym2.map f '' (sharedRequired R f g).edgeSet := by
  have sameIndex {i j : Fin L} (h : f i = g j) : i = j := by
    by_contra hij
    apply (Set.disjoint_left.mp (hT hij)) (hf i)
    rw [h]
    exact hg j
  have agreeEnds {a b c d : Fin L} (ha : f a = g c) (hb : f b = g d) :
      f a = g a ∧ f b = g b := by
    have hac := sameIndex ha
    have hbd := sameIndex hb
    subst c
    subst d
    exact ⟨ha, hb⟩
  ext e
  constructor
  · rintro ⟨⟨x, hx, hfx⟩, ⟨y, _hy, hgy⟩⟩
    induction x using Sym2.ind with | h a b =>
    induction y using Sym2.ind with | h c d =>
    have he : s(f a, f b) = s(g c, g d) := hfx.trans hgy.symm
    have hab : f a = g a ∧ f b = g b := by
      rcases (Sym2.mk_eq_mk_iff (p := (f a, f b)) (q := (g c, g d))).mp he with he | he <;>
        exact agreeEnds (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact ⟨s(a, b), ⟨hab.1, hab.2, hx⟩, hfx⟩
  · rintro ⟨x, hx, hfx⟩
    induction x using Sym2.ind with | h a b =>
    change (f a = g a) ∧ (f b = g b) ∧ R.Adj a b at hx
    refine ⟨⟨s(a, b), hx.2.2, hfx⟩, ⟨s(a, b), hx.2.2, ?_⟩⟩
    simpa only [Sym2.map_mk, ← hx.1, ← hx.2.1] using hfx

private theorem card_coe_edges {L : ℕ} (F : (cycleGraph L).Subgraph) :
    F.coe.edgeFinset.card = F.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← F.image_coe_edgeSet_coe]
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm

/-- Each additional shared edge costs at least the reciprocal cycle
2-density in shared positions beyond the two distinguished endpoints. -/
theorem canonical_overlap_exponent {L : ℕ} (hL : 3 ≤ L) {V : Type*}
    (R : (cycleGraph L).Subgraph) (f g : Fin L → V) {a b : Fin L}
    (hab : (cycleGraph L).Adj a b) (hMissing : ¬ R.Adj a b)
    (ha : f a = g a) (hb : f b = g b) :
    ((sharedRequired R f g).edgeSet.ncard : ℝ) ≤
      (((L : ℝ) - 1) / ((L : ℝ) - 2)) * ((sharedPositions f g).ncard - 2) := by
  let S := sharedPositions f g
  let F := sharedRequired R f g
  let J := F ⊔ (cycleGraph L).subgraphOfAdj hab
  change (F.edgeSet.ncard : ℝ) ≤ _ * ((S.ncard : ℝ) - 2)
  have hadd : ({a, b} : Set (Fin L)) ⊆ S := by
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact ha
    · rcases Set.mem_singleton_iff.mp hi with rfl
      exact hb
  have hJverts : J.verts = S := Set.union_eq_left.mpr hadd
  have hMissingF : s(a, b) ∉ F.edgeSet := fun h => hMissing h.2.2
  have hJedges : J.edgeSet.ncard = F.edgeSet.ncard + 1 := by
    dsimp only [J]
    rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton]
    exact Set.ncard_insert_of_notMem hMissingF
  have hEdges : J.coe.edgeFinset.card = F.edgeSet.ncard + 1 :=
    (card_coe_edges J).trans hJedges
  have hVerts : Fintype.card J.verts = S.ncard := by
    rw [Set.fintypeCard_eq_ncard, hJverts]
  have hTwo : 2 ≤ S.ncard := by
    simpa only [Set.ncard_pair hab.ne] using Set.ncard_mono hadd
  by_cases hThree : 3 ≤ S.ncard
  · have hBound : subgraphRatio J ≤ twoDensity (cycleGraph L) := by
      unfold twoDensity
      apply le_csSup
      · refine (Finite.bddAbove_range fun F : (cycleGraph L).Subgraph => subgraphRatio F).mono ?_
        rintro x ⟨F, _, rfl⟩
        exact ⟨F, rfl⟩
      · exact ⟨J, hVerts.symm ▸ hThree, rfl⟩
    have hThreeR : (3 : ℝ) ≤ S.ncard := by exact_mod_cast hThree
    rw [cycle_two_density hL, subgraphRatio, hEdges, hVerts, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_right] at hBound
    exact (div_le_iff₀ (by linarith : 0 < (S.ncard : ℝ) - 2)).mp hBound
  · have hEq : S.ncard = 2 := by omega
    have hSmall := J.coe.card_edgeFinset_le_card_choose_two
    rw [hEdges, hVerts, hEq] at hSmall
    have hZero : F.edgeSet.ncard = 0 := by
      norm_num at hSmall
      omega
    simp [hZero, hEq]

/-- At the cycle density threshold, the available choices for shared
positions compensate for the probability of the shared edges. -/
theorem one_le_overlap_scale {L s j : ℕ} (hL : 3 ≤ L)
    (hOverlap : (j : ℝ) ≤ (((L : ℝ) - 1) / ((L : ℝ) - 2)) * s)
    {m p : ℝ} (hm : 1 ≤ m) (hp : m ^ (-(((L : ℝ) - 2) / ((L : ℝ) - 1))) ≤ p) :
    1 ≤ m ^ s * p ^ j := by
  let a := ((L : ℝ) - 2) / ((L : ℝ) - 1)
  have hLR : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hmPos : 0 < m := by linarith
  have hLm1 : 0 < (L : ℝ) - 1 := by linarith
  have hLm2 : 0 < (L : ℝ) - 2 := by linarith
  have ha : 0 ≤ a := div_nonneg hLm2.le hLm1.le
  have hInv : a * (((L : ℝ) - 1) / ((L : ℝ) - 2)) = 1 := by
    dsimp [a]
    field_simp [hLm1.ne', hLm2.ne']
  have hExp : a * (j : ℝ) ≤ s := by
    calc
      _ ≤ a * ((((L : ℝ) - 1) / ((L : ℝ) - 2)) * s) :=
        mul_le_mul_of_nonneg_left hOverlap ha
      _ = _ := by rw [← mul_assoc, hInv, one_mul]
  have hPow : m ^ (-(a * (j : ℝ))) ≤ p ^ j := by
    rw [← neg_mul, Real.rpow_mul hmPos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hmPos.le _) hp j
  have hMono : m ^ (-(s : ℝ)) ≤ m ^ (-(a * (j : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hm (neg_le_neg hExp)
  have hScale : (m ^ s)⁻¹ ≤ p ^ j := by
    simpa only [Real.rpow_neg hmPos.le, Real.rpow_natCast] using hMono.trans hPow
  calc
    1 = m ^ s * (m ^ s)⁻¹ := (mul_inv_cancel₀ (pow_pos hmPos s).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)

/-- The resulting second-moment contribution stays at the no-overlap scale.
Here `v` counts the unconstrained positions and `e` the unconstrained edges
across the two copies, after identifying the two distinguished endpoints. -/
theorem overlap_contribution_le {L s j v e : ℕ} (hL : 3 ≤ L)
    (hOverlap : (j : ℝ) ≤ (((L : ℝ) - 1) / ((L : ℝ) - 2)) * s)
    (hsv : s ≤ v) (hje : j ≤ e) {m p : ℝ} (hm : 1 ≤ m)
    (hp : m ^ (-(((L : ℝ) - 2) / ((L : ℝ) - 1))) ≤ p) :
    m ^ (v - s) * p ^ (e - j) ≤ m ^ v * p ^ e := by
  have hm₀ : 0 ≤ m := by linarith
  have hp₀ : 0 ≤ p := (Real.rpow_nonneg hm₀ _).trans hp
  calc
    _ = (m ^ (v - s) * p ^ (e - j)) * 1 := by rw [mul_one]
    _ ≤ (m ^ (v - s) * p ^ (e - j)) * (m ^ s * p ^ j) :=
      mul_le_mul_of_nonneg_left (one_le_overlap_scale hL hOverlap hm hp) (by positivity)
    _ = (m ^ (v - s) * m ^ s) * (p ^ (e - j) * p ^ j) := mul_mul_mul_comm ..
    _ = _ := by rw [← pow_add, ← pow_add, Nat.sub_add_cancel hsv, Nat.sub_add_cancel hje]

/-- Bound the contribution of a canonical pair using the size of its actual
union of required edge images as the independent-edge probability exponent. -/
theorem canonical_pair_contribution_le {L : ℕ} (hL : 3 ≤ L) {V : Type*}
    (R : (cycleGraph L).Subgraph) {T : Fin L → Set V}
    (hT : Pairwise fun i j => Disjoint (T i) (T j))
    {f g : Fin L → V} (hf : ∀ i, f i ∈ T i) (hg : ∀ i, g i ∈ T i)
    {a b : Fin L} (hab : (cycleGraph L).Adj a b) (hMissing : ¬ R.Adj a b)
    (ha : f a = g a) (hb : f b = g b) {m p : ℝ} (hm : 1 ≤ m)
    (hp : m ^ (-(((L : ℝ) - 2) / ((L : ℝ) - 1))) ≤ p) :
    m ^ (2 * L - (sharedPositions f g).ncard) *
      p ^ ((Sym2.map f '' R.edgeSet) ∪ (Sym2.map g '' R.edgeSet)).ncard ≤
      m ^ (2 * L - 2) * p ^ (2 * R.edgeSet.ncard) := by
  let S := sharedPositions f g
  let E₁ := Sym2.map f '' R.edgeSet
  let E₂ := Sym2.map g '' R.edgeSet
  let j := (sharedRequired R f g).edgeSet.ncard
  let s := S.ncard - 2
  change m ^ (2 * L - S.ncard) * p ^ (E₁ ∪ E₂).ncard ≤ _
  have map_injective (w : Fin L → V) (hw : ∀ i, w i ∈ T i) :
      Function.Injective (Sym2.map w) := by
    apply Sym2.map.injective
    intro i k heq
    by_contra hik
    refine (Set.disjoint_left.mp (hT hik)) (hw i) ?_
    rw [heq]
    exact hw k
  have hEdges₁ : E₁.ncard = R.edgeSet.ncard := Set.ncard_image_of_injective _ (map_injective f hf)
  have hEdges₂ : E₂.ncard = R.edgeSet.ncard := Set.ncard_image_of_injective _ (map_injective g hg)
  have hInter : (E₁ ∩ E₂).ncard = j := by
    change ((Sym2.map f '' R.edgeSet) ∩ (Sym2.map g '' R.edgeSet)).ncard = _
    rw [canonical_edge_overlap R hT hf hg]
    exact Set.ncard_image_of_injective _ (map_injective f hf)
  have hEdges : (E₁ ∪ E₂).ncard + j = 2 * R.edgeSet.ncard := by
    have h := Set.ncard_union_add_ncard_inter E₁ E₂
      ((Set.toFinite R.edgeSet).image _) ((Set.toFinite R.edgeSet).image _)
    rw [hInter, hEdges₁, hEdges₂] at h
    omega
  have hS2 : 2 ≤ S.ncard := by
    have h : ({a, b} : Set (Fin L)) ⊆ S :=
      Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩
    simpa only [Set.ncard_pair hab.ne] using Set.ncard_mono h
  have hSL : S.ncard ≤ L := by
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
      Set.ncard_mono (Set.subset_univ S)
  have hExp : (j : ℝ) ≤ (((L : ℝ) - 1) / ((L : ℝ) - 2)) * s := by
    simpa only [s, j, S, Nat.cast_sub hS2, Nat.cast_ofNat] using
      canonical_overlap_exponent hL R f g hab hMissing ha hb
  have hV : 2 * L - S.ncard = (2 * L - 2) - s := by dsimp [s]; omega
  have hE : (E₁ ∪ E₂).ncard = 2 * R.edgeSet.ncard - j := by omega
  have hsV : s ≤ 2 * L - 2 := by dsimp [s]; omega
  rw [hV, hE]
  exact overlap_contribution_le hL hExp hsV (by omega) hm hp

#print axioms canonical_edge_overlap
#print axioms canonical_overlap_exponent
#print axioms one_le_overlap_scale
#print axioms overlap_contribution_le
#print axioms canonical_pair_contribution_le

end Erdos559.CycleCountingOverlap
