import CycleCommonNeighborTail
import CycleCommonNeighborUniform

/-!
The uniform concentration estimate for disjoint two-vertex anchor families
in Conlon–Nenadov–Trujić Lemma 3.1. The count includes all vertices.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical ENNReal

namespace Erdos559.CycleCommonNeighborFullUniform

open Erdos559.CycleCommonNeighborTail Erdos559.CycleCommonNeighborUniform

/-- Count vertices in the union of the common neighborhoods of a family. -/
noncomputable def commonUnionCount {V ι : Type*} [Fintype V] [Fintype ι]
    (anchors : ι → Finset V) (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun w : V => ∃ i, ∀ a ∈ anchors i, G.Adj a w).card

/-- The window allows a disjoint family with at most `δ/p²` pairs.
It also includes every singleton family, including at the higher densities. -/
def Eligible {N : ℕ} (p : I) (δ : ℝ) (F : Finset (Finset (Fin N))) : Prop :=
  (↑F : Set (Finset (Fin N))).PairwiseDisjoint id ∧
    (F.card = 1 ∨ (F.card : ℝ) * (p : ℝ)^2 ≤ δ)

def badFamily {N : ℕ} (p : I) (δ : ℝ) (F : Finset (Finset (Fin N))) :
    Set (SimpleGraph (Fin N)) :=
  {G | let M := (F.card : ℝ) * (N : ℝ) * (p : ℝ)^2
    let C : ℝ := commonUnionCount (fun A : F => A.val) G
    C < (1 - δ) * M ∨ (1 + δ) * M < C}

private theorem singleton_window (N : ℕ) {x δ : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hN : 2 ≤ N)
    (hVertices : 2 ≤ (δ / 8) * ((N : ℝ) * x)) :
    let M := (N : ℝ) * x
    let m := (1 - (1 - x)^1) * ((N - 1*2 : ℕ) : ℝ)
    (1 - δ) * M ≤ (1 - δ/4) * m ∧
      (1 + δ/4) * m + ((1*2 : ℕ) : ℝ) ≤ (1 + δ) * M ∧ M/4 ≤ m := by
  let M := (N : ℝ) * x
  let m := (1 - (1 - x)^1) * ((N - 1*2 : ℕ) : ℝ)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg N) hx₀
  have hm : m = M - 2*x := by
    dsimp [m, M]
    rw [show N - 1*2 = N - 2 by simp, Nat.cast_sub hN]
    push_cast
    ring
  have hlo : (1 - δ/8) * M ≤ m := by
    rw [hm]
    nlinarith only [hVertices, hx₁]
  have hhi : m ≤ M := by rw [hm]; linarith
  have hl : (1 - δ) * M ≤ (1 - δ/4) * m := by
    calc
      _ ≤ ((1 - δ/4) * (1 - δ/8)) * M :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg δ, hδ₀]) hM
      _ = (1 - δ/4) * ((1 - δ/8) * M) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by linarith)
  have hu : (1 + δ/4) * m + 2 ≤ (1 + δ) * M := by
    calc
      _ ≤ (1 + δ/4) * M + (δ/8) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity)) hVertices
      _ ≤ _ := by nlinarith only [mul_nonneg hδ₀ hM]
  have hq : M/4 ≤ m := by
    calc
      _ = (1/4) * M := by ring
      _ ≤ (1 - δ/8) * M := mul_le_mul_of_nonneg_right (by linarith) hM
      _ ≤ _ := hlo
  refine ⟨hl, ?_, hq⟩
  change (1 + δ/4) * m + ((1*2 : ℕ) : ℝ) ≤ (1 + δ) * M
  rw [show ((1*2 : ℕ) : ℝ) = 2 by norm_num]
  exact hu

set_option maxHeartbeats 1400000 in
/-- Fixed-family full-count probability bound, with rate linear in its size. -/
theorem badFamily_measure {N : ℕ} (p : I) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hVertices : 2 ≤ (δ / 8) * ((N : ℝ) * (p : ℝ)^2))
    (F : Finset (Finset (Fin N))) (hF : Eligible p δ F)
    (hsize : ∀ A ∈ F, A.card = 2) :
    (SimpleGraph.binomialRandom (Fin N) p).real (badFamily p δ F) ≤
      2 * Real.exp (-((F.card : ℝ) * ((δ^2/256) * ((N : ℝ) * (p : ℝ)^2)))) := by
  let μ := SimpleGraph.binomialRandom (Fin N) p
  let anchors (A : F) : Finset (Fin N) := A.val
  let S := outsideCandidates anchors
  let x := (p : ℝ)^2
  let M := (F.card : ℝ) * (N : ℝ) * x
  let m := (1 - (1 - x)^F.card) * ((N - F.card*2 : ℕ) : ℝ)
  let γ := δ / 4
  have hx₀ : 0 ≤ x := sq_nonneg _
  have hx₁ : x ≤ 1 := pow_le_one₀ p.property.1 p.property.2
  have ha (A : F) : (anchors A).card = 2 := hsize A.val A.property
  have hpair : Pairwise fun A B : F => Disjoint (anchors A) (anchors B) := by
    intro A B hAB
    exact hF.1 A.property B.property (fun e => hAB (Subtype.ext e))
  have hB : (anchorUnion anchors).card = F.card*2 := by
    simpa only [Fintype.card_coe] using card_anchorUnion anchors 2 ha hpair
  have hcap : F.card*2 ≤ N := calc
    _ = (anchorUnion anchors).card := hB.symm
    _ ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    _ = N := Fintype.card_fin N
  have hwindow : (1 - δ) * M ≤ (1 - γ) * m ∧
      (1 + γ) * m + ((F.card*2 : ℕ) : ℝ) ≤ (1 + δ) * M ∧ M/4 ≤ m := by
    rcases hF.2 with hk | hw
    · have hN : 2 ≤ N := by simpa [hk] using hcap
      dsimp only [M, γ, m]
      rw [hk, Nat.cast_one, one_mul]
      exact singleton_window N hx₀ hx₁ hδ₀ hδ₁ hN hVertices
    · exact mean_window N F.card 2 hx₀ hx₁ hδ₀ hδ₁ hw hVertices hcap
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ₁ : γ ≤ 1 := by dsimp [γ]; linarith
  let Q := 1 - ∏ A : F, (1 - (p : ℝ)^(anchors A).card)
  have hS : (S.card : ℝ) = ((N - F.card*2 : ℕ) : ℝ) := by
    change (((outsideCandidates anchors).card : ℕ) : ℝ) = _
    rw [card_outsideCandidates, hB, Fintype.card_fin]
  have hm : Q * (S.card : ℝ) = m := by
    have hQ : Q = 1 - (1 - x)^F.card := by
      simp only [Q, ha, x, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    dsimp only [m]
    rw [hQ, hS]
  let L : Set (SimpleGraph (Fin N)) :=
    {G | (outsideCommonNeighborCount anchors G : ℝ) ≤ (1 - γ) * m}
  let U : Set (SimpleGraph (Fin N)) :=
    {G | (1 + γ) * m ≤ (outsideCommonNeighborCount anchors G : ℝ)}
  obtain ⟨hl, hu⟩ := commonNeighbor_union_tails p anchors hpair S γ hγ hγ₁
  change μ.real {G | (outsideCommonNeighborCount anchors G : ℝ) ≤
      (1 - γ) * (Q * (S.card : ℝ))} ≤ Real.exp (-(γ^2 / 4) * (Q * (S.card : ℝ))) at hl
  change μ.real {G | (1 + γ) * (Q * (S.card : ℝ)) ≤
      (outsideCommonNeighborCount anchors G : ℝ)} ≤
    Real.exp (-(γ^2 / 4) * (Q * (S.card : ℝ))) at hu
  rw [hm] at hl hu
  have hsub : badFamily p δ F ⊆ L ∪ U := by
    intro G hG
    obtain ⟨hbelow, habove⟩ := compare_outside_total anchors G 2 ha hpair
    have hc₁ : (outsideCommonNeighborCount anchors G : ℝ) ≤ (commonUnionCount anchors G : ℝ) := by
      exact_mod_cast hbelow
    have hc₂ : (commonUnionCount anchors G : ℝ) ≤
        (outsideCommonNeighborCount anchors G : ℝ) + ((F.card*2 : ℕ) : ℝ) := by
      have hn : commonUnionCount anchors G ≤ outsideCommonNeighborCount anchors G + F.card*2 := by
        simpa only [Fintype.card_coe, commonUnionCount] using habove
      exact_mod_cast hn
    change (commonUnionCount anchors G : ℝ) < (1 - δ) * M ∨
      (1 + δ) * M < (commonUnionCount anchors G : ℝ) at hG
    rcases hG with hG | hG
    · exact Or.inl (hc₁.trans (hG.le.trans hwindow.1))
    · exact Or.inr (by change (1 + γ) * m ≤ _; linarith only [hwindow.2.1, hG, hc₂])
  let A := (δ^2/256) * ((N : ℝ) * (p : ℝ)^2)
  have hexp : (F.card : ℝ) * A ≤ (γ^2/4) * m := by
    calc
      _ = (γ^2/4) * (M/4) := by dsimp [A, γ, M, x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwindow.2.2 (by positivity)
  change μ.real (badFamily p δ F) ≤ 2 * Real.exp (-((F.card : ℝ) * A))
  calc
    _ ≤ μ.real (L ∪ U) := measureReal_mono hsub
    _ ≤ μ.real L + μ.real U := measureReal_union_le _ _
    _ ≤ Real.exp (-(γ^2 / 4) * m) + Real.exp (-(γ^2 / 4) * m) := add_le_add hl hu
    _ = 2 * Real.exp (-(γ^2 / 4) * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hexp])) (by norm_num)

/-- A graph in this event obeys the full-count relative window for every
eligible disjoint family of pairs. -/
def goodGraphs {N : ℕ} (p : I) (δ : ℝ) : Set (SimpleGraph (Fin N)) :=
  {G | ∀ F, Eligible p δ F → F.Nonempty → (∀ P ∈ F, P.card = 2) → G ∉ badFamily p δ F}

/-- The simultaneous good event has failure probability at most one eighth. -/
theorem badGraphs_measure_le {N : ℕ} (hN : 3 ≤ N) (p : I) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hVertices : 2 ≤ (δ / 8) * ((N : ℝ) * (p : ℝ)^2))
    (hLog : 5 * Real.log (N : ℝ) ≤ (δ^2/256) * ((N : ℝ) * (p : ℝ)^2)) :
    SimpleGraph.binomialRandom (Fin N) p (goodGraphs p δ)ᶜ ≤ 1 / 8 := by
  refine (measure_mono ?_).trans (measure_pair_family_union_le_one_eighth_of_exp
    (SimpleGraph.binomialRandom (Fin N) p) hN hLog (Eligible p δ) (badFamily p δ) ?_)
  · intro G hG
    by_contra hbad
    apply hG
    intro F hF hne hsize hmem
    exact hbad (Set.mem_iUnion₂.mpr ⟨F, ⟨hF, hne, hsize⟩, hmem⟩)
  · intro F hF _ hsize
    exact badFamily_measure p hδ₀ hδ₁ hVertices F hF hsize

#print axioms badFamily_measure
#print axioms badGraphs_measure_le

end Erdos559.CycleCommonNeighborFullUniform
