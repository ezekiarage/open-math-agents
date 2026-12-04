import CycleRegularSlicing
import Mathlib.Tactic.Ring

/-!
Regularity comparisons for the short-cycle counting input. The lower-regular
version of Conlon–Gowers–Samotij–Schacht, Theorem 2.1, applies without making
the different pairs have the same number of edges.
-/

namespace Erdos559.CycleCountingThinning

open CycleRegularSlicing
open scoped Classical

variable {V : Type*}

/-- Every sufficiently large subpair has density at least `d`. -/
def LowerRegular (G : SimpleGraph V) (ε d : ℝ) (X Y : Finset V) : Prop :=
  ∀ A ⊆ X, ∀ B ⊆ Y, ε * (X.card : ℝ) ≤ (A.card : ℝ) →
    ε * (Y.card : ℝ) ≤ (B.card : ℝ) → d ≤ (G.edgeDensity A B : ℝ)

/-- A dense sparse-regular pair is lower-regular at any weaker size threshold
with the density reduced by at most its regularity error. -/
theorem lowerRegular_of_sparseRegular {G : SimpleGraph V} {ε ε' γ p d : ℝ} {X Y : Finset V}
    (hreg : SparseRegular G ε p X Y) (hdensity : γ * p ≤ (G.edgeDensity X Y : ℝ))
    (hε : ε ≤ ε') (hd : d ≤ (γ - ε) * p) : LowerRegular G ε' d X Y := by
  intro A hA B hB hAs hBs
  have hdiff := (abs_le.mp (hreg A hA B hB
    ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hAs)
    ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hBs))).1
  linarith only [hd, hdensity, hdiff, sub_mul γ ε p]

private theorem interedges_subset_of_le {G H : SimpleGraph V} (hHG : H ≤ G)
    (X Y : Finset V) : H.interedges X Y ⊆ G.interedges X Y := by
  intro e he
  obtain ⟨hx, hy, hadj⟩ := (H.mem_interedges_iff).1 he
  exact (G.mem_interedges_iff).2 ⟨hx, hy, hHG hadj⟩

private theorem removed_interedges_mono {G H : SimpleGraph V} {X Y A B : Finset V}
    (hA : A ⊆ X) (hB : B ⊆ Y) :
    G.interedges A B \ H.interedges A B ⊆ G.interedges X Y \ H.interedges X Y := by
  intro e he
  obtain ⟨hG, hH⟩ := Finset.mem_sdiff.1 he
  obtain ⟨hx, hy, _⟩ := (G.mem_interedges_iff).1 hG
  refine Finset.mem_sdiff.2 ⟨G.interedges_mono hA hB hG, ?_⟩
  intro heH
  exact hH ((H.mem_interedges_iff).2 ⟨hx, hy, ((H.mem_interedges_iff).1 heH).2.2⟩)

private theorem density_loss {G H : SimpleGraph V} (hHG : H ≤ G) (A B : Finset V) :
    (G.edgeDensity A B : ℝ) - H.edgeDensity A B =
      ((G.interedges A B \ H.interedges A B).card : ℝ) / ((A.card : ℝ) * B.card) := by
  have hsub := interedges_subset_of_le hHG A B
  simp only [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
    Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div]

/-- Deleting at most `δ * ε² * p * |X| * |Y|` edges of an `(ε,p)`-regular
pair keeps it `(ε + δ,p)`-regular. The losses in a subpair and the full pair
are both between zero and `δ * p`. -/
theorem sparseRegular_of_small_edge_deletion {G H : SimpleGraph V} {ε δ p : ℝ} {X Y : Finset V}
    (hHG : H ≤ G) (hreg : SparseRegular G ε p X Y) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hdeleted : ((G.interedges X Y \ H.interedges X Y).card : ℝ) ≤
      δ * p * ((ε * (X.card : ℝ)) * (ε * (Y.card : ℝ)))) :
    SparseRegular H (ε + δ) p X Y := by
  have hloss (A B : Finset V) (hA : A ⊆ X) (hB : B ⊆ Y)
      (hAs : ε * (X.card : ℝ) ≤ (A.card : ℝ)) (hBs : ε * (Y.card : ℝ) ≤ (B.card : ℝ)) :
      0 ≤ (G.edgeDensity A B : ℝ) - H.edgeDensity A B ∧
        (G.edgeDensity A B : ℝ) - H.edgeDensity A B ≤ δ * p := by
    rw [density_loss hHG]
    refine ⟨by positivity, ?_⟩
    have hcard : ((G.interedges A B \ H.interedges A B).card : ℝ) ≤
        ((G.interedges X Y \ H.interedges X Y).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (removed_interedges_mono hA hB (G := G) (H := H))
    have hden : (ε * (X.card : ℝ)) * (ε * (Y.card : ℝ)) ≤ (A.card : ℝ) * B.card :=
      mul_le_mul hAs hBs (by positivity) (Nat.cast_nonneg _)
    rcases (show 0 ≤ (A.card : ℝ) * B.card by positivity).eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      positivity
    exact (div_le_iff₀ hz).2 <|
      hcard.trans (hdeleted.trans (mul_le_mul_of_nonneg_left hden (mul_nonneg hδ hp)))
  intro A hA B hB hAs hBs
  have hε' : ε ≤ ε + δ := by linarith
  have hAs' := (mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg X.card)).trans hAs
  have hBs' := (mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg Y.card)).trans hBs
  obtain ⟨hAlo, hAhi⟩ := hloss A B hA hB hAs' hBs'
  obtain ⟨hXlo, hXhi⟩ := hloss X Y (Finset.Subset.refl _) (Finset.Subset.refl _)
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hε₁) (mul_le_of_le_one_left (Nat.cast_nonneg _) hε₁)
  obtain ⟨hGlo, hGhi⟩ := abs_le.mp (hreg A hA B hB hAs' hBs')
  exact abs_le.mpr ⟨by linarith [add_mul ε δ p], by linarith [add_mul ε δ p]⟩

#print axioms lowerRegular_of_sparseRegular
#print axioms sparseRegular_of_small_edge_deletion

end Erdos559.CycleCountingThinning
