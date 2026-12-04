import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The sparse regularity slicing step in Conlon–Nenadov–Trujić,
arXiv:2110.01897v2, Lemma 3.4, as used for the cycle lists in Lemma 4.2.
The density is the real cast of Mathlib's edge density, as in the nested hypothesis.
-/

namespace Erdos559.CycleRegularSlicing

open scoped Classical

variable {V : Type*}

/-- Sparse regularity in the form used for the prescribed cycle lists. -/
def SparseRegular (G : SimpleGraph V) (ε p : ℝ) (X Y : Finset V) : Prop :=
  ∀ A ⊆ X, ∀ B ⊆ Y, ε * (X.card : ℝ) ≤ (A.card : ℝ) →
    ε * (Y.card : ℝ) ≤ (B.card : ℝ) →
    |(G.edgeDensity A B : ℝ) - G.edgeDensity X Y| ≤ ε * p

/-- Slicing with separate bounds for the size threshold and density error. -/
theorem slice (G : SimpleGraph V) {ε ε' ρ p : ℝ}
    (hε : 0 ≤ ε) (hp : 0 ≤ p) (hρε : ε ≤ ρ) (hthreshold : ε ≤ ε' * ρ)
    (herror : 2 * ε ≤ ε') {X Y X' Y' : Finset V}
    (hreg : SparseRegular G ε p X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (hXsize : ρ * (X.card : ℝ) ≤ (X'.card : ℝ))
    (hYsize : ρ * (Y.card : ℝ) ≤ (Y'.card : ℝ)) :
    |(G.edgeDensity X' Y' : ℝ) - G.edgeDensity X Y| ≤ ε * p ∧
      SparseRegular G ε' p X' Y' := by
  have hε' : 0 ≤ ε' := by linarith
  have card_mul {a b : ℕ} (h : ρ * (a : ℝ) ≤ (b : ℝ)) : ε * (a : ℝ) ≤ (b : ℝ) :=
    (mul_le_mul_of_nonneg_right hρε (Nat.cast_nonneg a)).trans h
  have card_lift {a b c : ℕ} (h₁ : ρ * (a : ℝ) ≤ (b : ℝ))
      (h₂ : ε' * (b : ℝ) ≤ (c : ℝ)) : ε * (a : ℝ) ≤ (c : ℝ) := by
    calc
      ε * (a : ℝ) ≤ (ε' * ρ) * (a : ℝ) :=
        mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg a)
      _ = ε' * (ρ * (a : ℝ)) := mul_assoc _ _ _
      _ ≤ ε' * (b : ℝ) := mul_le_mul_of_nonneg_left h₁ hε'
      _ ≤ (c : ℝ) := h₂
  have hnear := hreg X' hX Y' hY (card_mul hXsize) (card_mul hYsize)
  refine ⟨hnear, ?_⟩
  intro A hA B hB hAsize hBsize
  have hAB := hreg A (hA.trans hX) B (hB.trans hY)
    (card_lift hXsize hAsize) (card_lift hYsize hBsize)
  calc
    |(G.edgeDensity A B : ℝ) - G.edgeDensity X' Y'| ≤
        |(G.edgeDensity A B : ℝ) - G.edgeDensity X Y| +
          |(G.edgeDensity X' Y' : ℝ) - G.edgeDensity X Y| := by
      have h := abs_sub_le (G.edgeDensity A B : ℝ) (G.edgeDensity X Y : ℝ)
        (G.edgeDensity X' Y' : ℝ)
      rw [abs_sub_comm (G.edgeDensity X Y : ℝ) (G.edgeDensity X' Y' : ℝ)] at h
      exact h
    _ ≤ ε * p + ε * p := add_le_add hAB hnear
    _ = (2 * ε) * p := by ring
    _ ≤ ε' * p := mul_le_mul_of_nonneg_right herror hp

/-- The parameter loss in Lemma 3.4, together with a lower density bound. -/
theorem slice_fraction (G : SimpleGraph V) {ε ρ p γ : ℝ}
    (hε : 0 ≤ ε) (hp : 0 ≤ p) (hρε : ε ≤ ρ) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    {X Y X' Y' : Finset V} (hreg : SparseRegular G ε p X Y)
    (hdensity : γ * p ≤ (G.edgeDensity X Y : ℝ)) (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (hXsize : ρ * (X.card : ℝ) ≤ (X'.card : ℝ))
    (hYsize : ρ * (Y.card : ℝ) ≤ (Y'.card : ℝ)) :
    (γ - ε) * p ≤ (G.edgeDensity X' Y' : ℝ) ∧ SparseRegular G (ε / ρ) p X' Y' := by
  have hthreshold : ε ≤ (ε / ρ) * ρ := by rw [div_mul_cancel₀ _ hρ.ne']
  have herror : 2 * ε ≤ ε / ρ := by
    apply (le_div_iff₀ hρ).2
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hρhalf)]
  obtain ⟨hnear, hslice⟩ :=
    slice G hε hp hρε hthreshold herror hreg hX hY hXsize hYsize
  exact ⟨by linarith [(abs_le.mp hnear).1], hslice⟩

/-- Applying the slicing estimate to every consecutive pair in a cycle. -/
theorem slice_cycle (G : SimpleGraph V) {L : ℕ} [NeZero L]
    {ε ρ p γ : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p) (hρε : ε ≤ ρ) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    {T U : Fin L → Finset V}
    (hreg : ∀ i, γ * p ≤ (G.edgeDensity (T i) (T (i + 1)) : ℝ) ∧
      SparseRegular G ε p (T i) (T (i + 1)))
    (hU : ∀ i, U i ⊆ T i ∧ ρ * ((T i).card : ℝ) ≤ ((U i).card : ℝ)) :
    ∀ i, (γ - ε) * p ≤ (G.edgeDensity (U i) (U (i + 1)) : ℝ) ∧
      SparseRegular G (ε / ρ) p (U i) (U (i + 1)) :=
  fun i => slice_fraction G hε hp hρε hρ hρhalf (hreg i).2 (hreg i).1
    (hU i).1 (hU (i + 1)).1 (hU i).2 (hU (i + 1)).2

#print axioms slice
#print axioms slice_fraction
#print axioms slice_cycle

end Erdos559.CycleRegularSlicing
