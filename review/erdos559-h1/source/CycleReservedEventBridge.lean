import CycleEmbeddingReduction
import CycleArmColumnCap

/-!
The uniform ambient event for the long-cycle case. When the original list
profile exists, its list size puts the density inside the column estimate.
-/

open Filter MeasureTheory unitInterval
open scoped Classical

namespace Erdos559.CycleReservedEventBridge

open CycleArmColumnCap CycleEmbedding CyclePathClosure CycleRegularSlicing

/-- The deterministic input for the long-cycle case on a good ambient graph. -/
def DeterministicReservedPathInput : Prop :=
  ∀ (ℓ : ℕ) (η γ : ℝ), 5 ≤ ℓ → 1 < η * (4 * ℓ - 6) → 0 < γ →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε α : ℝ), 0 < ε → ε ≤ ε₀ → 0 < α →
  ∃ b δ β : ℝ, 0 < b ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < β ∧ β ≤ α / 4 ∧
  ∀ᶠ N : ℕ in atTop, ∀ (p : I), (N : ℝ) ^ (-1 / 2 + η) ≤ (p : ℝ) →
    0 < N → ⌈α * N * p⌉₊ ≤ N →
    ∀ A ∈ longGood p δ β, ∀ G ≤ A, ∀ (L : ℕ) [NeZero L], 4 * ℓ < L → (L : ℝ) ≤ b * N →
    ∀ (u : Fin L → Fin N) (T : Fin L → Finset (Fin N)),
    (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
    (∀ i, (T i).card = ⌈α * N * p⌉₊ ∧ T i ⊆ Finset.univ.filter (G.Adj (u i))) →
    (∀ i, Disjoint (T i) (T (i+1)) ∧ u i ∉ T (i+1) ∧ u (i+1) ∉ T i) →
    (∀ i, γ * p ≤ (G.edgeDensity (T i) (T (i + 1)) : ℝ) ∧
      SparseRegular G ε p (T i) (T (i + 1))) →
    Nonempty (ReservedArmsPath G ℓ T)

/-- A deterministic construction on the ambient event supplies the exact
uniform probabilistic input used by the H1 reduction. -/
theorem reservedPathInput_of_deterministic
    (construct : DeterministicReservedPathInput) : ReservedPathInput := by
  intro ℓ η γ hℓ hscale hγ
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hη : 0 < η := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ 4 * (ℓ : ℝ) - 6)
    linarith
  obtain ⟨ε₀, hε₀, inputs⟩ := construct ℓ η γ hℓ hscale hγ
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε α hε hsmall hα
  obtain ⟨b, δ, β, hb, hδ, hδ₁, hβ, hβα, profiles⟩ := inputs ε α hε hsmall hα
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 profiles
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_long_profile_failure_le η δ β hη hδ hδ₁ hβ)
  refine ⟨b, max 1 (max N₁ N₂), hb, ?_⟩
  intro N hN
  have hNpos : 0 < N := (le_max_left 1 (max N₁ N₂)).trans hN
  have hlarge : max N₁ N₂ ≤ N := (le_max_right 1 (max N₁ N₂)).trans hN
  refine ⟨fun p => longProfileGood p δ β, ?_⟩
  intro p hpow
  refine ⟨hN₂ N ((le_max_right N₁ N₂).trans hlarge) p hpow, ?_⟩
  intro A hA G hGA L _ hL hLength u T hrep hlists hsep hreg
  have hsize : ⌈α * N * p⌉₊ ≤ (T 0).card := (hlists 0).1.ge
  have hfit : ⌈α * N * p⌉₊ ≤ N := hsize.trans (by simpa using Finset.card_le_univ (T 0))
  exact hN₁ N ((le_max_left N₁ N₂).trans hlarge) p hpow hNpos hfit A
    (longGood_of_profile hNpos p hβα hsize hA) G hGA L hL hLength u T hrep hlists hsep hreg

/-- The remaining short-cycle counting input and the deterministic
long-cycle construction together prove the nested target H1. -/
theorem nested_h1_of_counting_and_deterministic_long
    (counting : BoundedCountingInput) (long : DeterministicReservedPathInput) :
    OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H1 :=
  nested_h1_of_ambient_events counting (reservedPathInput_of_deterministic long)

#print axioms reservedPathInput_of_deterministic
#print axioms nested_h1_of_counting_and_deterministic_long

end Erdos559.CycleReservedEventBridge
