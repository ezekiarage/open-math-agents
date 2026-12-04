import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
import CycleDensityThreshold
import CycleDisjointLists
import CyclePathClosure
import CycleRegularSlicing

/-!
The split in Conlon–Nenadov–Trujić, Lemma 4.2
(https://arxiv.org/html/2110.01897v2#S4). The bounded branch needs the
ambient counting event from Lemma 3.7. The long branch needs two arms from
one root and the first-free-bucket path between their reachable endpoints.
-/

open Filter MeasureTheory unitInterval
open scoped Classical

namespace Erdos559.CycleEmbedding

open CycleDensity CycleDisjointLists CyclePathClosure CycleRegularSlicing

/-- The sparse counting event, simultaneously for the finitely many short
cycle lengths. The power cutoff uses the smallest length in the range. -/
def BoundedCounting (ℓ N : ℕ) (p ε γ K : ℝ) (A : SimpleGraph (Fin N)) : Prop :=
  ∀ G ≤ A, ∀ (L : ℕ) [NeZero L], ℓ ≤ L → L ≤ 4 * ℓ →
    ∀ (m : ℕ), K ≤ p * (m : ℝ) ^ (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)) →
    K * Real.log N ≤ m * p →
    ∀ (U : Fin L → Finset (Fin N)), (∀ i, (U i).card = m) →
    Pairwise (fun i j => Disjoint (U i) (U j)) →
    (∀ i, γ * p ≤ (G.edgeDensity (U i) (U (i + 1)) : ℝ) ∧
      SparseRegular G ε p (U i) (U (i + 1))) →
    ∃ f : Fin L → Fin N, (∀ i, f i ∈ U i) ∧ ∀ i, G.Adj (f i) (f (i + 1))

/-- The still-unproved random counting input. -/
def BoundedCountingInput : Prop :=
  ∀ (ℓ : ℕ) (η γ : ℝ), 5 ≤ ℓ → 1 < η * (4 * ℓ - 6) → 0 < γ →
  ∃ (ε K : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < K ∧ ∀ N ≥ N₀,
  ∃ E : I → Set (SimpleGraph (Fin N)), ∀ (p : I), (N : ℝ) ^ (-1 / 2 + η) ≤ (p : ℝ) →
    SimpleGraph.binomialRandom (Fin N) p (E p)ᶜ ≤ 1 / 8 ∧
    ∀ A ∈ E p, BoundedCounting ℓ N p ε γ K A

/-- The uniform long-cycle input for the nested H1 reduction. It gives the rooted arms
and the central path with endpoint and reservation conditions. -/
def ReservedPathInput : Prop :=
  ∀ (ℓ : ℕ) (η γ : ℝ), 5 ≤ ℓ → 1 < η * (4 * ℓ - 6) → 0 < γ →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε α : ℝ), 0 < ε → ε ≤ ε₀ → 0 < α →
  ∃ (b : ℝ) (N₀ : ℕ), 0 < b ∧ ∀ N ≥ N₀,
  ∃ E : I → Set (SimpleGraph (Fin N)), ∀ (p : I), (N : ℝ) ^ (-1 / 2 + η) ≤ (p : ℝ) →
    SimpleGraph.binomialRandom (Fin N) p (E p)ᶜ ≤ 1 / 8 ∧
    ∀ A ∈ E p, ∀ G ≤ A, ∀ (L : ℕ) [NeZero L], 4 * ℓ < L → (L : ℝ) ≤ b * N →
    ∀ (u : Fin L → Fin N) (T : Fin L → Finset (Fin N)),
    (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
    (∀ i, (T i).card = ⌈α * N * p⌉₊ ∧ T i ⊆ Finset.univ.filter (G.Adj (u i))) →
    (∀ i, Disjoint (T i) (T (i+1)) ∧ u i ∉ T (i+1) ∧ u (i+1) ∉ T i) →
    (∀ i, γ * p ≤ (G.edgeDensity (T i) (T (i + 1)) : ℝ) ∧
      SparseRegular G ε p (T i) (T (i + 1))) →
    Nonempty (ReservedArmsPath G ℓ T)

/-- Both ambient inputs imply the exact open H1 in the checked nested draft. -/
theorem nested_h1_of_ambient_events (counting : BoundedCountingInput) (paths : ReservedPathInput) :
    OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H1 := by
  intro ℓ η γ hℓ hscale hγ
  obtain ⟨εs, K, N₁, hεs, hK, short⟩ := counting ℓ η (γ / 2) hℓ hscale (by positivity)
  obtain ⟨εl, hεl, longAt⟩ := paths ℓ η γ hℓ hscale hγ
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hη : 0 < η := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ 4 * (ℓ : ℝ) - 6)
    linarith
  let ρ : ℝ := 1 / (16 * ℓ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρhalf : ρ ≤ 1 / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 16 * (ℓ : ℝ))).2
    linarith
  let ε := min εl (min (γ / 2) (ρ * min 1 εs))
  have hε : 0 < ε := lt_min hεl (lt_min (by positivity)
    (mul_pos hρ (lt_min (by norm_num) hεs)))
  have hεγ : ε ≤ γ / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεtrim : ε ≤ ρ * min 1 εs :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hερ : ε ≤ ρ := hεtrim.trans (by
    simpa using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) εs) hρ.le)
  have hεsr : ε ≤ εs * ρ := hεtrim.trans (by
    simpa only [mul_comm ρ εs] using mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) εs) hρ.le)
  have hεerr : 2 * ε ≤ εs := by
    have h := mul_le_mul_of_nonneg_left hρhalf hεs.le
    nlinarith
  refine ⟨ε, hε, ?_⟩
  intro α hα
  obtain ⟨b, N₂, hb, long⟩ := longAt ε α hε (min_le_left _ _) hα
  have hc : 0 < ρ * α := mul_pos hρ hα
  have hnumeric : ∀ᶠ N : ℕ in atTop,
      (∀ p : ℝ, (N : ℝ) ^ (-1 / 2 + η) ≤ p → 8 * ℓ ≤ ⌈α * N * p⌉₊) ∧
      (∀ p m : ℝ, (N : ℝ) ^ (-1 / 2 + η) ≤ p → (ρ * α) * N * p ≤ m →
        K ≤ p * m ^ (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1))) ∧
      (∀ p m : ℝ, (N : ℝ) ^ (-1 / 2 + η) ≤ p → (ρ * α) * N * p ≤ m →
        K * Real.log N ≤ m * p) := by
    filter_upwards [eventually_large_candidate_list α η (8 * ℓ) hα hη,
      eventually_counting_threshold ℓ η K (ρ * α) hℓ hscale hc,
      eventually_counting_log_threshold (ρ * α) η K hc hη] with N h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨N₃, numeric⟩ := eventually_atTop.1 hnumeric
  refine ⟨b, max N₃ (max N₁ N₂), hb, ?_⟩
  intro N hN
  obtain ⟨size, pow, log⟩ := numeric N (le_trans (le_max_left _ _) hN)
  obtain ⟨Es, hEs⟩ := short N (le_trans (le_max_left N₁ N₂) (le_trans (le_max_right _ _) hN))
  obtain ⟨El, hEl⟩ := long N (le_trans (le_max_right N₁ N₂) (le_trans (le_max_right _ _) hN))
  refine ⟨fun p => Es p ∩ El p, ?_⟩
  intro p hp
  obtain ⟨probShort, shortGood⟩ := hEs p hp
  obtain ⟨probLong, longGood⟩ := hEl p hp
  constructor
  · rw [Set.compl_inter]
    calc
      _ ≤ SimpleGraph.binomialRandom (Fin N) p (Es p)ᶜ +
          SimpleGraph.binomialRandom (Fin N) p (El p)ᶜ := measure_union_le _ _
      _ ≤ (1 / 8 : ENNReal) + 1 / 8 := add_le_add probShort probLong
      _ = 1 / 4 := by
        simp only [one_div]
        have h8 : (8 : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
        have h4 : (4 : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h8, h8⟩) h4).mp
        rw [ENNReal.toReal_add h8 h8]
        norm_num
  intro A hA G hGA L hLNe hL hLength u T hrep hlists hsep hreg
  by_cases hshort : L ≤ 4 * ℓ
  · let m : ℕ := ⌈α * N * p⌉₊
    obtain ⟨U, hU, hdisj⟩ := short_cycle_uniform_trim_fraction
      (show 0 < ℓ by omega) hshort (size p hp) T (fun i => (hlists i).1)
    have hkeep (i : Fin L) : ρ * ((T i).card : ℝ) ≤ (U i).card := by
      have h := (hU i).2.2
      have hcast : ((T i).card : ℝ) ≤ (16 * (ℓ : ℝ)) * (U i).card := by exact_mod_cast h
      dsimp [ρ]
      rw [one_div, inv_mul_eq_div]
      exact (div_le_iff₀ (by linarith : 0 < 16 * (ℓ : ℝ))).2
        (by simpa only [mul_comm (16 * (ℓ : ℝ))] using hcast)
    have hbase : (ρ * α) * N * p ≤ (m / (8 * ℓ) : ℕ) := by
      have h := hkeep 0
      rw [(hlists 0).1, (hU 0).2.1] at h
      calc
        _ = ρ * (α * N * p) := by ring
        _ ≤ ρ * (m : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hρ.le
        _ ≤ _ := h
    have hUreg (i : Fin L) : (γ / 2) * (p : ℝ) ≤
          (G.edgeDensity (U i) (U (i + 1)) : ℝ) ∧
        SparseRegular G εs p (U i) (U (i + 1)) := by
      obtain ⟨hnear, hslice⟩ := slice G hε.le p.property.1 hερ hεsr hεerr
        (hreg i).2 (hU i).1 (hU (i + 1)).1 (hkeep i) (hkeep (i + 1))
      have hδ := mul_le_mul_of_nonneg_right hεγ p.property.1
      exact ⟨by linarith [(abs_le.mp hnear).1, (hreg i).1], hslice⟩
    obtain ⟨f, hf, hadj⟩ :=
      shortGood A hA.1 G hGA L hL hshort (m / (8 * ℓ))
        (pow p _ hp hbase) (log p _ hp hbase) U (fun i => (hU i).2.1) hdisj hUreg
    exact embed_cycle_of_disjoint_layers G T U (fun i => (hU i).1) hdisj f hf hadj
  · exact cycle_of_reserved_arms_path G ℓ T (longGood A hA.2 G hGA L (by omega)
      hLength u T hrep hlists hsep hreg)

#print axioms nested_h1_of_ambient_events

end Erdos559.CycleEmbedding
