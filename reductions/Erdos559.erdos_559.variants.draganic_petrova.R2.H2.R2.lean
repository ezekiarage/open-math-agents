import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
A nested reduction of the host-and-reservoir step of Draganić–Petrova,
<https://arxiv.org/html/2207.05048v2>, Sections 3, 5 and 6.
The ambient cycle obligation follows the formulation of Lemma 4.2 of
Conlon–Nenadov–Trujić, <https://arxiv.org/html/2110.01897v2>.
The edge-budget absorption is from SentienceLogic's Erdős 559 note (2026-11-30).
-/

namespace OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2

open Filter unitInterval
open scoped Classical

/-- Absorb the constant and cubic logarithmic loss into any positive spare exponent. -/
theorem absorb_log_cube (K a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      K * (n : ℝ) ^ a * (Real.log n)^3 ≤ (n : ℝ) ^ (a + δ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop 3 hδ).const_mul_left K).bound zero_lt_one
  filter_upwards [Filter.Tendsto.eventually tendsto_natCast_atTop_atTop h,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbound : K * (Real.log n)^3 ≤ (n : ℝ)^δ := by
    have hx : |K * (Real.log n)^3| ≤ (n : ℝ)^δ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le δ)]
        using hn
    exact (le_abs_self _).trans hx
  rw [Real.rpow_add hpos]
  calc
    _ = (n : ℝ)^a * (K * (Real.log n)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hpos.le _)

theorem density_identity {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    (n : ℝ)^2 * (n : ℝ)^(-(1 / 2 : ℝ) + δ) = (n : ℝ)^((3 / 2 : ℝ) + δ) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_natCast, ← Real.rpow_add hnr]
  congr 1
  norm_num
  ring

/-- Evaluate the deterministic budget at the paper's sampling density once the
auxiliary degrees are bounded by a fixed multiple of `log n`. -/
theorem eventually_edge_scale (δ K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (base edges : ℝ) (D : ℕ),
      base ≤ (n : ℝ)^((3 / 2 : ℝ) + δ) →
      (D : ℝ) + 1 ≤ K * Real.log n →
      edges ≤ base + (n : ℝ)^2 * (n : ℝ)^(-(1 / 2 : ℝ) + δ) * ((D : ℝ) + 1)^3 →
      edges ≤ (n : ℝ)^((3 / 2 : ℝ) + 2 * δ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [absorb_log_cube (1 + K^3) (3 / 2 + δ) δ hδ,
    hlog.eventually (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop (0 : ℕ)]
    with n hbase hlog1 hn
  intro base edges D hb hD hedge
  have hlog3 : 1 ≤ (Real.log n)^3 := one_le_pow₀ hlog1
  have hpower : ((D : ℝ) + 1)^3 ≤ (K * Real.log n)^3 :=
    pow_le_pow_left₀ (by positivity) hD 3
  have hfactor : 1 + ((D : ℝ) + 1)^3 ≤ (1 + K^3) * (Real.log n)^3 := by
    have hsum := add_le_add hlog3 hpower
    refine hsum.trans_eq ?_
    ring
  have hnonneg : 0 ≤ (n : ℝ)^((3 / 2 : ℝ) + δ) := by positivity
  rw [density_identity hn] at hedge
  calc
    _ ≤ (n : ℝ)^((3 / 2 : ℝ) + δ) + (n : ℝ)^((3 / 2 : ℝ) + δ) * ((D : ℝ) + 1)^3 :=
      hedge.trans (add_le_add hb le_rfl)
    _ = (n : ℝ)^((3 / 2 : ℝ) + δ) * (1 + ((D : ℝ) + 1)^3) := by ring
    _ ≤ (n : ℝ)^((3 / 2 : ℝ) + δ) * ((1 + K^3) * (Real.log n)^3) :=
      mul_le_mul_of_nonneg_left hfactor hnonneg
    _ = (1 + K^3) * (n : ℝ)^((3 / 2 : ℝ) + δ) * (Real.log n)^3 := by ring
    _ ≤ _ := by simpa only [show (3 / 2 : ℝ) + δ + δ = 3 / 2 + 2 * δ by ring] using hbase

/-- Uniform anchored cycle event in a binomial ambient graph. The lists may
overlap and an anchor may occur up to three times. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ) (η γ : ℝ), 5 ≤ ℓ → 1 < η * (4 * ℓ - 6) → 0 < γ →
  ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 0 < α →
  ∃ (b : ℝ) (n₀ : ℕ), 0 < b ∧ ∀ (N : ℕ), n₀ ≤ N →
  ∃ E : I → Set (SimpleGraph (Fin N)), ∀ (p : I),
    (N : ℝ) ^ (-1 / 2 + η) ≤ (p : ℝ) →
    SimpleGraph.binomialRandom (Fin N) p (E p)ᶜ ≤ 1 / 4 ∧
    ∀ A ∈ E p, ∀ G ≤ A, ∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ b * N →
    ∀ (u : Fin L → Fin N) (T : Fin L → Finset (Fin N)),
    (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
    (∀ i, (T i).card = ⌈α * N * p⌉₊ ∧ T i ⊆ Finset.univ.filter (G.Adj (u i))) →
    (∀ i, Disjoint (T i) (T (i+1)) ∧ u i ∉ T (i+1) ∧ u (i+1) ∉ T i) →
    (∀ i, γ * p ≤ (G.edgeDensity (T i) (T (i+1)) : ℝ) ∧
      ∀ X ⊆ T i, ∀ Y ⊆ T (i+1), ε * (T i).card ≤ (X.card : ℝ) →
      ε * (T (i+1)).card ≤ (Y.card : ℝ) →
      |(G.edgeDensity X Y : ℝ) - G.edgeDensity (T i) (T (i+1))| ≤ ε * p) →
    ∃ f : Fin L ↪ Fin N, (∀ i, f i ∈ T i) ∧ ∀ i, G.Adj (f i) (f (i+1))

/-- Select the enlarged host while requiring an arbitrary high-probability
ambient event at each relevant density. In each coloring the same witness
gives the tree reservoir, the degree and cut bounds, and inherited regularity
of trimmed cycle lists in a sparse subgraph of the chosen color. -/
def H2 : Prop :=
 ∀ (δ : ℝ), 0 < δ → δ ≤ 1/100 → ∀ (ℓ : ℕ), 5 ≤ ℓ → 1 < δ*(4*ℓ-6) →
 ∃ η : ℝ, η < δ ∧ 1 < η*(4*ℓ-6) ∧
 ∀ ε : Set.Ioi (0:ℝ) → ℝ, (∀ x, 0 < ε x) →
 ∃ (γ : Fin 3 → Set.Ioi (0:ℝ)) (α : Fin 3 → ℝ), (∀ i, 0 < α i) ∧
 ∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) → ∃ (c K : ℝ) (n : ℕ),
 0 < c ∧ (∀ i, c ≤ b i) ∧ ∀ N ≥ n,
 ∀ E : Fin 3 → I → Set (SimpleGraph (Fin N)),
 (∀ i (p : I), (N:ℝ)^(-1/2+η) ≤ (p:ℝ) →
   SimpleGraph.binomialRandom (Fin N) p (E i p)ᶜ ≤ 1/4) →
 ∃ (Γ : SimpleGraph (Fin N)) (D : ℕ), (D:ℝ)+1 ≤ K*Real.log N ∧
 (Γ.edgeSet.ncard:ℝ) ≤ (N:ℝ)^(3/2+δ)*(1+((D:ℝ)+1)^3) ∧
 ∀ R ≤ Γ, ∃ (i : Fin 3) (F G A : SimpleGraph (Fin N)) (p : I)
 (V : Fin 10 → Fin 2 → Finset (Fin N)) (W : Finset (Fin N)) (t : ℕ) (d k : ℝ),
 (F ≤ R ∨ F ≤ Γ \ R) ∧ G ≤ F ∧ G ≤ A ∧ A ∈ E i p ∧ (N:ℝ)^(-1/2+η) ≤ (p:ℝ) ∧
 0 < (p:ℝ) ∧ 0 < d ∧ 0 < k ∧ 16*c*N*p < t*d ∧ 3*k/p ≤ t*d/4 ∧ 1 ≤ t*d/20 ∧ α i*N*p ≤ t*d/20 ∧
 2*c*N ≤ W.card ∧ (∀ a b, (V a b).card = t ∧ Disjoint (V a b) W) ∧
 (∀ a b a' b', (a,b) ≠ (a',b') → Disjoint (V a b) (V a' b')) ∧
 (∀ m (B : SimpleGraph (Fin m)), 1 ≤ m → (m:ℝ) ≤ c*N → B.IsTree →
   B.maxDegree ≤ 400*ℓ → ∃ f : Fin m × Fin (400*ℓ) ↪ W,
   ∀ x y, (x.1 = y.1 ∧ x.2 ≠ y.2 ∨ B.Adj x.1 y.1) → F.Adj (f x).1 (f y).1) ∧
 (∀ u a b, (u ∈ W ∨ ∃ a' b', a' ≠ a ∧ u ∈ V a' b') →
   t*d/2 ≤ ((V a b).filter (F.Adj u)).card) ∧
 (∀ U X : Finset (Fin N), k/p ≤ U.card → (X.card:ℝ) ≤ c*N → Disjoint X W →
   ((U ×ˢ X).filter (fun e => F.Adj e.1 e.2)).card ≤ 4*U.card*(c*N)*p) ∧
 (∀ u v, F.Adj u v → v ∉ W → G.Adj u v) ∧
 ∀ a b a' b', a ≠ a' → ∀ u v,
 u ∉ V a b → u ∉ V a' b' → v ∉ V a b → v ∉ V a' b' →
 ∀ T ⊆ (V a b).filter (F.Adj u), ∀ U ⊆ (V a' b').filter (F.Adj v),
 T.card = ⌈α i*N*p⌉₊ → U.card = T.card →
 (γ i:ℝ)*p ≤ (G.edgeDensity T U:ℝ) ∧
 ∀ X ⊆ T, ∀ Y ⊆ U, ε (γ i)*T.card ≤ (X.card:ℝ) →
 ε (γ i)*U.card ≤ (Y.card:ℝ) →
 |(G.edgeDensity X Y:ℝ)-G.edgeDensity T U| ≤ ε (γ i)*p

theorem main : H1 → H2 → OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2.H2 := by
  intro cycles hosts δ hδ hδmax ℓ hℓ hscale
  classical
  obtain ⟨η, _, hsub, host⟩ := hosts δ hδ hδmax ℓ hℓ hscale
  have cycleAt (r : Set.Ioi (0 : ℝ)) := cycles ℓ η r hℓ hsub r.property
  choose ε hε eventAt using cycleAt
  obtain ⟨γ, α, hα, hostAt⟩ := host ε hε
  have caseAt (i : Fin 3) := eventAt (γ i) (α i) (hα i)
  choose b n₀ hb event using caseAt
  obtain ⟨c, K, n₁, hc, hcb, select⟩ := hostAt b hb
  obtain ⟨n₂, budget⟩ := eventually_atTop.1 (eventually_edge_scale δ K hδ)
  let n₃ := Finset.univ.sup n₀
  refine ⟨c, max (max n₃ 1) (max n₁ n₂), hc, ?_⟩
  intro N hN
  have hn₃ : n₃ ≤ N := le_trans (le_max_left n₃ 1) (le_trans (le_max_left _ _) hN)
  have hn₁ : n₁ ≤ N := le_trans (le_max_left n₁ n₂) (le_trans (le_max_right _ _) hN)
  have hn₂ : n₂ ≤ N := le_trans (le_max_right n₁ n₂) (le_trans (le_max_right _ _) hN)
  have hpos : 0 < N :=
    le_trans (le_max_right n₃ 1) (le_trans (le_max_left _ _) hN)
  have eventsAt (i : Fin 3) := event i N ((Finset.le_sup (Finset.mem_univ i)).trans hn₃)
  choose E hE using eventsAt
  obtain ⟨Γ, D, hD, hΓ, color⟩ := select N hn₁ E (fun i p hp => (hE i p hp).1)
  have hcap : (Γ.edgeSet.ncard : ℝ) ≤ (N : ℝ) ^ (3 / 2 + 2 * δ) := by
    refine budget N hn₂ _ _ D le_rfl hD ?_
    rw [density_identity hpos]
    exact hΓ.trans_eq (by ring)
  refine ⟨Γ, hcap, ?_⟩
  intro R hR
  obtain ⟨i, F, G, A, p, V, W, t, d, k, hF, hGF, hGA, hA, hpη, hp, hd, hk,
    hscale₁, hscale₂, hscale₃, htrim, hW, hV, hdisj, htree, hdeg, hcut, hG, inheritPair⟩ :=
    color R hR
  refine ⟨F, V, W, t, (p : ℝ), d, k, hF, hp, hd, hk, hscale₁, hscale₂, hscale₃,
    hW, hV, hdisj, htree, hdeg, hcut, ?_⟩
  intro L hLNe hL hsize col bit u S hcol hrepeat hanchors hS
  have enough (j : Fin L) : ⌈α i * N * p⌉₊ ≤ (S j).card :=
    Nat.ceil_le.mpr (htrim.trans (hS j).2)
  choose T hTS hcard using fun j => Finset.exists_subset_card_eq (enough j)
  have hneigh (j : Fin L) : T j ⊆ (V (col j) (bit j)).filter (F.Adj (u j)) :=
    (hTS j).trans (hS j).1
  have hpart (j : Fin L) : T j ⊆ V (col j) (bit j) :=
    fun z hz => (Finset.mem_filter.mp (hneigh j hz)).1
  have hGneigh (j : Fin L) : T j ⊆ Finset.univ.filter (G.Adj (u j)) := by
    intro z hz
    have hz' := Finset.mem_filter.mp (hneigh j hz)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hG _ _ hz'.2 (fun hw => Finset.disjoint_left.mp (hV (col j) (bit j)).2 hz'.1 hw)⟩
  have houtside (j q : Fin L) (exclude : ∀ a' : Fin 10, a' ≠ col j →
      a' ≠ col (j + 1) → a' ≠ col (j - 1) → a' ≠ col q) :
      u j ∉ V (col q) (bit q) := by
    intro hu
    rcases hanchors j with hw | ⟨a', b', hcur, hnext, hprev, hv⟩
    · exact Finset.disjoint_left.mp (hV (col q) (bit q)).2 hu hw
    · have hne := exclude a' hcur hnext hprev
      exact Finset.disjoint_left.mp
        (hdisj a' b' (col q) (bit q) (fun h => hne (congrArg Prod.fst h))) hv hu
  have hsame (j : Fin L) := houtside j j (fun _ h _ _ => h)
  have hnext (j : Fin L) := houtside j (j + 1) (fun _ _ h _ => h)
  have hprev (j : Fin L) : u (j + 1) ∉ V (col j) (bit j) := by
    refine houtside (j + 1) j (fun a' _ _ h => ?_)
    simpa only [add_sub_cancel_right] using h
  have hseparate (j : Fin L) :
      Disjoint (T j) (T (j + 1)) ∧ u j ∉ T (j + 1) ∧ u (j + 1) ∉ T j :=
    ⟨(hdisj _ _ _ _ (fun h => hcol j (congrArg Prod.fst h))).mono (hpart j) (hpart (j + 1)),
      fun h => hnext j (hpart (j + 1) h), fun h => hprev j (hpart j h)⟩
  have hlength : (L : ℝ) ≤ b i * N :=
    hsize.trans (mul_le_mul_of_nonneg_right (hcb i) (by positivity))
  obtain ⟨f, hf, hadj⟩ := (hE i p hpη).2 A hA G hGA L hL hlength u T hrepeat
    (fun j => ⟨hcard j, hGneigh j⟩) hseparate
    (fun j => inheritPair _ _ _ _ (hcol j) _ _ (hsame j) (hnext j) (hprev j) (hsame (j + 1))
      _ (hneigh j) _ (hneigh (j + 1)) (hcard j) ((hcard (j + 1)).trans (hcard j).symm))
  exact ⟨f, fun j => hTS j (hf j), fun j => hGF (hadj j)⟩

end OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
