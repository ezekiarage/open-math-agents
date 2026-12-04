import CycleArmScales
import CycleLongArmAssembly
import CycleCloseProfile
import CycleReservedEventBridge

/-!
Use the common ambient event for both arms and for every prefix of the
first-free middle path. All analytic choices are uniform at the nested
H1 density cutoff.
-/

open Filter unitInterval
open scoped Classical

namespace Erdos559.CycleLongH1

open CycleArmScales CycleArmColumnCap CyclePreparedArms CycleMiddleScales
open CycleReservedEventBridge CycleLongArmAssembly CycleCloseProfile CycleMiddlePath
open CycleEmbedding

set_option maxHeartbeats 1500000 in
/-- The deterministic long-cycle construction on the joint ambient event. -/
theorem deterministic_reserved_path_input : DeterministicReservedPathInput := by
  intro ℓ η γ hℓ hscale hγ
  let ρa : ℝ := 1 / (8 * (ℓ : ℝ))
  let ρm : ℝ := 1 / (16 * (ℓ : ℝ))
  let ε₀ := ρm * min (1 / 8) (γ / 200)
  let g := γ / 2
  have hg : 0 < g := by dsimp [g]; positivity
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd : 0 < 4 * (ℓ : ℝ) - 6 := by linarith
  have hη : 0 < η :=
    (div_pos zero_lt_one hd).trans ((div_lt_iff₀ hd).mpr hscale)
  obtain ⟨_, _, _, _, hε₀, tolerances⟩ := long_cycle_tolerances ℓ γ hℓ hγ
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε α hε hsmall hα
  let ea := ε / ρa
  let em := ε / ρm
  let κ := α / (8 * (ℓ : ℝ))
  let μ := α / (16 * (ℓ : ℝ))
  let βmid := min γ 1 * μ / 8
  let βcol := 6 * ea * κ
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hμ : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨_, _, hDensity, hEa, hEaSmall, hEaGamma, hEm, hEmSmall, hEmGamma⟩ :=
    tolerances ε hε hsmall
  have hEaPos : 0 < ea := hEa
  have hEmHalf : em ≤ 1 / 2 := hEmSmall.trans (by norm_num)
  have hEmQuarter : em ≤ γ / 4 := by
    change em ≤ g / 100 at hEmGamma
    dsimp only [g] at hEmGamma
    linarith
  obtain ⟨hβmid, hβstart, hβrow⟩ :=
    middle_degree_coefficients γ μ em hγ hμ hEmHalf hEmQuarter
  have hβcol : 0 < βcol := by dsimp [βcol]; positivity
  have hcolSmall : βcol ≤ α / 4 :=
    column_coefficient_le ℓ α ea hℓ hα.le hEaPos.le hEaSmall
  obtain ⟨last, hlast⟩ := exists_last_bucket η hη
  let δ := min 1 (min (g * κ / 16) (βmid / (8 * ((last + 1 : ℕ) : ℝ))))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδarm : δ ≤ g * κ / 16 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδmid : δ ≤ βmid / (8 * ((last + 1 : ℕ) : ℝ)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, C, hs, hs₁, hC, hbudget, middleScales⟩ :=
    eventually_middle_constants η βmid δ 3 last hη hβmid hδ hδmid hlast
  refine ⟨s, δ, βcol, hs, hδ, hδ₁, hβcol, hcolSmall, ?_⟩
  have armScales := eventually_reserved_arm_scales ℓ η α g ea δ hℓ hη hα hg
    hEaPos hEaSmall hEaGamma hδarm
  have cutScales := eventually_logarithmic_arm_cuts ℓ η 16 (g * κ / 4) δ
    hℓ hscale (by norm_num) (by positivity) hδ
  filter_upwards [armScales, cutScales, middleScales] with N hArm hCuts hMiddle
  intro p hpow hN _hFit A hGood G hGA L instL hLong hLength u T hrep hlists hsep hreg
  let m : ℕ := ⌈α * N * p⌉₊
  let k := ℓ - 2
  let b := L - 2 * ℓ
  let factor := ⌊(g * κ / 4) * N * (p : ℝ) ^ 2⌋₊
  have hk : k + 2 = ℓ := by dsimp [k]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hL : (k + 2) + (b + 1) + (k + 1) = L := by
    dsimp [b, k]
    omega
  obtain ⟨_, _, hq, hArmBudget, _, hArmStrict, hArmGain, _⟩ := hArm p hpow
  obtain ⟨hfactor, hbigPos, hbigPower, hsmallJump⟩ := hCuts p hpow
  obtain ⟨_, hp, hCsmall, hD, hgain, hscaleMiddle, hterminal, hprob⟩ :=
    hMiddle p hpow
  have hm : 4 * ℓ ≤ m := by
    by_contra! h
    have hzero : m / (4 * ℓ) = 0 := Nat.div_eq_of_lt h
    have hq' : 0 < m / (4 * ℓ) := hq
    omega
  have hsize (i : Fin L) : (T i).card = m := (hlists i).1
  have hanchor (i : Fin L) (v : Fin N) (hv : v ∈ T i) : G.Adj (u i) v :=
    (Finset.mem_filter.mp ((hlists i).2 hv)).2
  have hexclude (i : Fin L) : u (i + 1) ∉ T i ∧ u i ∉ T (i + 1) :=
    ⟨(hsep i).2.2, (hsep i).2.1⟩
  have hea : ea = ε / (1 / (8 * ((k + 2 : ℕ) : ℝ))) := by rw [hk]
  obtain ⟨profile⟩ := prepare_middle_of_regular_cycle (β := βcol) (ea := ea)
    (γ := γ) (δ := δ) (factor := factor) p hp hGA hL hb
    (by simpa only [hk] using hm) T u hsize hanchor hexclude hε hγ hδ.le hreg hGood
    hfactor hbigPos hbigPower hsmallJump hea (le_min hEaSmall hEaGamma)
    (by simpa only [hk] using hArmGain)
    (by simpa only [hk, columnTarget] using hArmBudget)
    (by simpa only [hk, columnTarget] using hArmStrict)
  have hlen : ((b + 1 : ℕ) : ℝ) ≤ s * (N : ℝ) := by
    have h : b + 1 ≤ L := by dsimp [b]; omega
    exact (by exact_mod_cast h : ((b + 1 : ℕ) : ℝ) ≤ (L : ℝ)).trans hLength
  have hbN : b ≤ N := by
    have hLN := hLength.trans (mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg N))
    have hLN' : L ≤ N := by exact_mod_cast (by simpa only [one_mul] using hLN : (L : ℝ) ≤ N)
    exact (Nat.sub_le _ _).trans hLN'
  have hem : em = ε / (1 / (16 * ((k + 2 : ℕ) : ℝ))) := by rw [hk]
  have hμeq : μ = α / (16 * ((k + 2 : ℕ) : ℝ)) := by rw [hk]
  have hεγ : ε ≤ γ / 2 := by change g ≤ γ - ε at hDensity; dsimp only [g] at hDensity; linarith
  have hwindow := DisjointWindow.of_goodGraphs p δ hp hδ.le hGood.1.1
  have hclose := close_middle_profile (ℓ := k + 2) (last := last) (α := α)
    (em := em) (γ := γ) (μ := μ) (β := βmid) (s := s) (C := C) (δ := δ) p hGA
    hL rfl (by rw [hk]) rfl (by omega) T u profile hsize hanchor
    (fun i => (hexclude i).1) hrep hN hp hε hμ hμeq (Nat.le_ceil _) hem hEm
    hEmHalf hεγ (by linarith) hreg hβstart hβrow hs.le hC.le hδ.le hCsmall hbudget
    hD (hprob b hbN) hgain hscaleMiddle hlen hterminal hwindow
  simpa only [hk] using hclose

/-- The exact long-cycle input for the nested H1 reduction. -/
theorem reserved_path_input : ReservedPathInput :=
  reservedPathInput_of_deterministic deterministic_reserved_path_input

/-- Only the bounded-cycle counting input remains for the nested H1. -/
theorem nested_h1_of_bounded_counting (counting : BoundedCountingInput) :
    OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H1 :=
  nested_h1_of_counting_and_deterministic_long counting deterministic_reserved_path_input

#print axioms deterministic_reserved_path_input
#print axioms reserved_path_input
#print axioms nested_h1_of_bounded_counting

end Erdos559.CycleLongH1
