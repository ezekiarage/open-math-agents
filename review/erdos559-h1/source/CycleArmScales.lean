import CycleDensityThreshold

/-!
Rounded list and column scales for preparing the two long-cycle arms.
The regularity tolerance is chosen from the relative density before the
original list-size coefficient is chosen.
-/

open Filter

namespace Erdos559.CycleArmScales

private theorem eventually_scaled_np_ge (η κ K : ℝ) (hη : 0 < η) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      K ≤ κ * n * p := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 + η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 / 2 + η)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually (eventually_ge_atTop (K / κ)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  intro p h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hscale : (n : ℝ) ^ (1 / 2 + η) = n * (n : ℝ) ^ (-1 / 2 + η) := by
    conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hnR]
    congr 1
    ring
  calc
    K ≤ κ * (n : ℝ) ^ (1 / 2 + η) := by
      simpa only [mul_comm κ] using (div_le_iff₀ hκ).mp hn
    _ = κ * n * (n : ℝ) ^ (-1 / 2 + η) := by rw [hscale, mul_assoc]
    _ ≤ κ * n * p := mul_le_mul_of_nonneg_left h (by positivity)

/-- The rounded reservation quota, fixed column budget, and floored growth
factor meet the inequalities for `CyclePreparedArms.prepare_arm`. -/
theorem eventually_reserved_arm_scales (ℓ : ℕ) (η α γ ε δ : ℝ)
    (hℓ : 5 ≤ ℓ) (hη : 0 < η) (hα : 0 < α) (hγ : 0 < γ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 8) (hεγ : ε ≤ γ / 100)
    (hδ : δ ≤ γ * (α / (8 * (ℓ : ℝ))) / 16) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      let κ := α / (8 * (ℓ : ℝ))
      let m := ⌈α * n * p⌉₊
      let q := m / (4 * ℓ)
      let B := ⌈6 * ε * κ * n * p⌉₊
      let factor := ⌊(γ * κ / 4) * n * p ^ 2⌋₊
      κ * n * p ≤ (q : ℝ) ∧ (q : ℝ) ≤ 3 * κ * n * p ∧ 0 < q ∧
        2 * ε * (q : ℝ) ≤ (B : ℝ) ∧ (B : ℝ) ≤ 7 * ε * κ * n * p ∧
        2 * (B : ℝ) < (γ - ε) * ((1 - ε) * (q : ℝ)) ∧
        (factor : ℝ) ≤ (γ - ε) * p * ((1 - ε) * (q : ℝ)) -
          2 * δ * ((n : ℝ) * p ^ 2) ∧
        (m ≤ n → 7 * ε * κ * p ≤ 1 / 4 ∧ (B : ℝ) ≤ (n : ℝ) / 4) := by
  let κ : ℝ := α / (8 * (ℓ : ℝ))
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hden : 0 < (8 : ℝ) * ℓ := by positivity
  have hαeq : (8 : ℝ) * ℓ * κ = α := by
    dsimp [κ]
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  filter_upwards [eventually_scaled_np_ge η κ (1 / ε) hη hκ,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0 : 0 < p := (Real.rpow_pos_of_pos hnR _).trans_le hp
  let s : ℝ := κ * n * p
  let m : ℕ := ⌈α * n * p⌉₊
  let d : ℕ := 4 * ℓ
  let q : ℕ := m / d
  let B : ℕ := ⌈6 * ε * κ * n * p⌉₊
  let factor : ℕ := ⌊(γ * κ / 4) * n * p ^ 2⌋₊
  have hsε : 1 ≤ ε * s := by
    have := (div_le_iff₀ hε).mp (hn p hp)
    simpa only [s, mul_comm ε] using this
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : 1 ≤ s := by
    have h := mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1) hs0.le
    linarith
  have hdm : (d : ℝ) = 4 * (ℓ : ℝ) := by simp [d]
  have hd0 : 0 < d := by dsimp [d]; omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hmExpr : α * n * p = 2 * s * (d : ℝ) := by
    rw [← hαeq, hdm]
    dsimp only [s]
    ring
  have hmLower : 2 * s * (d : ℝ) ≤ (m : ℝ) := hmExpr.symm.trans_le (Nat.le_ceil _)
  have hmUpper : (m : ℝ) < 2 * s * (d : ℝ) + 1 := by
    simpa only [m, hmExpr] using Nat.ceil_lt_add_one (by positivity : 0 ≤ α * n * p)
  have hqLowerN : m < (q + 1) * d := calc
    m = m % d + d * q := (Nat.mod_add_div _ _).symm
    _ < d + d * q := Nat.add_lt_add_right (Nat.mod_lt _ hd0) _
    _ = _ := by ring
  have hqUpperN : q * d ≤ m := Nat.div_mul_le_self _ _
  have hqLowerR : (m : ℝ) < ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hqLowerN
  have hqUpperR : (q : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqUpperN
  have hqLower : s ≤ (q : ℝ) := by
    have htwo := (mul_lt_mul_iff_left₀ hdR).mp (hmLower.trans_lt hqLowerR)
    linarith
  have hqUpper : (q : ℝ) ≤ 3 * s := by
    have hsd := mul_le_mul hs1 hd1 zero_le_one hs0.le
    apply (mul_le_mul_iff_left₀ hdR).mp
    nlinarith only [hqUpperR, hmUpper, hsd]
  have hqpos : 0 < q := by exact_mod_cast hs0.trans_le hqLower
  have hBLower : 6 * ε * s ≤ (B : ℝ) := by
    dsimp only [B, s]
    simpa only [← mul_assoc] using Nat.le_ceil (6 * ε * κ * n * p)
  have hBUpper : (B : ℝ) ≤ 7 * ε * s := by
    have hb : (B : ℝ) < 6 * ε * s + 1 := by
      dsimp only [B, s]
      simpa only [mul_assoc] using
        Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * ε * κ * n * p)
    nlinarith only [hb, hsε]
  have hBudget : 2 * ε * (q : ℝ) ≤ (B : ℝ) := calc
    _ ≤ (2 * ε) * (3 * s) := mul_le_mul_of_nonneg_left hqUpper (by positivity)
    _ = 6 * ε * s := by ring
    _ ≤ _ := hBLower
  have hrelative : γ / 2 ≤ (γ - ε) * (1 - ε) := by
    have hr := mul_le_mul (by linarith : 3 * γ / 4 ≤ γ - ε)
      (by linarith : (3 / 4 : ℝ) ≤ 1 - ε) (by norm_num) (by linarith : 0 ≤ γ - ε)
    linarith only [hr, hγ.le]
  have hrow : (γ / 2) * s ≤ (γ - ε) * ((1 - ε) * (q : ℝ)) := calc
    _ ≤ ((γ - ε) * (1 - ε)) * (q : ℝ) :=
      mul_le_mul hrelative hqLower hs0.le (by linarith)
    _ = _ := mul_assoc _ _ _
  have hStrict : 2 * (B : ℝ) < (γ - ε) * ((1 - ε) * (q : ℝ)) := calc
    _ ≤ (14 * ε) * s := by linarith only [hBUpper]
    _ < (γ / 2) * s := mul_lt_mul_of_pos_right (by linarith) hs0
    _ ≤ _ := hrow
  have hGain : (factor : ℝ) ≤
      (γ - ε) * p * ((1 - ε) * (q : ℝ)) - 2 * δ * ((n : ℝ) * p ^ 2) := by
    have hf : (factor : ℝ) ≤ (γ * κ / 4) * n * p ^ 2 := Nat.floor_le (by positivity)
    have hdeg := mul_le_mul_of_nonneg_right hrow hp0.le
    have herr := mul_le_mul_of_nonneg_right
      (show 2 * δ ≤ γ * κ / 8 by exact (by linarith [hδ])) (show 0 ≤ (n : ℝ) * p ^ 2 by positivity)
    have hm := mul_nonneg (show 0 ≤ γ * κ by positivity) (show 0 ≤ (n : ℝ) * p ^ 2 by positivity)
    dsimp only [s] at hdeg
    nlinarith only [hf, hdeg, herr, hm]
  have hqUpper' : (q : ℝ) ≤ 3 * κ * n * p := hqUpper.trans_eq (by dsimp only [s]; ring)
  have hBUpper' : (B : ℝ) ≤ 7 * ε * κ * n * p := hBUpper.trans_eq (by dsimp only [s]; ring)
  refine ⟨hqLower, hqUpper', hqpos, hBudget, hBUpper', hStrict, hGain, ?_⟩
  · intro hm
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hαp : α * p ≤ 1 := by
      apply (mul_le_mul_iff_left₀ hnR).mp
      calc
        _ = α * n * p := by ring
        _ ≤ (n : ℝ) := (Nat.le_ceil _).trans hmn
        _ = (1 : ℝ) * n := (one_mul _).symm
    have hκp : κ * p ≤ 1 / 8 := by
      have h := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 8 * ℓ by linarith)
        (show 0 ≤ κ * p by positivity)
      have hscale : (8 * (ℓ : ℝ)) * (κ * p) = α * p := by rw [← mul_assoc, hαeq]
      linarith only [h, hscale, hαp]
    have hprod := mul_le_mul (show 7 * ε ≤ 7 * (1 / 8 : ℝ) by linarith)
      hκp (by positivity : 0 ≤ κ * p) (by norm_num : 0 ≤ 7 * (1 / 8 : ℝ))
    have hcap : 7 * ε * κ * p ≤ 1 / 4 := by nlinarith only [hprod]
    refine ⟨hcap, hBUpper.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_right hcap hnR.le
    dsimp only [s]
    nlinarith only [hh]

/-- Choose the original regularity tolerance before choosing the list-size
coefficient. The two retained fractions account for the arm reservations
and for restricting the middle endpoints to their reachable vertices. -/
theorem long_cycle_tolerances (ℓ : ℕ) (γ : ℝ) (hℓ : 5 ≤ ℓ) (hγ : 0 < γ) :
    let ρa : ℝ := 1 / (8 * (ℓ : ℝ))
    let ρm : ℝ := 1 / (16 * (ℓ : ℝ))
    let ε₀ := ρm * min (1 / 8) (γ / 200)
    0 < ρa ∧ ρa ≤ 1 / 2 ∧ 0 < ρm ∧ ρm ≤ 1 / 2 ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ε ≤ ρa ∧ ε ≤ ρm ∧ γ / 2 ≤ γ - ε ∧
          0 < ε / ρa ∧ ε / ρa ≤ 1 / 8 ∧ ε / ρa ≤ (γ / 2) / 100 ∧
          0 < ε / ρm ∧ ε / ρm ≤ 1 / 8 ∧ ε / ρm ≤ (γ / 2) / 100 := by
  let ρa : ℝ := 1 / (8 * (ℓ : ℝ))
  let ρm : ℝ := 1 / (16 * (ℓ : ℝ))
  let τ : ℝ := min (1 / 8) (γ / 200)
  have hl : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ha : 0 < ρa := by dsimp [ρa]; positivity
  have hm : 0 < ρm := by dsimp [ρm]; positivity
  have hmh : ρm ≤ 1 / 2 := by
    dsimp [ρm]
    apply (div_le_iff₀ (show 0 < 16 * (ℓ : ℝ) by positivity)).mpr
    linarith
  have hah : ρa ≤ 1 / 2 := by
    dsimp [ρa]
    apply (div_le_iff₀ (show 0 < 8 * (ℓ : ℝ) by positivity)).mpr
    linarith
  have hma : ρm ≤ ρa := by
    dsimp [ρm, ρa]
    apply div_le_div_of_nonneg_left (by norm_num)
      (show 0 < 8 * (ℓ : ℝ) by positivity)
    linarith
  have hτ : 0 < τ := lt_min (by norm_num) (by linarith)
  refine ⟨ha, hah, hm, hmh, mul_pos hm hτ, ?_⟩
  intro ε hε hcut
  have ht1 : τ ≤ 1 / 8 := min_le_left _ _
  have ht2 : τ ≤ γ / 200 := min_le_right _ _
  have hεm : ε ≤ ρm := hcut.trans <|
    mul_le_of_le_one_right hm.le (ht1.trans (by norm_num))
  have hεγ : ε ≤ γ / 2 := calc
    _ ≤ ρm * (γ / 200) := hcut.trans (mul_le_mul_of_nonneg_left ht2 hm.le)
    _ ≤ (1 / 2) * (γ / 200) := mul_le_mul_of_nonneg_right hmh (by positivity)
    _ ≤ _ := by linarith
  have hnormm : ε / ρm ≤ τ :=
    (div_le_iff₀ hm).mpr (by simpa only [mul_comm τ] using hcut)
  have hnorma : ε / ρa ≤ ε / ρm := div_le_div_of_nonneg_left hε.le hm hma
  have hnormγ : ε / ρm ≤ (γ / 2) / 100 := by
    have h := hnormm.trans ht2
    linarith
  exact ⟨hεm.trans hma, hεm, by linarith, div_pos hε ha,
    hnorma.trans (hnormm.trans ht1), hnorma.trans hnormγ,
    div_pos hε hm, hnormm.trans ht1, hnormγ⟩

/-- Numerical hypotheses for cleaning the sliced middle lists with
density at least `(γ/2) * p`. -/
theorem middle_degree_coefficients (γ ρ ε : ℝ) (hγ : 0 < γ) (hρ : 0 < ρ)
    (hεhalf : ε ≤ 1 / 2) (hεγ : ε ≤ γ / 4) :
    let β := min γ 1 * ρ / 8
    0 < β ∧ β ≤ (1 - ε) * ρ ∧ β ≤ (γ / 2 - ε) * (1 - ε) * ρ := by
  let β := min γ 1 * ρ / 8
  have hremain : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
  have hdensity : γ / 4 ≤ γ / 2 - ε := by linarith
  refine ⟨div_pos (mul_pos (lt_min hγ zero_lt_one) hρ) (by norm_num), ?_, ?_⟩
  · have hsmall := mul_le_mul_of_nonneg_right (min_le_right γ 1) hρ.le
    have hlarge := mul_le_mul_of_nonneg_right hremain hρ.le
    linarith only [hsmall, hlarge, hρ.le]
  · have hsmall := mul_le_mul_of_nonneg_right (min_le_left γ 1) hρ.le
    have hm := mul_le_mul hdensity hremain (by norm_num) (by linarith : 0 ≤ γ / 2 - ε)
    have hlarge := mul_le_mul_of_nonneg_right hm hρ.le
    nlinarith only [hsmall, hlarge]

/-- The column coefficient is small enough on all feasible edge densities. -/
theorem column_coefficient_le (ℓ : ℕ) (α ε : ℝ) (hℓ : 5 ≤ ℓ) (hα : 0 ≤ α)
    (_hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 8) :
    6 * ε * (α / (8 * (ℓ : ℝ))) ≤ α / 4 := by
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hcoef : 6 * ε / (8 * (ℓ : ℝ)) ≤ 1 / 4 := by
    apply (div_le_iff₀ (show 0 < 8 * (ℓ : ℝ) by positivity)).mpr
    linarith
  calc
    _ = (6 * ε / (8 * (ℓ : ℝ))) * α := by ring
    _ ≤ (1 / 4) * α := mul_le_mul_of_nonneg_right hcoef hα
    _ = _ := by ring

#print axioms eventually_reserved_arm_scales
#print axioms long_cycle_tolerances
#print axioms middle_degree_coefficients
#print axioms column_coefficient_le

end Erdos559.CycleArmScales
