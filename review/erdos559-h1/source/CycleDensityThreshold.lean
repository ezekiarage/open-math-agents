import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The density comparisons used in Conlon–Nenadov–Trujić, Lemma 4.2
(https://arxiv.org/html/2110.01897v2#S4). These estimates are uniform over
the edge probabilities allowed by the nested Erdős 559 hypothesis.
-/

open Filter

namespace Erdos559.CycleDensity

private theorem eventually_mul_rpow_ge (a t θ K c : ℝ)
    (ht : 0 ≤ t) (hc : 0 < c) (hslack : 0 < a + θ * t) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ θ ≤ p →
      K ≤ c * (n : ℝ) ^ a * p ^ t := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (a + θ * t)) atTop atTop :=
    (tendsto_rpow_atTop hslack).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop (K / c)),
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hpc := Real.rpow_le_rpow (Real.rpow_nonneg hnR.le θ) hp ht
  calc
    K ≤ c * (n : ℝ) ^ (a + θ * t) := by
      simpa only [mul_comm c] using (div_le_iff₀ hc).1 hn
    _ = c * (n : ℝ) ^ a * ((n : ℝ) ^ θ) ^ t := by
      rw [Real.rpow_add hnR, Real.rpow_mul hnR.le, mul_assoc]
    _ ≤ c * (n : ℝ) ^ a * p ^ t := by
      exact mul_le_mul_of_nonneg_left hpc (mul_nonneg hc.le (Real.rpow_nonneg hnR.le _))

/-- The power in the nested hypothesis absorbs any fixed constant in the
cycle counting threshold at layer size at least `c * n * p`. -/
theorem eventually_counting_threshold (ℓ : ℕ) (η K c : ℝ)
    (hℓ : 5 ≤ ℓ) (hη : 1 < η * (4 * ℓ - 6)) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ p m : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      c * n * p ≤ m → K ≤ p * m ^ (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)) := by
  let a := ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : 0 < (ℓ : ℝ) - 1 := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have hidentity :
      a + (-1 / 2 + η) * (a + 1) = (η * (4 * ℓ - 6) - 1) / (2 * ((ℓ : ℝ) - 1)) := by
    dsimp [a]
    field_simp [hden.ne']
    ring
  have hslack : 0 < a + (-1 / 2 + η) * (a + 1) := by
    rw [hidentity]
    exact div_pos (sub_pos.mpr hη) (by positivity)
  filter_upwards [eventually_mul_rpow_ge a (a + 1) (-1 / 2 + η) K (c ^ a)
      (by linarith) (Real.rpow_pos_of_pos hc _) hslack,
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro p m hp hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp0 : 0 < p := (Real.rpow_pos_of_pos hnR _).trans_le hp
  have hprod : 0 ≤ c * n * p := by positivity
  calc
    K ≤ c ^ a * (n : ℝ) ^ a * p ^ (a + 1) := hn p hp
    _ = p * (c * n * p) ^ a := by
      rw [Real.rpow_add hp0, Real.rpow_one, Real.mul_rpow (by positivity : 0 ≤ c * n) hp0.le,
        Real.mul_rpow hc.le hnR.le]
      ring
    _ ≤ p * m ^ a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hprod hm ha) hp0.le

/-- Above the nested edge-density cutoff, the expected codegree has a uniform
positive-power lower bound. -/
theorem codegree_scale_le {n : ℕ} (hn : 0 < n) (η : ℝ) {p : ℝ}
    (hp : (n : ℝ) ^ (-1 / 2 + η) ≤ p) :
    (n : ℝ) ^ (2 * η) ≤ n * p ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ = (n : ℝ) * ((n : ℝ) ^ (-1 / 2 + η)) ^ 2 := by
      have hsq : ((n : ℝ) ^ (-1 / 2 + η)) ^ 2 =
          (n : ℝ) ^ ((-1 / 2 + η) * 2) := by
        simpa using (Real.rpow_mul_natCast hnR.le (-1 / 2 + η) 2).symm
      rw [hsq]
      conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnR]
      congr 1
      ring
    _ ≤ n * p ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hnR.le _) hp 2) hnR.le

/-- Even after shrinking a list by a fixed positive fraction, its size is
eventually above the logarithmic cutoff in the counting lemma. -/
theorem eventually_counting_log_threshold (Ncoeff η K : ℝ)
    (hc : 0 < Ncoeff) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ p m : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      Ncoeff * n * p ≤ m → K * Real.log n ≤ m * p := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 1
    (show 0 < 2 * η by positivity)).const_mul_left (K / Ncoeff)).bound zero_lt_one
  filter_upwards [Tendsto.eventually tendsto_natCast_atTop_atTop hsmall,
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro p m hp hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp0 := (Real.rpow_pos_of_pos hnR (-1 / 2 + η)).trans_le hp
  have hlog : (K / Ncoeff) * Real.log n ≤ (n : ℝ) ^ (2 * η) := by
    have habs : |(K / Ncoeff) * Real.log n| ≤ (n : ℝ) ^ (2 * η) := by
      simpa [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hnR.le (2 * η))] using hn
    exact (le_abs_self _).trans habs
  have hpower := codegree_scale_le hnpos η hp
  calc
    K * Real.log n = Ncoeff * ((K / Ncoeff) * Real.log n) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
    _ ≤ Ncoeff * (n * p ^ 2) := mul_le_mul_of_nonneg_left (hlog.trans hpower) hc.le
    _ = (Ncoeff * n * p) * p := by ring
    _ ≤ m * p := mul_le_mul_of_nonneg_right hm hp0.le

/-- Enough vertices remain after taking an integral quota in bounded cycles. -/
theorem eventually_large_candidate_list (α η : ℝ) (M : ℕ) (hα : 0 < α) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      M ≤ ⌈α * n * p⌉₊ := by
  filter_upwards [eventually_mul_rpow_ge 1 1 (-1 / 2 + η) M α
    (by norm_num) hα (by linarith)] with n hn
  intro p hp
  have h := (hn p hp).trans (by
    simp only [Real.rpow_one]
    exact Nat.le_ceil (α * n * p))
  exact_mod_cast h

/-- After `ℓ` steps the scale `(n * p^2)^ℓ` exceeds any fixed multiple of
the list scale `n * p`. This is the numerical condition for the two arms
in the long-cycle argument. -/
theorem eventually_arm_scale (ℓ : ℕ) (η K : ℝ)
    (hℓ : 5 ≤ ℓ) (hη : 1 < η * (4 * ℓ - 6)) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      K * (n * p) ≤ ((n : ℝ) * p ^ 2) ^ ℓ := by
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hηpos : 0 < η := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 4 * (ℓ : ℝ) - 6 by linarith)
    linarith
  have hslack : 0 < (ℓ : ℝ) - 1 + (-1 / 2 + η) * (2 * (ℓ : ℝ) - 1) := by
    nlinarith
  filter_upwards [eventually_mul_rpow_ge ((ℓ : ℝ) - 1) (2 * (ℓ : ℝ) - 1)
      (-1 / 2 + η) K 1 (by linarith) (by norm_num) hslack,
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp0 := (Real.rpow_pos_of_pos hnR (-1 / 2 + η)).trans_le hp
  have hscale := mul_le_mul_of_nonneg_right (hn p hp) (mul_nonneg hnR.le hp0.le)
  calc
    K * (n * p) ≤ (1 * (n : ℝ) ^ ((ℓ : ℝ) - 1) * p ^ (2 * (ℓ : ℝ) - 1)) *
        (n * p) := hscale
    _ = ((n : ℝ) ^ ((ℓ : ℝ) - 1) * n) * (p ^ (2 * (ℓ : ℝ) - 1) * p) := by ring
    _ = ((n : ℝ) * p ^ 2) ^ ℓ := by
      have hn_pow : (n : ℝ) ^ ((ℓ : ℝ) - 1) * n = (n : ℝ) ^ ℓ := by
        calc
          _ = (n : ℝ) ^ (((ℓ : ℝ) - 1) + 1) := by rw [Real.rpow_add hnR, Real.rpow_one]
          _ = _ := by rw [sub_add_cancel, Real.rpow_natCast]
      have hp_pow : p ^ (2 * (ℓ : ℝ) - 1) * p = (p ^ 2) ^ ℓ := by
        calc
          _ = p ^ (2 * (ℓ : ℝ) - 1 + 1) := by rw [Real.rpow_add hp0, Real.rpow_one]
          _ = _ := by rw [sub_add_cancel, Real.rpow_mul_natCast hp0.le, Real.rpow_ofNat]
      rw [hn_pow, hp_pow, mul_pow]

/-- The first ℓ−2 steps suffice to reach a constant multiple of 1/p when
each grows by a fixed fraction of the codegree scale. -/
theorem eventually_arm_frontier (ℓ : ℕ) (η K c : ℝ)
    (hℓ : 5 ≤ ℓ) (hη : 1 < η * (4 * ℓ - 6)) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      K ≤ p * (c * n * p ^ 2) ^ (ℓ - 2) := by
  let k := ℓ - 2
  have hk : (k : ℝ) = (ℓ : ℝ) - 2 := by
    exact Nat.cast_sub (by omega)
  have hslack : 0 < (k : ℝ) + (-1 / 2 + η) * (2 * (k : ℝ) + 1) := by
    rw [hk]
    nlinarith
  filter_upwards [eventually_mul_rpow_ge (k : ℝ) (2 * (k : ℝ) + 1)
      (-1 / 2 + η) K (c ^ k) (by positivity) (pow_pos hc _) hslack,
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp0 := (Real.rpow_pos_of_pos hnR (-1 / 2 + η)).trans_le hp
  calc
    K ≤ c ^ k * (n : ℝ) ^ (k : ℝ) * p ^ (2 * (k : ℝ) + 1) := hn p hp
    _ = p * (c * n * p ^ 2) ^ k := by
      rw [Real.rpow_natCast, Real.rpow_add hp0, Real.rpow_one, Real.rpow_mul_natCast hp0.le,
        Real.rpow_ofNat, mul_pow, mul_pow]
      ring

/-- The same frontier estimate holds with an integral growth factor. -/
theorem eventually_rounded_arm_frontier (ℓ : ℕ) (η K c : ℝ)
    (hℓ : 5 ≤ ℓ) (hη : 1 < η * (4 * ℓ - 6)) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      K ≤ p * (⌊c * n * p ^ 2⌋₊ : ℝ) ^ (ℓ - 2) := by
  have hℓR : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hηpos : 0 < η := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ 4 * (ℓ : ℝ) - 6)
    linarith
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * η)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * η)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_arm_frontier ℓ η K (c / 2) hℓ hη (by positivity),
    hpow.eventually (eventually_ge_atTop (2 / c)), eventually_gt_atTop (0 : ℕ)] with n h hn hn0
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0 := (Real.rpow_pos_of_pos hnR (-1 / 2 + η)).trans_le hp
  have hlarge : 2 ≤ c * n * p ^ 2 := by
    have h := (div_le_iff₀ hc).1 (hn.trans (codegree_scale_le hn0 η hp))
    linarith only [show ((n : ℝ) * p ^ 2) * c = c * n * p ^ 2 by ring, h]
  have hfloor := Nat.lt_floor_add_one (c * n * p ^ 2)
  have hsmall : (c / 2) * n * p ^ 2 ≤ (⌊c * n * p ^ 2⌋₊ : ℝ) := by
    linarith only [hlarge, hfloor, show (c / 2) * n * p ^ 2 = (c * n * p ^ 2) / 2 by ring]
  exact (h p hp).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hsmall _) hp0.le)

/-- The integral cutoff is reached after `ℓ−2` growth steps and still
has size comparable to `δ/p` when `p` is large. -/
theorem eventually_rounded_arm_cut (ℓ : ℕ) (η δ c : ℝ)
    (hℓ : 5 ≤ ℓ) (hη : 1 < η * (4 * ℓ - 6)) (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      max 1 ⌊δ / p⌋₊ ≤ ⌊c * n * p ^ 2⌋₊ ^ (ℓ - 2) ∧
        δ / 2 ≤ (max 1 ⌊δ / p⌋₊ : ℕ) * p := by
  filter_upwards [eventually_rounded_arm_frontier ℓ η δ c hℓ hη hc,
    eventually_gt_atTop (0 : ℕ)] with n h hn
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 := (Real.rpow_pos_of_pos hnR (-1 / 2 + η)).trans_le hp
  let r : ℕ := ⌊c * n * p ^ 2⌋₊ ^ (ℓ - 2)
  have hr : δ / p ≤ (r : ℝ) := by
    apply (div_le_iff₀ hp0).2
    simpa [r, mul_comm p] using h p hp
  constructor
  · have hrp : (0 : ℝ) < r := (div_pos hδ hp0).trans_le hr
    have hrn : 0 < r := by exact_mod_cast hrp
    refine max_le hrn ?_
    exact_mod_cast (Nat.floor_le (div_nonneg hδ.le hp0.le)).trans hr
  · let t : ℕ := max 1 ⌊δ / p⌋₊
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast (le_max_left 1 ⌊δ / p⌋₊)
    have hbelow : δ / p / 2 ≤ (t : ℝ) := by
      by_cases hsmall : δ / p ≤ 2
      · linarith
      · have hb := Nat.lt_floor_add_one (δ / p)
        have hcast : (⌊δ / p⌋₊ : ℝ) ≤ t := by
          exact_mod_cast (le_max_right 1 ⌊δ / p⌋₊)
        linarith
    have hprod := mul_le_mul_of_nonneg_right hbelow hp0.le
    have hcontract : (δ / p / 2) * p = δ / 2 := by field_simp [hp0.ne']
    rw [hcontract] at hprod
    exact hprod

/-- The probability union bounds can use fixed error tolerance at every
allowed density. The same cutoff also controls the anchor vertices that
are excluded when computing the exact expectation. -/
theorem eventually_uniform_neighbor_scales (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p → p ≤ 1 →
      5 * Real.log n ≤ δ ^ 2 * ((n : ℝ) * p ^ 2) / 256 ∧
        2 ≤ (δ / 8) * ((n : ℝ) * p ^ 2) ∧ 16 ≤ (n : ℝ) * p ∧ 16 ≤ δ * n := by
  let K := 1280 / δ ^ 2
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * η)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * η)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_counting_log_threshold 1 η K (by norm_num) hη,
    hpow.eventually (eventually_ge_atTop (max 16 (16 / δ))),
    eventually_gt_atTop (0 : ℕ)] with n hlog hlarge hn
  intro p hp hp1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 := (Real.rpow_pos_of_pos hnR (-1 / 2 + η)).trans_le hp
  have hμ := hlarge.trans (codegree_scale_le hn η hp)
  have hδμ : 16 ≤ δ * ((n : ℝ) * p ^ 2) := by
    simpa only [mul_comm δ] using (div_le_iff₀ hδ).1 ((le_max_right 16 (16 / δ)).trans hμ)
  have hμp : (n : ℝ) * p ^ 2 ≤ n * p :=
    mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right hp1 hp0.le]) hnR.le
  have hpn := mul_le_of_le_one_right hnR.le hp1
  have hlog' := hlog p (n * p) hp (by simp)
  have hlog'' : K * Real.log n ≤ (n : ℝ) * p ^ 2 := by
    simpa only [pow_two, mul_assoc] using hlog'
  have hmul := mul_le_mul_of_nonneg_left hlog'' (sq_nonneg δ)
  have hconst : δ ^ 2 * K = 1280 := by
    dsimp [K]
    field_simp [hδ.ne']
  rw [← mul_assoc, hconst] at hmul
  exact ⟨by linarith only [hmul], by nlinarith only [hδμ],
    (le_max_left 16 (16 / δ)).trans (hμ.trans hμp),
    hδμ.trans (mul_le_mul_of_nonneg_left (hμp.trans hpn) hδ.le)⟩

#print axioms eventually_large_candidate_list
#print axioms eventually_counting_log_threshold
#print axioms eventually_counting_threshold
#print axioms eventually_arm_scale
#print axioms eventually_rounded_arm_frontier
#print axioms eventually_rounded_arm_cut
#print axioms eventually_uniform_neighbor_scales

end Erdos559.CycleDensity
