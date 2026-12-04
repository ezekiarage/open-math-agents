import CycleDensityThreshold
import Mathlib.Algebra.Order.Floor.Semiring

/-!
The rounded geometric occupancies from Conlon–Nenadov–Trujić, Lemma 4.1.
At the density of nested H1 the terminal bucket has capacity zero uniformly
over the allowed probabilities.
-/

open Filter
open scoped Topology

namespace Erdos559.CycleBucketCapacities

/-- Occupancy thresholds with their exact integer rounding. -/
noncomputable def capacity (c n ratio : ℝ) (j : ℕ) : ℕ :=
  ⌊c * n * ratio ^ j⌋₊

/-- A one-vertex overflow at step `j+1` is enough for the strict inequality
in the preceding bucket's occupancy argument. -/
theorem capacity_step {c n ratio gain factor : ℝ} (j : ℕ)
    (hc : 0 ≤ c) (hn : 0 ≤ n) (hr : 0 ≤ ratio) (hg : 0 < gain)
    (hf : 0 ≤ factor) (hscale : factor ≤ gain * ratio) :
    (capacity c n ratio j : ℝ) * factor <
      (capacity c n ratio (j + 1) + 1 : ℝ) * gain := by
  have hfloor : (capacity c n ratio j : ℝ) ≤ c * n * ratio ^ j :=
    Nat.floor_le (by positivity)
  have hnext : c * n * ratio ^ (j + 1) < (capacity c n ratio (j + 1) + 1 : ℝ) :=
    Nat.lt_floor_add_one _
  calc
    _ ≤ (c * n * ratio ^ j) * factor := mul_le_mul_of_nonneg_right hfloor hf
    _ ≤ (c * n * ratio ^ j) * (gain * ratio) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (c * n * ratio ^ (j + 1)) * gain := by rw [pow_succ]; ring
    _ < _ := mul_lt_mul_of_pos_right hnext hg

/-- Rounding permits one test in the dense regime and keeps all larger
families inside the prescribed uniform-neighborhood window. -/
theorem quota_bound {x q : ℝ} (hq : 2 * x ≤ q) :
    ⌊x⌋₊ + 1 ≤ max 1 ⌊q⌋₊ := by
  by_cases hx : x < 1
  · rw [Nat.floor_eq_zero.mpr hx, zero_add]
    exact le_max_left _ _
  · have hx1 : 1 ≤ x := le_of_not_gt hx
    apply le_trans _ (le_max_right 1 _)
    apply Nat.le_floor
    have hfloor := Nat.floor_le (show 0 ≤ x by linarith)
    push_cast
    linarith

theorem capacity_test_quota {c n C p δ : ℝ} (j : ℕ)
    (hc : 0 ≤ c) (hn : 0 < n) (hC : 0 ≤ C) (hp : 0 < p)
    (hsmall : C ≤ n * p ^ 2) (hbudget : 2 * c * C ≤ δ) :
    capacity c n (C / (n * p ^ 2)) (j + 1) + 1 ≤ max 1 ⌊δ / p ^ 2⌋₊ := by
  have hμ : 0 < n * p ^ 2 := by positivity
  have hr0 : 0 ≤ C / (n * p ^ 2) := div_nonneg hC hμ.le
  have hr1 : C / (n * p ^ 2) ≤ 1 := (div_le_one hμ).mpr hsmall
  apply quota_bound
  calc
    _ ≤ (2 * c * n) * (C / (n * p ^ 2)) := by
      have h : (C / (n * p ^ 2)) ^ (j + 1) ≤ C / (n * p ^ 2) := by
        rw [pow_succ]
        exact mul_le_of_le_one_left hr0 (pow_le_one₀ hr0 hr1)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * c * n by positivity)
    _ = (2 * c * C) / p ^ 2 := by
      field_simp [hn.ne', hp.ne']
    _ ≤ δ / p ^ 2 := div_le_div_of_nonneg_right hbudget (sq_nonneg p)

/-- The last bucket is empty once the geometric threshold drops below one. -/
theorem eventually_terminal_capacity_zero (c C η : ℝ) (z : ℕ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hsteps : 1 < 2 * η * z) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ) ^ (-1 / 2 + η) ≤ p →
      capacity c n (C / ((n : ℝ) * p ^ 2)) z = 0 := by
  have hexp : 0 < 2 * η * z - 1 := sub_pos.mpr hsteps
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 * η * z - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hlimit : Tendsto (fun n : ℕ => (c * C ^ z) * (n : ℝ) ^ (1 - 2 * η * z))
      atTop (𝓝 0) := by
    have hidentity : -(2 * η * z - 1) = 1 - 2 * η * z := by ring
    simpa [hidentity] using hbase.const_mul (c * C ^ z)
  filter_upwards [hlimit.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop (0 : ℕ)] with n hlimit hn
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow := Erdos559.CycleDensity.codegree_scale_le hn η hp
  have hlower : 0 < (n : ℝ) ^ (2 * η) := Real.rpow_pos_of_pos hnR _
  have hμ := hlower.trans_le hpow
  have hratio := div_le_div_of_nonneg_left hC hlower hpow
  refine Nat.floor_eq_zero.mpr ((?_ : c * n * (C / ((n : ℝ) * p ^ 2)) ^ z ≤
    (c * C ^ z) * (n : ℝ) ^ (1 - 2 * η * z)).trans_lt hlimit)
  calc
    _ ≤ c * n * (C / ((n : ℝ) ^ (2 * η))) ^ z :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hC hμ.le) hratio z)
        (mul_nonneg hc hnR.le)
    _ = _ := by
      rw [div_pow, ← Real.rpow_mul_natCast hnR.le, Real.rpow_sub hnR, Real.rpow_one]
      ring

#print axioms capacity_step
#print axioms capacity_test_quota
#print axioms eventually_terminal_capacity_zero

end Erdos559.CycleBucketCapacities
