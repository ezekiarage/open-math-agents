import CycleBucketCapacities

/-!
The numerical choices for the first-free buckets in the middle path.
They are uniform for every edge density above the nested H1 cutoff.
-/

open Filter

namespace Erdos559.CycleMiddleScales

open CycleBucketCapacities CycleDensity

theorem exists_last_bucket (η : ℝ) (hη : 0 < η) :
    ∃ last : ℕ, 1 < 2 * η * (last : ℝ) := by
  obtain ⟨last, hlast⟩ := exists_nat_gt (1 / (2 * η))
  refine ⟨last, ?_⟩
  simpa only [mul_comm (2 * η)] using
    (div_lt_iff₀ (show 0 < 2 * η by positivity)).mp hlast

theorem eventually_partition_budget (η β : ℝ) (last : ℕ) (hη : 0 < η) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, (N : ℝ) ^ (-1 / 2 + η) ≤ p → ∀ m : ℕ, m ≤ N →
      ((m * N + 1 : ℕ) : ℝ) * ((last + 1 : ℕ) : ℝ) *
        Real.exp (-(β * ((N : ℝ) * p ^ 2) / (16 * ((last + 1 : ℕ) : ℝ)))) < 1 := by
  let k : ℝ := ((last + 1 : ℕ) : ℝ)
  let K := 48 * k / β
  have hk : 0 < k := by dsimp [k]; positivity
  filter_upwards [eventually_counting_log_threshold 1 η K (by norm_num) hη,
    eventually_gt_atTop (2 * (last + 1))] with N hlog hN
  intro p hp m hm
  have hNpos : 0 < N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hNpos
  have htwo : 2 * k < (N : ℝ) := by dsimp [k]; exact_mod_cast hN
  have hlog' := hlog p ((N : ℝ) * p) hp (by simp)
  have hq : K * Real.log N ≤ (N : ℝ) * p ^ 2 := by
    simpa only [pow_two, mul_assoc] using hlog'
  have hscaled := mul_le_mul_of_nonneg_right hq hβ.le
  have hK : K * Real.log N * β = 48 * k * Real.log N := by
    dsimp [K]
    field_simp [hβ.ne']
  rw [hK] at hscaled
  have hdecay : 3 * Real.log N ≤ β * ((N : ℝ) * p ^ 2) / (16 * k) := by
    apply (le_div_iff₀ (show 0 < 16 * k by positivity)).mpr
    linarith only [hscaled, show (3 * Real.log N) * (16 * k) =
      48 * k * Real.log N by ring,
      show (N : ℝ) * p ^ 2 * β = β * ((N : ℝ) * p ^ 2) by ring]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hmR : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hrow : ((m * N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
    have hmono := mul_le_mul_of_nonneg_right hmR hn.le
    have hsquare : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    push_cast
    linarith only [hmono, hsquare, pow_two (N : ℝ)]
  have he : Real.exp (-(β * ((N : ℝ) * p ^ 2) / (16 * k))) ≤
      ((N : ℝ) ^ 3)⁻¹ := by
    calc
      _ ≤ Real.exp (-(3 * Real.log N)) := Real.exp_le_exp.mpr (neg_le_neg hdecay)
      _ = _ := by
        rw [Real.exp_neg, show (3 : ℝ) = (3 : ℕ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn]
  calc
    _ ≤ (2 * (N : ℝ) ^ 2) * k * Real.exp (-(β * ((N : ℝ) * p ^ 2) / (16 * k))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrow hk.le) (Real.exp_nonneg _)
    _ ≤ (2 * (N : ℝ) ^ 2) * k * ((N : ℝ) ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (2 * k) / (N : ℝ) := by field_simp [hn.ne']
    _ < 1 := (div_lt_one hn).mpr htwo

/-- Choose the geometric capacity constants with a fixed tolerance `δ`.
The middle degree after partitioning is `β * (N * p^2) / (2 * (last+1))`. -/
theorem eventually_middle_constants (η β δ : ℝ) (Δ last : ℕ)
    (hη : 0 < η) (hβ : 0 < β) (hδ : 0 < δ)
    (hδsmall : δ ≤ β / (8 * ((last + 1 : ℕ) : ℝ)))
    (hlast : 1 < 2 * η * (last : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 2 * c * C ≤ δ ∧
      ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, (N : ℝ) ^ (-1 / 2 + η) ≤ p →
        let q := (N : ℝ) * p ^ 2
        let D := β * q
        let gain := D / (2 * ((last + 1 : ℕ) : ℝ)) - ((1 + δ) * q - (1 - δ) * q)
        0 < (N : ℝ) ∧ 0 < p ∧ C ≤ q ∧ 0 < D ∧ 0 < gain ∧
          (4 * Δ : ℝ) ≤ gain * (C / q) ∧ capacity c (N : ℝ) (C / q) last = 0 ∧
          ∀ m : ℕ, m ≤ N → ((m * N + 1 : ℕ) : ℝ) * ((last + 1 : ℕ) : ℝ) *
            Real.exp (-(D / (16 * ((last + 1 : ℕ) : ℝ)))) < 1 := by
  let k : ℝ := ((last + 1 : ℕ) : ℝ)
  let t := β / (4 * k)
  let C := (4 * (Δ : ℝ) + 1) / t
  let c := min 1 (δ / (2 * C))
  have hk : 0 < k := by dsimp [k]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hbudget : 2 * c * C ≤ δ := by
    calc
      _ = c * (2 * C) := by ring
      _ ≤ δ := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_right _ _)
  refine ⟨c, C, hc, hc1, hC, hbudget, ?_⟩
  have htends : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * η)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * η)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htends.eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0 : ℕ), eventually_terminal_capacity_zero c C η last hc.le hC.le hlast,
    eventually_partition_budget η β last hη hβ] with N hNpow hN hcap hpart
  intro p hp
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 := (Real.rpow_pos_of_pos hn (-1 / 2 + η)).trans_le hp
  let q := (N : ℝ) * p ^ 2
  let D := β * q
  let gain := D / (2 * k) - ((1 + δ) * q - (1 - δ) * q)
  have hq : 0 < q := by dsimp [q]; positivity
  have hCQ : C ≤ q := hNpow.trans (codegree_scale_le hN η hp)
  have hD : 0 < D := mul_pos hβ hq
  have hHalf : β / (2 * k) = 2 * t := by dsimp [t]; ring
  have hδ' : 2 * δ ≤ t := by
    have hδ'' : δ ≤ β / (8 * k) := hδsmall
    have ht' : 2 * (β / (8 * k)) = t := by dsimp [t]; ring
    linarith
  have hGain : t * q ≤ gain := by
    have hcoef : t ≤ β / (2 * k) - 2 * δ := by linarith
    calc
      _ ≤ (β / (2 * k) - 2 * δ) * q := mul_le_mul_of_nonneg_right hcoef hq.le
      _ = gain := by dsimp [gain, D]; ring
  have hScale : (4 * Δ : ℝ) ≤ gain * (C / q) := by
    have hTC : t * C = 4 * (Δ : ℝ) + 1 := by dsimp [C]; field_simp [ht.ne']
    calc
      _ ≤ t * C := by rw [hTC]; linarith
      _ = (t * q) * (C / q) := by field_simp [hq.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hGain (by positivity)
  exact ⟨hn, hp0, hCQ, hD, (mul_pos ht hq).trans_le hGain, hScale, hcap p hp, hpart p hp⟩

#print axioms exists_last_bucket
#print axioms eventually_partition_budget
#print axioms eventually_middle_constants

end Erdos559.CycleMiddleScales
