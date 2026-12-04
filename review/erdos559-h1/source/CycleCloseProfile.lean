import CycleMiddleProfile
import CycleMiddleCleaned
import CycleMiddleScales
import CycleLongEmbedding

/-! Clean the middle profile and apply the checked first-free construction through all its prefixes. -/

open unitInterval
open scoped Classical

namespace Erdos559.CycleCloseProfile

open CycleLongClosure CycleLongGeometry CycleMiddleProfile CycleMiddleCleaned
open CycleRegularSlicing CycleMiddlePath CycleLongEmbedding CyclePathClosure CycleBucketCapacities

set_option maxHeartbeats 800000 in
theorem close_middle_profile {N L a b c last m ℓ : ℕ} [NeZero L]
    (p : I) {A G : SimpleGraph (Fin N)} (hGA : G ≤ A)
    (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (ha : a + 1 = ℓ) (hb : b = L - 2 * ℓ) (hcarm : c + 2 = ℓ) (hℓ : 0 < ℓ)
    (T : Fin L → Finset (Fin N)) (u : Fin L → Fin N)
    (P : MiddleProfile G ℓ m hL T)
    (hsize : ∀ i, (T i).card = m)
    (hanchor : ∀ i v, v ∈ T i → G.Adj (u i) v)
    (hexclude : ∀ i, u (i + 1) ∉ T i)
    (hMultiplicity : ∀ v, ((Finset.univ : Finset (Fin L)).filter fun i => u i = v).card ≤ 3)
    {α ε em γ μ β s C δ : ℝ} (hN : 0 < N) (hp : 0 < (p : ℝ))
    (hε : 0 < ε) (hμ : 0 < μ)
    (hratio : μ = α / (16 * (ℓ : ℝ))) (hm : α * N * p ≤ (m : ℝ))
    (hem : em = ε / (1 / (16 * (ℓ : ℝ))))
    (hemPos : 0 < em) (hemSmall : em ≤ 1 / 2) (hεγ : ε ≤ γ / 2)
    (hemγ : em ≤ γ / 2)
    (hreg : ∀ i, γ * (p : ℝ) ≤ (G.edgeDensity (T i) (T (i+1)) : ℝ) ∧
      SparseRegular G ε p (T i) (T (i+1)))
    (hβstart : β ≤ (1 - em) * μ) (hβrow : β ≤ (γ / 2 - em) * (1 - em) * μ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsmall : C ≤ (N : ℝ) * (p : ℝ) ^ 2) (hbudget : 2 * s * C ≤ δ)
    (hD : 0 < β * ((N : ℝ) * (p : ℝ)^2))
    (hprob : ((b * N + 1 : ℕ) : ℝ) * ((last + 1 : ℕ) : ℝ) *
      Real.exp (-(β * ((N : ℝ) * (p : ℝ)^2) / (16 * ((last + 1 : ℕ) : ℝ)))) < 1)
    (hgain : 0 < β * ((N : ℝ) * (p : ℝ)^2) / (2 * ((last + 1 : ℕ) : ℝ)) -
      ((1 + δ) * ((N : ℝ) * (p : ℝ)^2) - (1 - δ) * ((N : ℝ) * (p : ℝ)^2)))
    (hscale : (4 * 3 : ℝ) ≤
      (β * ((N : ℝ) * (p : ℝ)^2) / (2 * ((last + 1 : ℕ) : ℝ)) -
        ((1 + δ) * ((N : ℝ) * (p : ℝ)^2) - (1 - δ) * ((N : ℝ) * (p : ℝ)^2))) *
        (C / ((N : ℝ) * (p : ℝ)^2)))
    (hLength : ((b + 1 : ℕ) : ℝ) ≤ s * (N : ℝ))
    (hterminal : capacity s (N : ℝ) (C / ((N : ℝ) * (p : ℝ)^2)) last = 0)
    (hwindow : DisjointWindow A (p : ℝ) δ) :
    Nonempty (ReservedArmsPath G ℓ T) := by
  let ρ : ℝ := 1 / (16 * (ℓ : ℝ))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hden : 0 < (16 * (ℓ : ℝ)) := by positivity
  have hρhalf : ρ ≤ 1 / 2 := by
    refine (div_le_iff₀ hden).2 ?_
    have h : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  let e := middleIndex hL
  have hret (i : Fin (b + 1)) : ρ * ((T (e i)).card : ℝ) ≤ ((P.B i).card : ℝ) := by
    rw [hsize (e i)]
    dsimp [ρ]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hden).2 (by simpa only [mul_comm (16 * (ℓ : ℝ))] using P.retain i)
  have hμsize (i : Fin (b + 1)) : μ * N * p ≤ ((P.B i).card : ℝ) := by
    rw [hratio]
    refine le_trans ?_ (hret i)
    rw [hsize (e i)]
    have hμeq : α / (16 * (ℓ : ℝ)) * N * p = ρ * (α * N * p) := by
      dsimp [ρ]; ring
    rw [hμeq]
    exact mul_le_mul_of_nonneg_left hm hρ.le
  have hερ : ε ≤ ρ := by
    have hEq : ε = em * ρ := by rw [hem]; exact (div_mul_cancel₀ _ hρ.ne').symm
    rw [hEq]
    exact mul_le_of_le_one_left hρ.le (by linarith)
  have hregB (i : Fin b) :
      γ / 2 * (p : ℝ) ≤ (G.edgeDensity (P.B i.castSucc) (P.B i.succ) : ℝ) ∧
        SparseRegular G em p (P.B i.castSucc) (P.B i.succ) := by
    have he : e i.succ = e i.castSucc + 1 := middleIndex_step hL i
    have hr := hreg (e i.castSucc)
    rw [← he] at hr
    have ht := slice_fraction G hε.le hp.le hερ hρ hρhalf hr.2 hr.1
      (P.sub i.castSucc) (P.sub i.succ) (hret i.castSucc) (hret i.succ)
    have htol : ε / ρ = em := hem.symm
    rw [htol] at ht
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : γ / 2 ≤ γ - ε) hp.le).trans ht.1, ht.2⟩
  obtain ⟨U, _, hU, hstart, hdeg⟩ := clean_middle_lists G hN hemPos hemSmall hp
    p.property.2 hμ hemγ hβstart hβrow P.B hμsize hregB
  let M := extendFinProfile U ∅
  let anchor := extendFinProfile (u ∘ e) (u (e 0))
  have hM (i : Fin (b + 1)) : M i.val = U i := extendFinProfile_val _ _ i
  have hA (i : Fin (b + 1)) : anchor i.val = u (e i) := extendFinProfile_val _ _ i
  have hanch (i : ℕ) (hi : i ≤ b) (v : Fin N) (hv : v ∈ M i) : G.Adj (anchor i) v := by
    let j : Fin (b + 1) := ⟨i, by omega⟩
    rw [show anchor i = u (e j) from hA j]
    exact hanchor _ _ (P.sub j ((hU j).1 ((hM j) ▸ hv)))
  have hexc (i : ℕ) (hi : i < b) : anchor (i + 1) ∉ M i := by
    let j : Fin b := ⟨i, hi⟩
    rw [show anchor (i + 1) = u (e j.succ) from hA j.succ,
      show M i = U j.castSucc from hM j.castSucc]
    change u (middleIndex hL j.succ) ∉ U j.castSucc
    rw [middleIndex_step hL j]
    exact fun h => hexclude _ (P.sub j.castSucc ((hU _).1 h))
  have hmult (v : Fin N) :
      ((Finset.univ : Finset (Fin (b + 1))).filter fun i => anchor i.val = v).card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn e ?_
      (middleIndex_injective hL).injOn).trans (hMultiplicity v)
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA i).symm.trans h⟩
  have hdegree (i : ℕ) (hi : i < b) (v : Fin N) (hv : v ∈ M i) :
      β * ((N : ℝ) * (p : ℝ)^2) ≤ (((M (i + 1)).filter (G.Adj v)).card : ℝ) := by
    let j : Fin b := ⟨i, hi⟩
    rw [show M (i + 1) = U j.succ from hM j.succ]
    exact hdeg j v ((hM j.castSucc) ▸ hv)
  have hsub (i : Fin (b + 1)) : M i.val ⊆ T (middleIndex hL i) := by
    rw [hM i]
    exact (hU i).1.trans (P.sub i)
  refine (long_cycle_of_prepared_lists hGA ℓ hL ha hb hcarm T M anchor P.root P.leftReach
    P.rightReach P.leftReserve P.rightReserve P.disjoint
    P.leftArm P.rightArm hsub
    ?_ ?_ ?_ hanch hexc hmult (by norm_num)
    (by exact_mod_cast hN) hp hs hC hδ hsmall hbudget hD ?_ hdegree hprob hgain hscale
    hLength hterminal hwindow).1
  · intro i hi v hv
    let j : Fin (b + 1) := ⟨i, by omega⟩
    exact P.avoid j _ ((hU j).1 ((hM j) ▸ hv))
  · intro v hv
    exact P.startReach ((hU 0).1 ((show M 0 = U 0 from hM 0) ▸ hv))
  · intro v hv
    exact P.endReach ((hU (Fin.last b)).1 ((show M b = U (Fin.last b) from hM (Fin.last b)) ▸ hv))
  · rw [show M 0 = U 0 from hM 0]
    exact hstart

#print axioms close_middle_profile
end Erdos559.CycleCloseProfile
