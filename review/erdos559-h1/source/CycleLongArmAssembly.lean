import CycleMiddleProfile
import CycleArmColumnCap

/-! Prepare two reserved arms from the original cyclic lists and the ambient event. -/

open unitInterval
open scoped Classical BigOperators

namespace Erdos559.CycleLongArmAssembly

open CycleLongClosure CycleLongGeometry CycleMiddleProfile CyclePreparedArms CycleRegularSlicing
open CycleArmColumnCap

set_option maxHeartbeats 800000 in
theorem prepare_middle_of_regular_cycle {N L k b m factor : ℕ} [NeZero L]
    (p : I) (hp : 0 < (p : ℝ)) {A G : SimpleGraph (Fin N)} (hGA : G ≤ A)
    (hL : (k + 2) + (b + 1) + (k + 1) = L) (hb : 0 < b) (hm : 4 * (k + 2) ≤ m)
    (T : Fin L → Finset (Fin N)) (u : Fin L → Fin N)
    (hsize : ∀ i, (T i).card = m)
    (hanchor : ∀ i v, v ∈ T i → G.Adj (u i) v)
    (hexclude : ∀ i, u (i + 1) ∉ T i ∧ u i ∉ T (i + 1))
    {ε ea γ δ β : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hreg : ∀ i, γ * (p : ℝ) ≤ (G.edgeDensity (T i) (T (i+1)) : ℝ) ∧
      SparseRegular G ε p (T i) (T (i+1)))
    (hGood : A ∈ longGood p δ β)
    (hfactor : 1 ≤ factor) (hbigPos : 0 < rowTarget N p)
    (hbigPower : rowTarget N p ≤ factor ^ k)
    (hsmallJump : rowTarget N p ≤ factor * max 1 ⌊δ / (p : ℝ)⌋₊)
    (hea : ea = ε / (1 / (8 * ((k + 2 : ℕ) : ℝ))))
    (hArmE : ea ≤ min (1 / 8) ((γ / 2) / 100))
    (hArmGain : (factor : ℝ) ≤
      (γ / 2 - ea) * (p : ℝ) * ((1 - ea) * (m / (4 * (k + 2)) : ℕ)) -
          2 * δ * ((N : ℝ) * (p : ℝ)^2))
    (hArmBudget : 2 * ea * (m / (4 * (k + 2)) : ℕ) ≤ (columnTarget β N p : ℝ))
    (hArmStrict : 2 * (columnTarget β N p : ℝ) <
      (γ / 2 - ea) * ((1 - ea) * (m / (4 * (k + 2)) : ℕ))) :
    Nonempty (MiddleProfile G (k + 2) m (a := k + 1) (b := b) (c := k) hL T) := by
  let ℓ := k + 2
  let ρ : ℝ := 1 / (8 * (ℓ : ℝ))
  let q := m / (4 * ℓ)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; omega
  have hmpos : 0 < m := by omega
  have hq : 0 < q := by dsimp [q]; exact Nat.div_pos hm (by positivity)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρhalf : ρ ≤ 1 / 2 := by
    refine (div_le_iff₀ (by positivity : 0 < 8 * (ℓ : ℝ))).2 ?_
    have h : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hea' : ea = ε / ρ := hea
  have heapos : 0 < ea := by rw [hea']; exact div_pos hε hρ
  have heal : ea ≤ 1 / 8 := hArmE.trans (min_le_left _ _)
  have heag : ea ≤ (γ / 2) / 100 := hArmE.trans (min_le_right _ _)
  have hεeq : ε = ea * ρ := by rw [hea']; exact (div_mul_cancel₀ _ hρ.ne').symm
  have hεret : ε ≤ ρ := by rw [hεeq]; exact mul_le_of_le_one_left hρ.le (by linarith)
  have hεgam : ε ≤ γ / 2 := by
    rw [hεeq]
    exact (mul_le_of_le_one_right heapos.le (by linarith)).trans (by linarith)
  obtain ⟨U, hU, hUsize, hdis⟩ :=
    reserve_for_cut ℓ m hℓ hm (a := k + 1) (b := b) (c := k) hL rfl rfl T hsize
  have hRet (i : Fin L) : ρ * ((T i).card : ℝ) ≤ ((U i).card : ℝ) := by
    have h : (m : ℝ) ≤ (8 * ℓ : ℝ) * (U i).card := by exact_mod_cast (hU i).2
    rw [hsize i]
    dsimp [ρ]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity : 0 < 8 * (ℓ : ℝ))).2 (by
      simpa only [mul_comm (8 * (ℓ : ℝ))] using h)
  have hRegU (i : Fin L) :
      γ / 2 * (p : ℝ) ≤ (G.edgeDensity (U i) (U (i+1)) : ℝ) ∧
        SparseRegular G ea p (U i) (U (i+1)) := by
    have hs := slice_cycle G hε.le hp.le hεret hρ hρhalf hreg
      (fun i => ⟨(hU i).1, hRet i⟩) i
    refine ⟨(mul_le_mul_of_nonneg_right (by linarith : γ / 2 ≤ γ - ε) hp.le).trans hs.1, ?_⟩
    simpa only [hea'] using hs.2
  have hcolumn (X Y : Finset (Fin N)) (hX : X.card = rowTarget N p)
      (hd : Disjoint X Y) (hY : (Y.card : ℝ) ≤ columnTarget β N p) :
      (∑ x ∈ X, ((Y.filter (A.Adj x)).card : ℝ)) ≤
        2 * (p : ℝ) * X.card * columnTarget β N p := by
    have hy : Y.card ≤ columnTarget β N p := by exact_mod_cast hY
    simpa only [hX] using hGood.2 X Y hX hy hd
  have prepare (e : Fin (k + 2 + 1) → Fin L) (hinj : Function.Injective e)
      (hprotect : ∀ i, e i ∈ reservedIndices hL)
      (orient : ∀ i : Fin (k + 2),
        e i.succ = e i.castSucc + 1 ∨ e i.castSucc = e i.succ + 1) :
      Nonempty (PreparedArm G ea (U ∘ e)) := by
    have hOut (i : Fin (k + 2)) : u (e i.succ) ∉ U (e i.castSucc) := by
      intro hx
      rcases orient i with h | h
      · rw [h] at hx
        exact (hexclude (e i.castSucc)).1 ((hU _).1 hx)
      · rw [h] at hx
        exact (hexclude (e i.succ)).2 ((hU _).1 hx)
    have hPairs (i : Fin (k + 2)) :
        γ / 2 * (p : ℝ) ≤ (G.edgeDensity (U (e i.castSucc)) (U (e i.succ)) : ℝ) ∧
          SparseRegular G ea p (U (e i.castSucc)) (U (e i.succ)) := by
      rcases orient i with h | h
      · rw [h]
        exact hRegU _
      · rw [h]
        exact pair_regular_symm G _ _ (hRegU _)
    exact prepare_arm p A G hGA (γ := γ / 2) (budget := (columnTarget β N p : ℝ))
      (C := 2) heapos (by linarith) (by linarith only [heag, hγ]) hp hδ
      (U ∘ e) (u ∘ e) hq (fun i => hUsize _ (hprotect i))
      (fun i j h => hdis _ (hprotect i) _ (fun hij => h (hinj hij)))
      (fun i v hv => hanchor _ _ ((hU _).1 hv)) hOut hPairs hGood.1.1 hGood.1.2
      hfactor hbigPos hbigPower hsmallJump hArmGain hArmBudget hArmStrict hcolumn
  obtain ⟨left⟩ := prepare (leftIndex hL) (leftIndex_injective hL)
    (left_protected hL) (fun i => Or.inl (leftIndex_step hL i))
  obtain ⟨right⟩ := prepare (rightIndex hL) (rightIndex_injective hL)
    (right_protected hL) (fun i => Or.inr (rightIndex_step hL i))
  exact middle_profile_of_prepared_arms G ℓ m (by linarith : ea ≤ 1 / 4) hmpos hb hL T U hU hdis left right

#print axioms prepare_middle_of_regular_cycle
end Erdos559.CycleLongArmAssembly
