import CycleLongClosure
import CycleMiddlePartition

/-!
Run the first-free argument over the whole middle path, then complete the
reserved-arm splice of Conlon–Nenadov–Trujić, Lemma 4.2.
-/

open scoped Classical

namespace Erdos559.CycleLongEmbedding

open CycleLongClosure CyclePathClosure CycleBucketCapacities CycleMiddlePath CycleMiddlePartition

/-- At the prepared long-cycle stage, the middle lists already avoid the
reserved interiors and their two endpoints lie in the two reachable
sets. Minimum forward degree and the ambient common-neighbor window
suffice to construct the middle path and close the cycle. -/
theorem long_cycle_of_prepared_lists {N L a b c Δ last : ℕ} [NeZero L]
    {A G : SimpleGraph (Fin N)} (hG : G ≤ A) (ℓ : ℕ)
    (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (ha : a + 1 = ℓ) (hb : b = L - 2 * ℓ) (hcarm : c + 2 = ℓ)
    (T : Fin L → Finset (Fin N)) (M : ℕ → Finset (Fin N)) (anchor : ℕ → Fin N)
    (root : Fin N) (leftReach rightReach leftReserve rightReserve : Set (Fin N))
    (hdisjoint : Disjoint leftReserve rightReserve)
    (hleft : ∀ x ∈ leftReach, ∃ f : Fin (a + 2) ↪ Fin N,
      f 0 = root ∧ f (Fin.last (a + 1)) = x ∧ Along G f ∧
      (∀ i, f i ∈ T (leftIndex hL i)) ∧ ∀ i : Fin (a + 1), f i.castSucc ∈ leftReserve)
    (hright : ∀ y ∈ rightReach, ∃ f : Fin (c + 3) ↪ Fin N,
      f 0 = root ∧ f (Fin.last (c + 2)) = y ∧ Along G f ∧
      (∀ i, f i ∈ T (rightIndex hL i)) ∧ ∀ i : Fin (c + 1), f (rightInterior i) ∈ rightReserve)
    (hsub : ∀ i : Fin (b + 1), M i.val ⊆ T (middleIndex hL i))
    (havoid : ∀ i ≤ b, ∀ v ∈ M i, v ∉ leftReserve ∧ v ∉ rightReserve)
    (hstartReach : ∀ v ∈ M 0, v ∈ leftReach)
    (hendReach : ∀ v ∈ M b, v ∈ rightReach)
    (hanchored : ∀ i ≤ b, ∀ v ∈ M i, G.Adj (anchor i) v)
    (hexclude : ∀ i < b, anchor (i + 1) ∉ M i)
    (hMultiplicity : ∀ v,
      ((Finset.univ : Finset (Fin (b + 1))).filter fun i => anchor i.val = v).card ≤ Δ)
    (hΔ : 1 ≤ Δ) {p s C δ D : ℝ}
    (hN : 0 < (N : ℝ)) (hp : 0 < p) (hs : 0 ≤ s) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsmall : C ≤ (N : ℝ) * p ^ 2) (hbudget : 2 * s * C ≤ δ)
    (hD : 0 < D) (hstart : D ≤ ((M 0).card : ℝ))
    (hdeg : ∀ i < b, ∀ v ∈ M i, D ≤ (((M (i + 1)).filter (G.Adj v)).card : ℝ))
    (hprob : ((b * N + 1 : ℕ) : ℝ) * ((last + 1 : ℕ) : ℝ) *
      Real.exp (-(D / (16 * ((last + 1 : ℕ) : ℝ)))) < 1)
    (hgain : 0 < D / (2 * ((last + 1 : ℕ) : ℝ)) -
      ((1 + δ) * ((N : ℝ) * p ^ 2) - (1 - δ) * ((N : ℝ) * p ^ 2)))
    (hscale : (4 * Δ : ℝ) ≤
      (D / (2 * ((last + 1 : ℕ) : ℝ)) -
        ((1 + δ) * ((N : ℝ) * p ^ 2) - (1 - δ) * ((N : ℝ) * p ^ 2))) *
        (C / ((N : ℝ) * p ^ 2)))
    (hLength : ((b + 1 : ℕ) : ℝ) ≤ s * (N : ℝ))
    (hterminal : capacity s (N : ℝ) (C / ((N : ℝ) * p ^ 2)) last = 0)
    (hwindow : DisjointWindow A p δ) :
    Nonempty (ReservedArmsPath G ℓ T) ∧
      ∃ f : Fin L ↪ Fin N, (∀ i, f i ∈ T i) ∧ ∀ i, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨mid, hmid, hedges⟩ :=
    exists_middle_path_of_min_degree hG M anchor hanchored hexclude hMultiplicity hΔ
      hN hp hs hC hδ hsmall hbudget hD hstart hdeg hprob hgain hscale hLength hterminal hwindow
  have hw : Nonempty (ReservedArmsPath G ℓ T) :=
    reservedArmsPath_of_middle_path G ℓ hL ha hb hcarm T root leftReach rightReach leftReserve
      rightReserve hdisjoint mid (fun i => hsub i (hmid i))
      (fun i => havoid i.val (Nat.le_of_lt_succ i.isLt) _ (hmid i))
      (along_of_ordered_edges G mid hedges) (hstartReach _ (hmid 0))
      (hendReach _ (by simpa only [Fin.val_last] using hmid (Fin.last b))) hleft hright
  exact ⟨hw, cycle_of_reserved_arms_path G ℓ T hw⟩

#print axioms long_cycle_of_prepared_lists

end Erdos559.CycleLongEmbedding
