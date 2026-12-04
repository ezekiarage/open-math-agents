import CycleArmReachability
import CycleFirstFreeBuckets

/-!
The common-neighbor subtraction applied to a single arm layer. The two
vertices in each constraint share an anchor, so the union estimate here
is the shared-anchor estimate, separate from the disjoint-pair estimate
in the first-free bucket argument.
-/

open scoped Classical

namespace Erdos559.CycleArmStarGrowth

open CycleArmReachability CycleFirstFreeBuckets CycleCommonNeighbors

/-- A common anchor for the next layer lets us subtract the lost edges from
the ambient shared-anchor union. The remaining set is precisely a subset
of the next reachable layer in the sparse graph. -/
theorem forward_card_of_shared_anchor_bounds {V : Type*} [DecidableEq V] [Fintype V]
    (A G : SimpleGraph V) (hGA : G ≤ A) (X Y : Finset V) (a : V)
    {lo hi degree : ℝ} (hanchor : ∀ v ∈ Y, G.Adj a v)
    (hdeg : ∀ u ∈ X, degree ≤ ((Y.filter (G.Adj u)).card : ℝ))
    (hupper : ∀ u ∈ X, ((commonList A {u, a}).card : ℝ) ≤ hi)
    (hlower : lo * (X.card : ℝ) ≤
      ((X.biUnion (fun u => commonList A {u, a})).card : ℝ)) :
    (X.card : ℝ) * (degree - (hi - lo)) ≤ ((forward G X Y).card : ℝ) := by
  apply blocked_bucket_card_bound X (forward G X Y)
    (fun u => commonList A {u, a}) (fun u => Y.filter (G.Adj u)) ?_ ?_ hdeg hupper hlower
  · intro u _ v hv
    obtain ⟨hvY, huv⟩ := Finset.mem_filter.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ∀ x ∈ ({u, a} : Finset V), A.Adj x v
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact hx.symm ▸ hGA huv
    · exact (Finset.mem_singleton.mp hx).symm ▸ hGA (hanchor v hvY)
  · intro u hu v hv
    obtain ⟨hvY, huv⟩ := Finset.mem_filter.mp hv
    exact (mem_forward G X Y v).mpr ⟨hvY, u, hu, huv⟩

/-- The shared-anchor estimates drive the first `k+1` steps. Sparse
regularity does the final step, reaching all but an `ε` fraction. -/
theorem arm_reachability_of_shared_anchor_bounds {V : Type*} [Fintype V]
    (A G : SimpleGraph V) (hGA : G ≤ A) (T : ℕ → Finset V) (anchor : ℕ → V)
    (root : V) {k cut factor : ℕ} {ε γ p lo hi degree : ℝ} (hroot : root ∈ T 0)
    (hfactor : 1 ≤ factor) (hcut : cut ≤ factor ^ k) (hp : 0 < p) (hεγ : ε < γ)
    (hgain : (factor : ℝ) ≤ degree - (hi - lo))
    (hthreshold : ε * ((T (k + 1)).card : ℝ) ≤ (factor : ℝ) * cut)
    (hanchor : ∀ j ≤ k, ∀ v ∈ T (j + 1), G.Adj (anchor j) v)
    (hdeg : ∀ j ≤ k, ∀ u ∈ T j, degree ≤ (((T (j + 1)).filter (G.Adj u)).card : ℝ))
    (hupper : ∀ j ≤ k, ∀ u ∈ T j, ((commonList A {u, anchor j}).card : ℝ) ≤ hi)
    (hlower : ∀ j ≤ k, ∀ X ⊆ T j, X.card ≤ cut →
      lo * (X.card : ℝ) ≤ ((X.biUnion (fun u => commonList A {u, anchor j})).card : ℝ))
    (hdensity : γ * p ≤ (G.edgeDensity (T (k + 1)) (T (k + 2)) : ℝ))
    (hregular : ∀ X ⊆ T (k + 1), ∀ Y ⊆ T (k + 2),
      ε * ((T (k + 1)).card : ℝ) ≤ (X.card : ℝ) →
      ε * ((T (k + 2)).card : ℝ) ≤ (Y.card : ℝ) →
      |(G.edgeDensity X Y : ℝ) - G.edgeDensity (T (k + 1)) (T (k + 2))| ≤ ε * p) :
    ((T (k + 2) \ reachable G T root (k + 2)).card : ℝ) < ε * ((T (k + 2)).card : ℝ) := by
  have grow (j : ℕ) (hj : j ≤ k) (X : Finset V) (hX : X ⊆ T j) (hsize : X.card ≤ cut) :
      factor * X.card ≤ (forward G X (T (j + 1))).card := by
    have hproof := forward_card_of_shared_anchor_bounds A G hGA X (T (j + 1)) (anchor j)
      (hanchor j hj) (fun u hu => hdeg j hj u (hX hu)) (fun u hu => hupper j hj u (hX hu))
      (hlower j hj X hX hsize)
    have hscaled := (mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg X.card)).trans hproof
    exact_mod_cast (by simpa only [mul_comm (factor : ℝ)] using hscaled :
      (factor : ℝ) * X.card ≤ ((forward G X (T (j + 1))).card : ℝ))
  refine terminal_exceptions_lt_of_two_stage_growth G T root
    hroot hfactor hcut hp hεγ (fun j hj => grow j hj.le) ?_ hdensity hregular
  intro X hX hsize
  have hf := grow k le_rfl X hX hsize.le
  rw [hsize] at hf
  exact hthreshold.trans (by exact_mod_cast hf)

#print axioms forward_card_of_shared_anchor_bounds
#print axioms arm_reachability_of_shared_anchor_bounds

end Erdos559.CycleArmStarGrowth
