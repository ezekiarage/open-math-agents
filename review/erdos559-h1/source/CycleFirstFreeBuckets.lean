import CycleBucketPairs
import CycleBucketCapacities
import CycleCommonNeighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The deterministic overflow argument in Conlon–Nenadov–Trujić, Lemma 4.1.
It uses the uniform common-neighborhood estimates of Lemma 3.1 as inputs.
-/

open scoped BigOperators Classical

namespace Erdos559.CycleFirstFreeBuckets

open CycleBucketPairs CycleBucketCapacities CycleCommonNeighbors

/-- Subtract each ineligible list from the ambient common-neighbor union.
Every eligible candidate of the selected rows is already occupied. -/
theorem blocked_bucket_card_bound {ι V : Type*} [DecidableEq V]
    (J : Finset ι) (occupied : Finset V) (ambient eligible : ι → Finset V)
    {lo hi degree : ℝ}
    (hsub : ∀ i ∈ J, eligible i ⊆ ambient i)
    (hblocked : ∀ i ∈ J, eligible i ⊆ occupied)
    (hdeg : ∀ i ∈ J, degree ≤ ((eligible i).card : ℝ))
    (hupper : ∀ i ∈ J, ((ambient i).card : ℝ) ≤ hi)
    (hlower : lo * (J.card : ℝ) ≤ ((J.biUnion ambient).card : ℝ)) :
    (J.card : ℝ) * (degree - (hi - lo)) ≤ (occupied.card : ℝ) := by
  let lost (i : ι) := ambient i \ eligible i
  have hcover : J.biUnion ambient ⊆ occupied ∪ J.biUnion lost := by
    intro w hw
    obtain ⟨i, hiJ, hwi⟩ := Finset.mem_biUnion.mp hw
    by_cases hwgood : w ∈ eligible i
    · exact Finset.mem_union.mpr (Or.inl (hblocked i hiJ hwgood))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨i, hiJ, Finset.mem_sdiff.mpr ⟨hwi, hwgood⟩⟩))
  have hlost (i : ι) (hiJ : i ∈ J) : ((lost i).card : ℝ) ≤ hi - degree := by
    have hsplit : ((lost i).card : ℝ) + ((eligible i).card : ℝ) =
        ((ambient i).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (hsub i hiJ)
    linarith only [hsplit, hdeg i hiJ, hupper i hiJ]
  have htotal : ((J.biUnion ambient).card : ℝ) ≤
      (occupied.card : ℝ) + (J.card : ℝ) * (hi - degree) := by
    have hunion : (J.biUnion ambient).card ≤ occupied.card + ∑ i ∈ J, (lost i).card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum : ∑ i ∈ J, ((lost i).card : ℝ) ≤ (J.card : ℝ) * (hi - degree) := by
      calc
        _ ≤ ∑ _i ∈ J, (hi - degree) := Finset.sum_le_sum hlost
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    exact (by exact_mod_cast hunion : ((J.biUnion ambient).card : ℝ) ≤
      (occupied.card : ℝ) + ∑ i ∈ J, ((lost i).card : ℝ)).trans (add_le_add le_rfl hsum)
  nlinarith only [hlower, htotal]

/-- The used vertices in one bucket of an injective partial embedding. -/
def occupiedAt {ι V : Type*} (records : Finset ι)
    (assigned : ι ↪ V) (bucket : ι → ℕ) (j : ℕ) : Finset V :=
  (records.filter fun i => bucket i = j).map assigned

/-- Membership uses the same event as the checked binomial probabilities. -/
noncomputable def commonList {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) (anchors : Finset V) : Finset V :=
  Finset.univ.filter fun w => A ∈ commonNeighbor anchors w

/-- An overflow in bucket `j+1` supplies a small family of rows. The greedy
packing selects disjoint pairs, then the ambient estimates and first-free
constraint force an overflow in bucket `j`. -/
theorem overflow_from_next_bucket {ι V : Type*} [DecidableEq ι] [DecidableEq V] [Fintype V]
    (A : SimpleGraph V) (records : Finset ι) (assigned : ι ↪ V)
    (bucket : ι → ℕ) (eligible : ι → ℕ → Finset V) (pred anchor : ι → V)
    (Δ maxTests j nextCap prevCap : ℕ) {lo hi degree : ℝ}
    (hgain : 0 ≤ degree - (hi - lo))
    (hquota : nextCap + 1 ≤ maxTests)
    (hscale : (prevCap : ℝ) * (4 * Δ) < (nextCap + 1 : ℝ) * (degree - (hi - lo)))
    (hneq : ∀ i ∈ records, j < bucket i → pred i ≠ anchor i)
    (hpred : ∀ v, (records.filter fun i => j < bucket i ∧ pred i = v).card ≤ Δ)
    (hanchor : ∀ v, (records.filter fun i => j < bucket i ∧ anchor i = v).card ≤ Δ)
    (hsub : ∀ i ∈ records, j < bucket i →
      eligible i j ⊆ commonList A {pred i, anchor i})
    (hblocked : ∀ i ∈ records, j < bucket i →
      eligible i j ⊆ occupiedAt records assigned bucket j)
    (hdeg : ∀ i ∈ records, j < bucket i → degree ≤ ((eligible i j).card : ℝ))
    (hupper : ∀ i ∈ records, j < bucket i → ((commonList A {pred i, anchor i}).card : ℝ) ≤ hi)
    (hlower : ∀ J : Finset ι, J ⊆ records → J.card ≤ maxTests →
      (∀ i ∈ J, ({pred i, anchor i} : Finset V).card = 2) →
      (∀ i ∈ J, ∀ k ∈ J, i ≠ k →
        Disjoint ({pred i, anchor i} : Finset V) {pred k, anchor k}) →
      lo * (J.card : ℝ) ≤ ((J.biUnion (fun i => commonList A {pred i, anchor i})).card : ℝ))
    (hnext : nextCap < (occupiedAt records assigned bucket (j + 1)).card) :
    prevCap < (occupiedAt records assigned bucket j).card := by
  let next := records.filter fun i => bucket i = j + 1
  have hn : nextCap + 1 ≤ next.card := by
    simpa only [occupiedAt, Finset.card_map, next] using (Nat.succ_le_of_lt hnext)
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hn
  have hSr : S ⊆ records := hS.trans (Finset.filter_subset _ _)
  have hstep (i : ι) (hi : i ∈ S) : j < bucket i := by
    have h := (Finset.mem_filter.mp (hS hi)).2
    omega
  have filterSubset (f : ι → V) (v : V) :
      (S.filter fun i => f i = v) ⊆ records.filter (fun i => j < bucket i ∧ f i = v) := by
    intro i hi
    obtain ⟨hSi, hEq⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hSr hSi, hstep i hSi, hEq⟩
  obtain ⟨J, hJ, hpacked, hsize, hdisjoint⟩ := exists_disjoint_anchor_pairs S pred anchor Δ
    (fun i hi => hneq i (hSr hi) (hstep i hi))
    (fun v => (Finset.card_le_card (filterSubset pred v)).trans (hpred v))
    (fun v => (Finset.card_le_card (filterSubset anchor v)).trans (hanchor v))
  have hJr : J ⊆ records := hJ.trans hSr
  have htests : J.card ≤ maxTests :=
    (Finset.card_le_card hJ).trans (hcard ▸ hquota)
  have hopen := blocked_bucket_card_bound J (occupiedAt records assigned bucket j)
    (fun i => commonList A {pred i, anchor i}) (fun i => eligible i j)
    (fun i hi => hsub i (hJr hi) (hstep i (hJ hi)))
    (fun i hi => hblocked i (hJr hi) (hstep i (hJ hi)))
    (fun i hi => hdeg i (hJr hi) (hstep i (hJ hi)))
    (fun i hi => hupper i (hJr hi) (hstep i (hJ hi))) (hlower J hJr htests hsize hdisjoint)
  have hpack : (nextCap + 1 : ℝ) ≤ (4 * Δ : ℝ) * (J.card : ℝ) := by
    rw [hcard] at hpacked
    exact_mod_cast hpacked
  have hfactor : (0 : ℝ) ≤ 4 * Δ := by positivity
  have hscaled :
      (prevCap : ℝ) * (4 * Δ) < ((occupiedAt records assigned bucket j).card : ℝ) * (4 * Δ) := calc
    _ < (nextCap + 1 : ℝ) * (degree - (hi - lo)) := hscale
    _ ≤ ((4 * Δ : ℝ) * J.card) * (degree - (hi - lo)) :=
      mul_le_mul_of_nonneg_right hpack hgain
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hopen hfactor
      nlinarith only [h]
  exact_mod_cast (lt_of_mul_lt_mul_right hscaled hfactor)

/-- Controlling the first bucket and propagating any overflow backwards
bounds every bucket. A zero terminal capacity then yields another free choice. -/
theorem exists_available_from_occupancy {ι V : Type*} [DecidableEq V]
    (records : Finset ι) (assigned : ι ↪ V) (bucket : ι → ℕ)
    (last : ℕ) (cap : ℕ → ℕ) (nextList : Finset V)
    (hfirst : (occupiedAt records assigned bucket 0).card ≤ cap 0)
    (hpropagate : ∀ j < last, cap (j + 1) < (occupiedAt records assigned bucket (j + 1)).card →
      cap j < (occupiedAt records assigned bucket j).card)
    (hempty : cap last = 0) (hnonempty : nextList.Nonempty) :
    (∀ j ≤ last, (occupiedAt records assigned bucket j).card ≤ cap j) ∧
      ∃ v ∈ nextList, v ∉ occupiedAt records assigned bucket last := by
  have hbound (j : ℕ) (hj : j ≤ last) : (occupiedAt records assigned bucket j).card ≤ cap j := by
    induction j with
    | zero => exact hfirst
    | succ j ih =>
        exact le_of_not_gt fun h => (Nat.not_lt_of_ge (ih (by omega)))
          (hpropagate j (by omega) h)
  obtain ⟨v, hv⟩ := hnonempty
  have hlast := hbound last le_rfl
  rw [hempty, Nat.le_zero, Finset.card_eq_zero] at hlast
  exact ⟨hbound, v, hv, by simp [hlast]⟩

/-- The next step can use the least bucket with an available candidate.
Consistency with the vertex partition makes that candidate globally unused. -/
theorem choose_first_free_bucket {ι V : Type*} [DecidableEq V]
    (records : Finset ι) (assigned : ι ↪ V) (bucket : ι → ℕ)
    (part : V → ℕ) (candidate : ℕ → Finset V) (last : ℕ)
    (hassigned : ∀ i ∈ records, part (assigned i) = bucket i)
    (hcandidate : ∀ j v, v ∈ candidate j → part v = j)
    (hfree : ∃ v ∈ candidate last, v ∉ occupiedAt records assigned bucket last) :
    ∃ j ≤ last, ∃ v ∈ candidate j, v ∉ records.map assigned ∧
      ∀ k < j, candidate k ⊆ occupiedAt records assigned bucket k := by
  let free (j : ℕ) := ∃ v ∈ candidate j, v ∉ occupiedAt records assigned bucket j
  have hex : ∃ j, free j := ⟨last, hfree⟩
  let j := Nat.find hex
  obtain ⟨v, hmem, hnew⟩ := Nat.find_spec hex
  refine ⟨j, Nat.find_min' hex hfree, v, hmem, ?_, ?_⟩
  · intro hin
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp hin
    have hpart : bucket i = j := by
      rw [← hassigned i hi, heq]
      exact hcandidate j v hmem
    exact hnew (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hpart⟩, heq⟩)
  · intro k hk w hw
    by_contra hn
    exact (Nat.find_min hex hk) ⟨w, hw, hn⟩

/-- If the occupancy estimates hold and the last bucket offers a candidate,
the first-free step preserves injectivity and certifies its earlier buckets
were blocked by vertices already assigned. -/
theorem first_free_step_of_occupancy {ι V : Type*} [DecidableEq V]
    (records : Finset ι) (assigned : ι ↪ V) (bucket : ι → ℕ)
    (part : V → ℕ) (candidate : ℕ → Finset V) (last : ℕ) (cap : ℕ → ℕ)
    (hassigned : ∀ i ∈ records, part (assigned i) = bucket i)
    (hcandidate : ∀ j v, v ∈ candidate j → part v = j)
    (hfirst : (occupiedAt records assigned bucket 0).card ≤ cap 0)
    (hpropagate : ∀ j < last, cap (j + 1) < (occupiedAt records assigned bucket (j + 1)).card →
      cap j < (occupiedAt records assigned bucket j).card)
    (hempty : cap last = 0) (hnonempty : (candidate last).Nonempty) :
    ∃ j ≤ last, ∃ v ∈ candidate j, v ∉ records.map assigned ∧
      ∀ k < j, candidate k ⊆ occupiedAt records assigned bucket k :=
  choose_first_free_bucket records assigned bucket part candidate last hassigned hcandidate
    (exists_available_from_occupancy records assigned bucket last cap (candidate last)
      hfirst hpropagate hempty hnonempty).2

/-- A first-free step with the geometric capacities. The ambient assumptions
are exactly a singleton upper bound and an expansion bound for small
families of disjoint two-vertex constraints. -/
theorem first_free_step_of_common_neighbor_bounds {ι V : Type*}
    [DecidableEq ι] [DecidableEq V] [Fintype V]
    (A : SimpleGraph V) (records : Finset ι) (assigned : ι ↪ V)
    (bucket : ι → ℕ) (part : V → ℕ) (candidate : ℕ → Finset V)
    (eligible : ι → ℕ → Finset V) (pred anchor : ι → V) (Δ last : ℕ)
    (n p c C δ degree : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hsmall : C ≤ n * p ^ 2) (hbudget : 2 * c * C ≤ δ)
    (hgain : 0 < degree - ((1 + δ) * (n * p ^ 2) - (1 - δ) * (n * p ^ 2)))
    (hscale : (4 * Δ : ℝ) ≤
      (degree - ((1 + δ) * (n * p ^ 2) - (1 - δ) * (n * p ^ 2))) * (C / (n * p ^ 2)))
    (hassigned : ∀ i ∈ records, part (assigned i) = bucket i)
    (hcandidate : ∀ j v, v ∈ candidate j → part v = j)
    (hrecords : (records.card : ℝ) ≤ c * n)
    (hterminal : capacity c n (C / (n * p ^ 2)) last = 0)
    (havailable : (candidate last).Nonempty)
    (hneq : ∀ i ∈ records, 0 < bucket i → pred i ≠ anchor i)
    (hpred : ∀ v, (records.filter fun i => 0 < bucket i ∧ pred i = v).card ≤ Δ)
    (hanchor : ∀ v, (records.filter fun i => 0 < bucket i ∧ anchor i = v).card ≤ Δ)
    (hsub : ∀ i ∈ records, ∀ j < bucket i,
      eligible i j ⊆ commonList A {pred i, anchor i})
    (hblocked : ∀ i ∈ records, ∀ j < bucket i,
      eligible i j ⊆ occupiedAt records assigned bucket j)
    (hdeg : ∀ i ∈ records, ∀ j < bucket i, degree ≤ ((eligible i j).card : ℝ))
    (hupper : ∀ i ∈ records, 0 < bucket i →
      ((commonList A {pred i, anchor i}).card : ℝ) ≤ (1 + δ) * (n * p ^ 2))
    (hlower : ∀ J : Finset ι, J ⊆ records → J.card ≤ max 1 ⌊δ / p ^ 2⌋₊ →
      (∀ i ∈ J, ({pred i, anchor i} : Finset V).card = 2) →
      (∀ i ∈ J, ∀ k ∈ J, i ≠ k →
        Disjoint ({pred i, anchor i} : Finset V) {pred k, anchor k}) →
      (1 - δ) * (n * p ^ 2) * (J.card : ℝ) ≤
        ((J.biUnion (fun i => commonList A {pred i, anchor i})).card : ℝ)) :
    ∃ j ≤ last, ∃ v ∈ candidate j, v ∉ records.map assigned ∧
      ∀ k < j, candidate k ⊆ occupiedAt records assigned bucket k := by
  let cap := capacity c n (C / (n * p ^ 2))
  have hfirst : (occupiedAt records assigned bucket 0).card ≤ cap 0 := by
    rw [occupiedAt, Finset.card_map]
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    simpa only [cap, capacity, pow_zero, mul_one] using Nat.le_floor hrecords
  refine first_free_step_of_occupancy records assigned bucket part candidate last cap
    hassigned hcandidate hfirst ?_ hterminal havailable
  intro j _ hnext
  have hquota := capacity_test_quota j hc hn hC hp hsmall hbudget
  have hscaled := capacity_step j hc hn.le (show 0 ≤ C / (n * p ^ 2) from
    div_nonneg hC (by positivity)) hgain (show (0 : ℝ) ≤ 4 * Δ by positivity) hscale
  have hsubset (f : ι → V) (v : V) :
      (records.filter fun i => j < bucket i ∧ f i = v) ⊆
        records.filter (fun i => 0 < bucket i ∧ f i = v) := by
    intro i hi
    obtain ⟨hr, hge, heq⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hr, Nat.zero_lt_of_lt hge, heq⟩
  exact overflow_from_next_bucket A records assigned bucket eligible pred anchor Δ
    (max 1 ⌊δ / p ^ 2⌋₊) j (cap (j + 1)) (cap j) hgain.le hquota hscaled
    (fun i hi h => hneq i hi (Nat.zero_lt_of_lt h))
    (fun v => (Finset.card_le_card (hsubset pred v)).trans (hpred v))
    (fun v => (Finset.card_le_card (hsubset anchor v)).trans (hanchor v))
    (fun i hi h => hsub i hi j h) (fun i hi h => hblocked i hi j h)
    (fun i hi h => hdeg i hi j h) (fun i hi h => hupper i hi (Nat.zero_lt_of_lt h))
    hlower hnext

#print axioms blocked_bucket_card_bound
#print axioms overflow_from_next_bucket
#print axioms exists_available_from_occupancy
#print axioms first_free_step_of_occupancy
#print axioms first_free_step_of_common_neighbor_bounds

end Erdos559.CycleFirstFreeBuckets
