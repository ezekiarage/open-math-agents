import CycleBucketPartition
import CycleMiddlePath

/-!
Choose all buckets for the middle path at once, including a nonempty
bucket-zero part of the initial list. The resulting per-row bounds allow
the first-free argument to run at every prefix.
-/

open scoped Classical

namespace Erdos559.CycleMiddlePartition

open CycleBucketPartition CycleGreedyPath CycleMiddlePath CycleBucketCapacities

/-- A single partition works simultaneously for the initial list and all
ordered predecessor rows tested by the greedy path. -/
theorem partition_middle_lists {N m last : ℕ} (G : SimpleGraph (Fin N))
    (T : ℕ → Finset (Fin N)) (D : ℝ) (hD : 0 < D) (hstart : D ≤ ((T 0).card : ℝ))
    (hdeg : ∀ i < m, ∀ v ∈ T i, D ≤ (((T (i+1)).filter (G.Adj v)).card : ℝ))
    (hprob : ((m * N + 1 : ℕ) : ℝ) * ((last + 1 : ℕ) : ℝ) *
      Real.exp (-(D / (16 * ((last + 1 : ℕ) : ℝ)))) < 1) :
    ∃ (part : Fin N → ℕ) (root : Fin N), root ∈ T 0 ∧ part root = 0 ∧
      ∀ i < m, ∀ v ∈ T i, ∀ j ≤ last,
        D / (2 * ((last + 1 : ℕ) : ℝ)) ≤ ((candidates G T part (i+1) v j).card : ℝ) := by
  let k := last + 1
  let Rows := {iv : Fin m × Fin N // iv.2 ∈ T iv.1.val}
  let rows : Option Rows → Finset (Fin N) := fun j =>
    j.elim (T 0) (fun i => (T (i.val.1.val + 1)).filter (G.Adj i.val.2))
  have hcnt : Fintype.card Rows ≤ m * N := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : Rows => i.val) Subtype.val_injective
  have hcnt' : Fintype.card (Option Rows) ≤ m * N + 1 := by
    simpa only [Fintype.card_option] using (Nat.add_le_add_right hcnt 1)
  have hcntR : (Fintype.card (Option Rows) : ℝ) ≤ ((m * N + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcnt'
  have hrows (i : Option Rows) : D ≤ ((rows i).card : ℝ) := by
    cases i with
    | none => exact hstart
    | some j => exact hdeg j.val.1.val j.val.1.isLt j.val.2 j.property
  have hprob' : (Fintype.card (Option Rows) : ℝ) * k *
      Real.exp (-(D / (16 * (k : ℝ)))) < 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcntR (Nat.cast_nonneg k)) (Real.exp_nonneg _)).trans_lt hprob
  obtain ⟨assign, hassign⟩ := exists_partition_with_large_slices k (by dsimp [k]; omega)
    rows D hrows hprob'
  let part (v : Fin N) : ℕ := (assign v).val
  have hzero := hassign none (0 : Fin k)
  have hpos : (0 : ℝ) < D / (2 * (k : ℝ)) := div_pos hD (by dsimp [k]; positivity)
  have hnonempty : ((T 0).filter fun w => assign w = (0 : Fin k)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hpos.trans hzero)
  obtain ⟨root, hr⟩ := hnonempty
  have hr' := Finset.mem_filter.mp hr
  refine ⟨part, root, hr'.1, congrArg Fin.val hr'.2, ?_⟩
  intro i hi v hv j hj
  let row : Rows := ⟨(⟨i, hi⟩, v), hv⟩
  let label : Fin k := ⟨j, by dsimp [k]; omega⟩
  have heq : (rows (some row)).filter (fun w => assign w = label) =
      candidates G T part (i + 1) v j := by
    ext w
    rw [mem_candidates]
    simp only [rows, Option.elim_some, row, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hw, ha, hl⟩
      exact ⟨hw, ha, congrArg Fin.val hl⟩
    · rintro ⟨hw, ha, hl⟩
      exact ⟨hw, ha, Fin.ext hl⟩
  rw [← heq]
  exact (hassign (some row) label).le

/-- Construct the entire middle path from the minimum degree, the ambient
common-neighbor window, and the geometric capacity estimates. -/
theorem exists_middle_path_of_min_degree {N m Δ last : ℕ} {A G : SimpleGraph (Fin N)}
    (hG : G ≤ A) (T : ℕ → Finset (Fin N)) (anchor : ℕ → Fin N)
    (hanchored : ∀ i ≤ m, ∀ v ∈ T i, G.Adj (anchor i) v)
    (hexclude : ∀ i < m, anchor (i + 1) ∉ T i)
    (hAnchorMultiplicity : ∀ v,
      ((Finset.univ : Finset (Fin (m + 1))).filter fun i => anchor i.val = v).card ≤ Δ)
    (hΔ : 1 ≤ Δ) {p c C δ D : ℝ}
    (hN : 0 < (N : ℝ)) (hp : 0 < p) (hc : 0 ≤ c) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsmall : C ≤ (N : ℝ) * p ^ 2) (hbudget : 2 * c * C ≤ δ)
    (hD : 0 < D) (hstart : D ≤ ((T 0).card : ℝ))
    (hdeg : ∀ i < m, ∀ v ∈ T i, D ≤ (((T (i+1)).filter (G.Adj v)).card : ℝ))
    (hprob : ((m * N + 1 : ℕ) : ℝ) * ((last + 1 : ℕ) : ℝ) *
      Real.exp (-(D / (16 * ((last + 1 : ℕ) : ℝ)))) < 1)
    (hgain : 0 < D / (2 * ((last + 1 : ℕ) : ℝ)) -
      ((1 + δ) * ((N : ℝ) * p ^ 2) - (1 - δ) * ((N : ℝ) * p ^ 2)))
    (hscale : (4 * Δ : ℝ) ≤
      (D / (2 * ((last + 1 : ℕ) : ℝ)) -
        ((1 + δ) * ((N : ℝ) * p ^ 2) - (1 - δ) * ((N : ℝ) * p ^ 2))) *
        (C / ((N : ℝ) * p ^ 2)))
    (hLength : ((m + 1 : ℕ) : ℝ) ≤ c * (N : ℝ))
    (hterminal : capacity c (N : ℝ) (C / ((N : ℝ) * p ^ 2)) last = 0)
    (hwindow : DisjointWindow A p δ) :
    ∃ f : Fin (m + 1) ↪ Fin N, (∀ i, f i ∈ T i.val) ∧
      ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ) := by
  obtain ⟨part, root, hr, hrootBucket, hdegree⟩ :=
    partition_middle_lists G T D hD hstart hdeg hprob
  obtain ⟨f, _, hf, hpath⟩ :=
    exists_rooted_middle_path hG T anchor part root hr hrootBucket hanchored hexclude
      hAnchorMultiplicity hΔ hN hp hc hC hδ hsmall hbudget hgain hscale hLength hterminal
      hdegree hwindow
  exact ⟨f, hf, hpath⟩

#print axioms partition_middle_lists
#print axioms exists_middle_path_of_min_degree

end Erdos559.CycleMiddlePartition
