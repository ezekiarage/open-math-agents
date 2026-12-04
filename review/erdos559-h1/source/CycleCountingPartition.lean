import CycleShortCounting
import CycleCountingThinning
import Mathlib.Data.Fintype.BigOperators

/-! The finite union over ordered partitions of one fixed set of cycle vertices. -/

open MeasureTheory unitInterval
open scoped BigOperators Classical

namespace Erdos559.CycleCountingPartition

open CycleCountingThinning CycleCountingInduceLists CycleShortCounting CycleShortCountingScales

/-- An ordered partition into equal classes. -/
def OrderedPartition (V : Type*) (L m : ℕ) :=
  {U : Fin L → Finset V //
    (∀ i, (U i).card = m) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∀ x, ∃ i, x ∈ U i}

noncomputable instance {V : Type*} [Fintype V] {L m : ℕ} : Fintype (OrderedPartition V L m) :=
  by
    unfold OrderedPartition
    exact Fintype.ofFinite _

/-- Disjoint classes of the required size span when the ambient size is `L*m`. -/
theorem cover_of_card {V : Type*} [Fintype V] {L m : ℕ} (hV : Fintype.card V = L * m)
    (U : Fin L → Finset V) (hsize : ∀ i, (U i).card = m)
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j)) : ∀ x, ∃ i, x ∈ U i := by
  have hcard : ((Finset.univ : Finset (Fin L)).biUnion U).card = Fintype.card V := by
    rw [Finset.card_biUnion (fun _ _ _ _ h => hdisj h), hV]
    simp [hsize]
  have hfull := Finset.eq_univ_of_card _ hcard
  intro x
  have hx : x ∈ (Finset.univ : Finset (Fin L)).biUnion U := by rw [hfull]; exact Finset.mem_univ _
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i, hi⟩

/-- The class label of each vertex uniquely determines the ordered partition. -/
theorem card_orderedPartition_le (V : Type*) [Fintype V] (L m : ℕ) :
    Fintype.card (OrderedPartition V L m) ≤ L ^ Fintype.card V := by
  let label (U : OrderedPartition V L m) (x : V) : Fin L := (U.property.2.2 x).choose
  have hlabel (U : OrderedPartition V L m) (x : V) (i : Fin L) :
      label U x = i ↔ x ∈ U.val i := by
    have hmem : x ∈ U.val (label U x) := (U.property.2.2 x).choose_spec
    constructor
    · intro hi
      simpa only [hi] using hmem
    · intro hi
      by_contra hn
      exact Finset.disjoint_left.mp (U.property.2.1 hn) hmem hi
  have hinj : Function.Injective label := by
    intro U W heq
    apply Subtype.ext
    funext i
    ext x
    exact (hlabel U x i).symm.trans <| (congrFun heq x ▸ hlabel W x i)
  calc
    Fintype.card (OrderedPartition V L m) ≤ Fintype.card (V → Fin L) :=
      Fintype.card_le_of_injective label hinj
    _ = L ^ Fintype.card V := by simp

/-- A fixed-partition bound pays one factor `L` per vertex when combined
over all ordered partitions of the vertex set. -/
theorem measureReal_partition_union_le {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (μ : Measure Ω) [IsFiniteMeasure μ] {L m : ℕ} (bad : OrderedPartition V L m → Set Ω)
    {a : ℝ} (ha : 0 ≤ a) (hbad : ∀ U, μ.real (bad U) ≤ a) :
    μ.real (⋃ U, bad U) ≤ (L : ℝ) ^ Fintype.card V * a := by
  calc
    _ ≤ ∑ U, μ.real (bad U) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _U : OrderedPartition V L m, a := Finset.sum_le_sum fun U _ => hbad U
    _ = (Fintype.card (OrderedPartition V L m) : ℝ) * a := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_orderedPartition_le V L m) ha

/-- Half of the fixed-partition exponent pays for assigning one of `L` labels
to each of the `L*m` vertices. The other half survives the union. -/
theorem absorb_partition_count {L m : ℕ} (hL : 0 < L) {p b : ℝ}
    (hscale : 2 * (L : ℝ) * Real.log (L : ℝ) ≤ b * ((m : ℝ) * p)) :
    (L : ℝ) ^ (L * m) * Real.exp (-(b * (m : ℝ) ^ 2 * p)) ≤
      Real.exp (-(b / (2 * (L : ℝ) ^ 2) * ((L * m : ℕ) : ℝ) ^ 2 * p)) := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hm := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg m)
  rw [← Real.exp_log hL₀, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  simp only [Nat.cast_mul, Real.exp_log hL₀]
  rw [mul_pow]
  have heq : b / (2 * (L : ℝ) ^ 2) * ((L : ℝ) ^ 2 * (m : ℝ) ^ 2) * p =
      b * (m : ℝ) ^ 2 * p / 2 := by
    have hL₂ : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hL₀.ne'
    field_simp
  rw [heq]
  nlinarith only [hm]

/-- A threshold on the full vertex-set size enforces both the fixed-class
power cutoff and the exponential margin needed for the partition union. -/
theorem spanning_threshold_to_partition {L m : ℕ} (hL : 3 ≤ L) (hm : 0 < m) {p C b : ℝ}
    (hp : 0 ≤ p) (hb : 0 < b)
    (hpower : max ((L : ℝ) * C) ((L : ℝ) * (2 * L * Real.log (L : ℝ) / b)) ≤
      p * ((L * m : ℕ) : ℝ) ^ cycleExponent L) :
    C ≤ p * (m : ℝ) ^ cycleExponent L ∧
      2 * (L : ℝ) * Real.log (L : ℝ) ≤ b * ((m : ℝ) * p) := by
  have hL₃ : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have he : cycleExponent L ≤ 1 := by
    unfold cycleExponent
    apply (div_le_iff₀ (by linarith : 0 < (L : ℝ) - 1)).2
    linarith
  have hLpow : (L : ℝ) ^ cycleExponent L ≤ (L : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans_eq (Real.rpow_one _)
  have hLm : (1 : ℝ) ≤ ((L * m : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ L * m by exact Nat.mul_pos (by omega) hm)
  have hsize : (((L * m : ℕ) : ℝ) ^ cycleExponent L) ≤ ((L * m : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hLm he).trans_eq (Real.rpow_one _)
  constructor
  · have h := (le_max_left _ _).trans hpower
    push_cast at h
    rw [Real.mul_rpow hL₀.le (Nat.cast_nonneg m)] at h
    apply (mul_le_mul_iff_left₀ hL₀).1
    calc
      C * (L : ℝ) ≤ p * ((L : ℝ) ^ cycleExponent L * (m : ℝ) ^ cycleExponent L) := by
        simpa only [mul_comm C] using h
      _ ≤ p * ((L : ℝ) * (m : ℝ) ^ cycleExponent L) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLpow (by positivity)) hp
      _ = p * (m : ℝ) ^ cycleExponent L * (L : ℝ) := by ring
  · have h := (le_max_right _ _).trans (hpower.trans (mul_le_mul_of_nonneg_left hsize hp))
    push_cast at h
    have h' : 2 * (L : ℝ) * Real.log (L : ℝ) / b ≤ (m : ℝ) * p := by
      apply (mul_le_mul_iff_right₀ hL₀).1
      convert h using 1
      ring
    simpa only [mul_comm b] using (div_le_iff₀ hb).1 h'

/-- The prescribed-cycle conclusion for one partition with lower-regular pairs. -/
def FixedPartitionCycleCounting {V : Type*} {L m : ℕ} [NeZero L]
    (U : OrderedPartition V L m) (ε d : ℝ) (A : SimpleGraph V) : Prop :=
  ∀ G ≤ A, (∀ i, LowerRegular G ε d (U.val i) (U.val (i + 1))) →
    ∃ f : Fin L → V, (∀ i, f i ∈ U.val i) ∧ ∀ i, G.Adj (f i) (f (i + 1))

/-- The exponential cycle estimate on one prescribed balanced partition,
with the lower-regular pairs used in Conlon–Gowers–Samotij–Schacht, Theorem 2.1. -/
def FixedPartitionLowerRegularExponentialBound (L : ℕ) (d ε C b : ℝ) (m₀ : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (m : ℕ) [NeZero L] (p : I), m₀ ≤ m → 0 < m →
    C ≤ (p : ℝ) * (m : ℝ) ^ cycleExponent L → ∀ U : OrderedPartition V L m,
    (SimpleGraph.binomialRandom V p).real
      {A | ¬FixedPartitionCycleCounting U ε (d * (p : ℝ)) A} ≤
        Real.exp (-(b * (m : ℝ) ^ 2 * (p : ℝ)))

/-- Fixed-partition form of the remaining cycle counting input. -/
def FixedPartitionLowerRegularCountingInput : Prop :=
  ∀ (L : ℕ) (d : ℝ), 5 ≤ L → 0 < d → d ≤ 1 →
    ∃ ε C b : ℝ, ∃ m₀ : ℕ, 0 < ε ∧ 0 < C ∧ 0 < b ∧
      FixedPartitionLowerRegularExponentialBound L d ε C b m₀

/-- The fixed-partition lower-regular estimate yields the uniform spanning
estimate needed for the vertex-subset union. -/
theorem spanningExponentialBound_of_fixedPartition {L m₀ : ℕ} (hL : 3 ≤ L) {γ d ε C b : ℝ}
    (hd : d ≤ γ / 2) (hb : 0 < b) (fixed : FixedPartitionLowerRegularExponentialBound L d ε C b m₀) :
    SpanningExponentialBound L γ (min ε (γ / 2))
      (max ((L : ℝ) * C) ((L : ℝ) * (2 * L * Real.log (L : ℝ) / b)))
      (b / (2 * (L : ℝ) ^ 2)) (L * m₀) := by
  intro V _ m _ pε p hcard hsize hm _hε hε hpower
  have hL₀ : 0 < L := by omega
  have hm₀ : m₀ ≤ m := by
    rw [hcard] at hsize
    exact Nat.le_of_mul_le_mul_left hsize hL₀
  rw [hcard] at hpower ⊢
  obtain ⟨hcutoff, hmargin⟩ := spanning_threshold_to_partition hL hm p.property.1 hb hpower
  let μ := SimpleGraph.binomialRandom V p
  let bad (U : OrderedPartition V L m) : Set (SimpleGraph V) :=
    {A | ¬FixedPartitionCycleCounting U ε (d * (p : ℝ)) A}
  have hsub : {A | ¬SpanningCycleCounting L m (p : ℝ) pε γ A} ⊆ ⋃ U, bad U := by
    intro A hA
    by_contra hn
    apply hA
    intro G hGA U hU hdisj hreg
    let partition : OrderedPartition V L m := ⟨U, hU, hdisj, cover_of_card hcard U hU hdisj⟩
    have hgood : FixedPartitionCycleCounting partition ε (d * (p : ℝ)) A := by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨partition, h⟩)
    apply hgood G hGA
    intro i
    obtain ⟨hdensity, hsparse⟩ := hreg i
    exact lowerRegular_of_sparseRegular hsparse hdensity (hε.trans (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (by linarith [hd, hε.trans (min_le_right ε (γ / 2))]) p.property.1)
  calc
    _ ≤ μ.real (⋃ U, bad U) := measureReal_mono hsub
    _ ≤ (L : ℝ) ^ Fintype.card V * Real.exp (-(b * (m : ℝ) ^ 2 * (p : ℝ))) :=
      measureReal_partition_union_le μ bad (Real.exp_nonneg _) (fixed V m p hm₀ hm hcutoff)
    _ ≤ _ := by
      rw [hcard]
      exact absorb_partition_count hL₀ hmargin

/-- The fixed-partition lower-regular counting input suffices for the
previous uniform spanning counting input. -/
theorem fixedSpanningCountingInput_of_fixedPartition (fixed : FixedPartitionLowerRegularCountingInput) :
    FixedSpanningCountingInput := by
  intro L γ hL hγ
  let d := min 1 (γ / 2)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  obtain ⟨ε, C, b, m₀, hε, hC, hb, hfixed⟩ := fixed L d hL hd (min_le_left _ _)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨min ε (γ / 2), max ((L : ℝ) * C) ((L : ℝ) * (2 * L * Real.log (L : ℝ) / b)),
    b / (2 * (L : ℝ) ^ 2), L * m₀, lt_min hε (by positivity), ?_, by positivity, ?_⟩
  · exact (mul_pos hL₀ hC).trans_le (le_max_left _ _)
  · exact spanningExponentialBound_of_fixedPartition (by omega) (min_le_right 1 (γ / 2)) hb hfixed

/-- The exact nested H1 uses only the fixed-partition lower-regular estimate. -/
theorem nested_h1_of_fixed_partition (fixed : FixedPartitionLowerRegularCountingInput) :
    OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H1 :=
  CycleShortCounting.nested_h1_of_fixed_spanning (fixedSpanningCountingInput_of_fixedPartition fixed)

#print axioms card_orderedPartition_le
#print axioms cover_of_card
#print axioms measureReal_partition_union_le
#print axioms absorb_partition_count
#print axioms spanning_threshold_to_partition
#print axioms spanningExponentialBound_of_fixedPartition
#print axioms fixedSpanningCountingInput_of_fixedPartition
#print axioms nested_h1_of_fixed_partition

end Erdos559.CycleCountingPartition
