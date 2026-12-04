import Mathlib

/-!
Simultaneous degree cleaning for sparse regular reservoirs.
Based on Draganić–Petrova, arXiv:2207.05048v2, Lemma 3.8.
Finite fixed-point proof by Katsurado and edge-density specialization by kjeisy,
from their public Left to Solve notes dated 2026-11-30.
-/

namespace Ram559Cleaning

open Finset

theorem stable_family {α : Type*} [PartialOrder α] [Finite α]
    (large : α → Prop) (step : α → α) (hmono : Monotone step)
    (keep : ∀ a, large a → large (step a))
    (a₀ : α) (ha₀ : large a₀) (hstart : step a₀ ≤ a₀) :
    ∃ a, large a ∧ step a = a := by
  classical
  letI := Fintype.ofFinite α
  let candidates := Finset.univ.filter (fun a => large a ∧ step a ≤ a)
  have mem (a : α) : a ∈ candidates ↔ large a ∧ step a ≤ a := by simp [candidates]
  obtain ⟨a, ha⟩ := candidates.exists_minimal ⟨a₀, (mem a₀).2 ⟨ha₀, hstart⟩⟩
  obtain ⟨hlarge, hle⟩ := (mem a).1 ha.1
  have hnext := (mem (step a)).2 ⟨keep a hlarge, hmono hle⟩
  exact ⟨a, hlarge, le_antisymm hle (ha.2 hnext hle)⟩

open scoped Classical in
theorem few_bad {α : Type*} (X : Finset α) (degree : α → ℝ)
    (budget threshold mean : ℝ) (hb : 0 ≤ budget) (hm : threshold < mean)
    (lower : ∀ A ⊆ X, budget < (A.card : ℝ) → (A.card : ℝ) * mean ≤ ∑ x ∈ A, degree x) :
    (((X.filter fun x => degree x < threshold).card : ℕ) : ℝ) ≤ budget := by
  classical
  let A := X.filter (fun x => degree x < threshold)
  change (A.card : ℝ) ≤ budget
  by_contra! h
  have hlo := lower A (Finset.filter_subset _ _) h
  have hsum : (∑ x ∈ A, degree x) ≤ ∑ _x ∈ A, threshold :=
    Finset.sum_le_sum (fun _ hx => (Finset.mem_filter.mp hx).2.le)
  have hbudget : (∑ _x ∈ A, threshold) = (A.card : ℝ) * threshold := by simp [nsmul_eq_mul]
  have hlt := mul_lt_mul_of_pos_left hm (hb.trans_lt h)
  linarith

theorem clean_parts {ι α : Type*} [Fintype ι] [Fintype α]
    (V : ι → Finset α) (adj : ι → Finset ι) (bad : ι → ι → Finset α → Finset α)
    (loss : ι → ℝ) (err : ι → ι → ℝ)
    (nonneg : ∀ i, 0 ≤ loss i)
    (antitone_bad : ∀ i j, Antitone (bad i j))
    (budget : ∀ i, ∑ j ∈ adj i, err i j ≤ loss i)
    (bound : ∀ i j, j ∈ adj i → ∀ W : Finset α, W ⊆ V j →
      ((V j).card : ℝ) - loss j ≤ (W.card : ℝ) →
      ((bad i j W).card : ℝ) ≤ err i j) :
    ∃ W : ι → Finset α, (∀ i, W i ⊆ V i ∧ ((V i).card : ℝ) - loss i ≤ ((W i).card : ℝ)) ∧
      ∀ i j, j ∈ adj i → ∀ x ∈ W i, x ∉ bad i j (W j) := by
  classical
  let rejected (W : ι → Finset α) (i : ι) := (adj i).biUnion (fun j => bad i j (W j))
  let step (W : ι → Finset α) (i : ι) := V i \ rejected W i
  let large (W : ι → Finset α) := ∀ i, W i ⊆ V i ∧ ((V i).card : ℝ) - loss i ≤ ((W i).card : ℝ)
  have mono : Monotone step := by
    intro U W h i x hx
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hv, ?_⟩
    intro hr
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hr
    exact hn (Finset.mem_biUnion.mpr ⟨j,hj,antitone_bad i j (h j) hxj⟩)
  have keep (W : ι → Finset α) (hw : large W) : large (step W) := by
    intro i
    refine ⟨Finset.sdiff_subset, ?_⟩
    have hb : ((rejected W i).card : ℕ) ≤ ∑ j ∈ adj i, (bad i j (W j)).card :=
      Finset.card_biUnion_le
    have hb' : ((rejected W i).card : ℝ) ≤ ∑ j ∈ adj i, ((bad i j (W j)).card : ℝ) := by
      exact_mod_cast hb
    have hsum := Finset.sum_le_sum (s := adj i) (fun j hj => bound i j hj (W j) (hw j).1 (hw j).2)
    have hc : ((V i).card : ℝ) ≤ ((step W i).card : ℝ) + ((rejected W i).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := V i) (t := rejected W i))
    linarith [hb'.trans (hsum.trans (budget i))]
  have init : large V := fun i => ⟨le_rfl, by linarith [nonneg i]⟩
  obtain ⟨W,hw,heq⟩ := stable_family large step mono keep V init (fun _ => Finset.sdiff_subset)
  refine ⟨W,hw,?_⟩
  intro i j hj x hx hbad
  have hx' : x ∈ step W i := by rw [heq]; exact hx
  exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_biUnion.mpr ⟨j,hj,hbad⟩)

open scoped Classical in
theorem simultaneous_degrees {ι α : Type*} [Fintype ι] [Fintype α]
    (G : SimpleGraph α) (V : ι → Finset α) (adj : ι → Finset ι) (D : ℕ)
    (eps p : ℝ) (d : ι → ι → ℝ) (he : 0 < eps) (hp : 0 < p)
    (he' : eps ≤ 1/4) (hD : (D : ℝ)*eps ≤ 1/4)
    (hV : ∀ i, (V i).Nonempty) (hdeg : ∀ i, (adj i).card ≤ D)
    (hd : ∀ i j, j ∈ adj i → 4*eps*p ≤ d i j)
    (regular : ∀ i j, j ∈ adj i → ∀ A ⊆ V i, ∀ B ⊆ V j,
      eps*(V i).card ≤ (A.card : ℝ) → eps*(V j).card ≤ (B.card : ℝ) →
      (A.card : ℝ)*((d i j - eps*p)*B.card) ≤
        ∑ x ∈ A, (((B.filter (G.Adj x)).card : ℕ) : ℝ)) :
    ∃ W : ι → Finset α, (∀ i, W i ⊆ V i ∧
      (1-(D:ℝ)*eps)*(V i).card ≤ ((W i).card : ℝ)) ∧
      ∀ i j, j ∈ adj i → ∀ x ∈ W i,
        d i j*(V j).card/2 ≤ (((W j).filter (G.Adj x)).card : ℝ) := by
  classical
  let loss (i : ι) := (D:ℝ)*eps*(V i).card
  let err (i _j : ι) := eps*(V i).card
  let bad (i j : ι) (B : Finset α) := (V i).filter
    (fun x => (((B.filter (G.Adj x)).card : ℝ) < d i j*(V j).card/2))
  have anti (i j : ι) : Antitone (bad i j) := by
    intro A B h x hx
    obtain ⟨hv, hlow⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hv, lt_of_le_of_lt ?_ hlow⟩
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter (G.Adj x) h))
  have budget (i : ι) : ∑ j ∈ adj i, err i j ≤ loss i := by
    have hcast : ((adj i).card : ℝ) ≤ D := by exact_mod_cast hdeg i
    have h := mul_le_mul_of_nonneg_right hcast (show 0 ≤ eps*(V i).card by positivity)
    simpa [err, loss, nsmul_eq_mul, mul_assoc] using h
  have bound (i j : ι) (hj : j ∈ adj i) (B : Finset α) (hB : B ⊆ V j)
      (hsize : ((V j).card : ℝ) - loss j ≤ B.card) :
      ((bad i j B).card : ℝ) ≤ err i j := by
    have vl : (0 : ℝ) < (V j).card := by exact_mod_cast Finset.card_pos.mpr (hV j)
    have dp : 0 < d i j := lt_of_lt_of_le (by positivity) (hd i j hj)
    have cut : (3/4:ℝ)*(V j).card ≤ B.card := by
      have h := mul_le_mul_of_nonneg_right hD vl.le
      dsimp [loss] at hsize
      linarith
    have tested : eps*(V j).card ≤ B.card :=
      (mul_le_mul_of_nonneg_right (le_trans he' (by norm_num : (1/4:ℝ)≤3/4)) vl.le).trans cut
    have hlo : (3/4:ℝ)*d i j ≤ d i j-eps*p := by linarith [hd i j hj]
    have gap : d i j*(V j).card/2 < (d i j-eps*p)*B.card := calc
      _ < ((3/4:ℝ)*d i j)*((3/4:ℝ)*(V j).card) := by nlinarith [mul_pos dp vl]
      _ ≤ _ := mul_le_mul hlo cut (by positivity) (by linarith [hlo])
    apply few_bad (V i) (fun x => (((B.filter (G.Adj x)).card : ℕ) : ℝ))
      (eps*(V i).card) (d i j*(V j).card/2) ((d i j-eps*p)*B.card) (by positivity) gap
    intro A hA hlarge
    exact regular i j hj A hA B hB hlarge.le tested
  obtain ⟨W,hW,hkeep⟩ := clean_parts V adj bad loss err
    (fun i => by dsimp [loss]; positivity) anti budget bound
  refine ⟨W,fun i => ⟨(hW i).1,?_⟩,?_⟩
  · have h := (hW i).2
    dsimp [loss] at h
    linarith
  · intro i j hj x hx
    by_contra! hbad
    exact hkeep i j hj x hx (Finset.mem_filter.mpr ⟨(hW i).1 hx,hbad⟩)

end Ram559Cleaning

#print axioms Ram559Cleaning.simultaneous_degrees

namespace Ram559Cleaning
open Finset
open scoped Classical

theorem density_mass {α : Type*} (G : SimpleGraph α) (A B : Finset α) :
    (G.edgeDensity A B : ℝ) * (A.card * B.card : ℝ) =
    ∑ x ∈ A, ((B.filter (G.Adj x)).card : ℝ) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hb
  · simp
  have hcard : (G.interedges A B).card = ∑ x ∈ A, (B.filter (G.Adj x)).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun e _ ↦ ⟨e.1,e.2⟩)
    · intro e he
      simpa [SimpleGraph.mem_interedges_iff, and_assoc] using he
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ heq
      cases heq
      rfl
    · rintro ⟨a,b⟩ h
      exact ⟨(a,b), by simpa [SimpleGraph.mem_interedges_iff, and_assoc] using h, rfl⟩
  rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity [ha.card_pos, hb.card_pos]), hcard, Nat.cast_sum]

theorem regular_lower {α : Type*} (G : SimpleGraph α) (A B : Finset α)
    {d eps p : ℝ} (h : |(G.edgeDensity A B : ℝ) - d| ≤ eps*p) :
    (A.card : ℝ) * ((d-eps*p)*B.card) ≤ ∑ x ∈ A, ((B.filter (G.Adj x)).card : ℝ) := by
  rw [← density_mass]
  have hlo := (abs_le.mp h).1
  calc
    _ = (d-eps*p) * (A.card * B.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem lemma38 {ι α : Type*} [Fintype ι] [Fintype α]
    (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ eps₀ > (0 : ℝ), ∀ eps p : ℝ, 0 < eps → eps ≤ eps₀ → 0 < p →
    ∀ (H : SimpleGraph ι) (G : SimpleGraph α) (V : ι → Finset α),
    (∀ i, (V i).Nonempty) → (∀ i, H.degree i ≤ D) →
    (∀ i j, H.Adj i j → γ*p ≤ (G.edgeDensity (V i) (V j) : ℝ)) →
    (∀ i j, H.Adj i j → ∀ A ⊆ V i, ∀ B ⊆ V j,
      eps*(V i).card ≤ (A.card : ℝ) → eps*(V j).card ≤ (B.card : ℝ) →
      |(G.edgeDensity A B : ℝ) - G.edgeDensity (V i) (V j)| ≤ eps*p) →
    ∃ W : ι → Finset α, (∀ i, W i ⊆ V i ∧
      (1-(D:ℝ)*eps)*(V i).card ≤ ((W i).card : ℝ)) ∧
      ∀ i j, H.Adj i j → ∀ v ∈ W i,
      (G.edgeDensity (V i) (V j) : ℝ)*(V j).card/2 ≤ (((W j).filter (G.Adj v)).card : ℝ) := by
  classical
  refine ⟨min (γ/4) (1/(4*((D:ℝ)+1))), lt_min (by positivity) (by positivity), ?_⟩
  intro eps p he he₀ hp H G V hV hdeg hd hreg
  obtain ⟨hγ',hD'⟩ := le_min_iff.mp he₀
  rw [le_div_iff₀ (by positivity)] at hD'
  have hDe : 0 ≤ (D:ℝ)*eps := by positivity
  have main := simultaneous_degrees G V (fun i => H.neighborFinset i) D eps p
    (fun i j => (G.edgeDensity (V i) (V j) : ℝ)) he hp (by nlinarith) (by nlinarith) hV
  simp only [SimpleGraph.mem_neighborFinset] at main
  apply main
  · exact hdeg
  · intro i j hj
    exact (mul_le_mul_of_nonneg_right (by linarith : 4*eps ≤ γ) hp.le).trans
      (hd i j hj)
  · intro i j hj A hA B hB ha hb
    exact regular_lower G A B (hreg i j hj A hA B hB ha hb)

end Ram559Cleaning
#print axioms Ram559Cleaning.lemma38
