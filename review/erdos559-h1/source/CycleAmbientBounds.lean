import CycleCommonNeighborFullUniform
import CycleSharedAnchorUniform
import CycleFirstFreeBuckets

/-!
Translate the two ambient graph estimates to the finite common-neighbor
lists used by the deterministic embedding arguments.
-/

open unitInterval
open scoped Classical

namespace Erdos559.CycleAmbientBounds

open CycleCommonNeighbors CycleFirstFreeBuckets
open CycleCommonNeighborFullUniform CycleSharedAnchor CycleSharedAnchorUniform

private theorem mem_commonList_iff {V : Type*} [Fintype V] (A : SimpleGraph V)
    (P : Finset V) (w : V) : w ∈ commonList A P ↔ ∀ u ∈ P, A.Adj u w := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private theorem commonUnionCount_eq {V : Type*} [Fintype V] (A : SimpleGraph V)
    (F : Finset (Finset V)) :
    commonUnionCount (fun P : F => P.val) A = (F.biUnion (commonList A)).card := by
  unfold commonUnionCount
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_commonList_iff]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.val, P.property, hP⟩
  · rintro ⟨P, hin, hP⟩
    exact ⟨⟨P, hin⟩, hP⟩

/-- The good ambient graph supplies the actual indexed finite lists required
by the first-free argument, regardless of how its constraints are indexed. -/
theorem disjoint_family_window {N : ℕ} {ι : Type*} (p : I) (δ : ℝ)
    (hp : 0 < (p : ℝ)) (hδ : 0 ≤ δ) {A : SimpleGraph (Fin N)} (hA : A ∈ goodGraphs p δ)
    (J : Finset ι) (P : ι → Finset (Fin N))
    (hquota : J.card ≤ max 1 ⌊δ / (p : ℝ)^2⌋₊)
    (hsize : ∀ i ∈ J, (P i).card = 2)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) :
    let M := (J.card : ℝ) * N * (p : ℝ)^2
    let C := ((J.biUnion fun i => commonList A (P i)).card : ℝ)
    (1 - δ) * M ≤ C ∧ C ≤ (1 + δ) * M := by
  by_cases hn : J.Nonempty
  · let F := J.image P
    have hFsize (U : Finset (Fin N)) (hU : U ∈ F) : U.card = 2 := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
      exact hsize i hi
    have hInjective : (↑J : Set ι).InjOn P := by
      intro i hi j hj he
      by_contra hij
      have hd := hdisj i hi j hj hij
      have hne : (P i).Nonempty := Finset.card_pos.mp (by rw [hsize i hi]; decide)
      obtain ⟨w, hw⟩ := hne
      exact Finset.disjoint_left.mp hd hw (he ▸ hw)
    have hCard : F.card = J.card := Finset.card_image_of_injOn hInjective
    have hFne : F.Nonempty := hn.image _
    have hwindow : Eligible p δ F := by
      constructor
      · intro U hU V hV hUV
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hV
        exact hdisj i hi j hj fun e => hUV (congrArg P e)
      · by_cases hOne : F.card = 1
        · exact Or.inl hOne
        · right
          have hLt : 1 < F.card := by have := Finset.card_pos.mpr hFne; omega
          have hFloor : F.card ≤ ⌊δ / (p : ℝ)^2⌋₊ := by rw [← hCard] at hquota; omega
          exact (le_div_iff₀ (sq_pos_of_pos hp)).1
            ((Nat.le_floor_iff (div_nonneg hδ (sq_nonneg (p : ℝ)))).1 hFloor)
    have hcount : commonUnionCount (fun U : F => U.val) A =
        (J.biUnion fun i => commonList A (P i)).card := by
      rw [commonUnionCount_eq]
      dsimp only [F]
      apply congrArg Finset.card
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨U, ⟨i, hi, rfl⟩, hw⟩
        exact ⟨i, hi, hw⟩
      · rintro ⟨i, hi, hw⟩
        exact ⟨P i, ⟨i, hi, rfl⟩, hw⟩
    have hGood := hA F hwindow hFne hFsize
    change ¬ ((commonUnionCount (fun U : F => U.val) A : ℝ) <
        (1 - δ) * ((F.card : ℝ) * N * (p : ℝ)^2) ∨
        (1 + δ) * ((F.card : ℝ) * N * (p : ℝ)^2) <
          (commonUnionCount (fun U : F => U.val) A : ℝ)) at hGood
    rw [hCard, hcount] at hGood
    push Not at hGood
    exact hGood
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The shared-anchor estimate counts outside vertices. Including all
vertices in the union only increases that lower bound. -/
theorem outside_star_le_common_union {N : ℕ} (A : SimpleGraph (Fin N))
    (a : Fin N) (S : Finset (Fin N)) :
    outsideCount a S A ≤ (S.biUnion fun u => commonList A {u, a}).card := by
  refine (outsideCount_le_total a S A).trans (Finset.card_le_card ?_)
  intro w hw
  obtain ⟨_, hwstar⟩ := Finset.mem_filter.mp hw
  obtain ⟨ha, u, hu, hw⟩ := hwstar
  apply Finset.mem_biUnion.mpr
  refine ⟨u, hu, (mem_commonList_iff A _ _).mpr ?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with h | h
  · exact h.symm ▸ hw
  · exact (Finset.mem_singleton.mp h).symm ▸ ha

/-- The good disjoint-pair event provides both bounds for one pair at
every allowed density, including when a larger test would exceed the window. -/
theorem one_pair_window {N : ℕ} (p : I) (δ : ℝ)
    (hp : 0 < (p : ℝ)) (hδ : 0 ≤ δ) {A : SimpleGraph (Fin N)} (hA : A ∈ goodGraphs p δ)
    {u a : Fin N} (hua : u ≠ a) :
    (1 - δ) * ((N : ℝ) * (p : ℝ)^2) ≤ ((commonList A {u, a}).card : ℝ) ∧
      ((commonList A {u, a}).card : ℝ) ≤ (1 + δ) * ((N : ℝ) * (p : ℝ)^2) := by
  have h := disjoint_family_window p δ hp hδ hA ({()} : Finset Unit) (fun _ => {u, a})
    (by simp)
    (fun _ _ => Finset.card_pair_eq_two_iff.mpr hua)
    (fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim)
  simpa using h

/-- At the rounded arm cutoff, use the shared-anchor event for small source
sets and the singleton estimate if the cutoff rounds up to one. -/
theorem shared_anchor_window {N : ℕ} (p : I) (δ : ℝ)
    (hp : 0 < (p : ℝ)) (hδ : 0 ≤ δ) {A : SimpleGraph (Fin N)} (hA : A ∈ goodGraphs p δ)
    (hStar : ∀ (a : Fin N) (S : Finset (Fin N)), a ∉ S → S.Nonempty →
      (S.card : ℝ) * (p : ℝ) ≤ δ →
      (1 - δ) * ((S.card : ℝ) * N * (p : ℝ)^2) ≤ (outsideCount a S A : ℝ))
    (a : Fin N) (S : Finset (Fin N)) (ha : a ∉ S) (hquota : S.card ≤ max 1 ⌊δ / (p : ℝ)⌋₊) :
    (1 - δ) * ((N : ℝ) * (p : ℝ)^2) * (S.card : ℝ) ≤
      ((S.biUnion fun u => commonList A {u, a}).card : ℝ) := by
  by_cases hn : S.Nonempty
  · by_cases hsmall : (S.card : ℝ) * (p : ℝ) ≤ δ
    · have h := hStar a S ha hn hsmall
      have hcount : (outsideCount a S A : ℝ) ≤
          ((S.biUnion fun u => commonList A {u, a}).card : ℝ) := by
        exact_mod_cast outside_star_le_common_union A a S
      calc
        _ = (1 - δ) * ((S.card : ℝ) * N * (p : ℝ)^2) := by ring
        _ ≤ _ := h.trans hcount
    · have hone : S.card = 1 := by
        by_contra hne
        have hcard := Finset.card_pos.mpr hn
        have hfloor : S.card ≤ ⌊δ / (p : ℝ)⌋₊ := by omega
        exact hsmall ((le_div_iff₀ hp).1
          ((Nat.le_floor_iff (div_nonneg hδ hp.le)).1 hfloor))
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hone
      have hu : u ≠ a := by
        intro he
        exact ha (Finset.mem_singleton.mpr he.symm)
      simpa using (one_pair_window p δ hp hδ hA hu).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

#print axioms disjoint_family_window
#print axioms outside_star_le_common_union
#print axioms shared_anchor_window

end Erdos559.CycleAmbientBounds
