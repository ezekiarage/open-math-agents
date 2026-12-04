import CycleFirstFreeBuckets
import Mathlib.Data.Fin.Tuple.Embedding

/-!
Repeat the first-free bucket extension of Conlon–Nenadov–Trujić,
*The size-Ramsey number of cubic graphs*, Lemma 4.1, along a layered path.
The one-step availability estimate is an input.
-/

namespace Erdos559.CycleGreedyPath

open Erdos559.CycleFirstFreeBuckets
open scoped Classical

variable {V : Type*}

/-- The next list, restricted to neighbors of the chosen predecessor and
to vertices in the specified bucket. -/
noncomputable def candidates (G : SimpleGraph V) (T : ℕ → Finset V)
    (part : V → ℕ) (layer : ℕ) (predecessor : V) (bucket : ℕ) : Finset V :=
  (T layer).filter fun w => G.Adj predecessor w ∧ part w = bucket

theorem mem_candidates (G : SimpleGraph V) (T : ℕ → Finset V) (part : V → ℕ)
    (layer : ℕ) (predecessor : V) (bucket : ℕ) (w : V) :
    w ∈ candidates G T part layer predecessor bucket ↔
      w ∈ T layer ∧ G.Adj predecessor w ∧ part w = bucket :=
  Finset.mem_filter

/-- Only indices strictly earlier than the indicated position are counted. -/
def occupiedBefore {n : ℕ} (f : Fin n ↪ V) (part : V → ℕ) (position bucket : ℕ) : Finset V :=
  occupiedAt (Finset.univ.filter fun i : Fin n => i.val < position) f (part ∘ f) bucket

theorem mem_occupiedBefore {n : ℕ} (f : Fin n ↪ V) (part : V → ℕ) (position bucket : ℕ)
    (w : V) :
    w ∈ occupiedBefore f part position bucket ↔
      ∃ i : Fin n, i.val < position ∧ part (f i) = bucket ∧ f i = w := by
  simp only [occupiedBefore, occupiedAt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc, Function.comp_apply]

/-- Every vertex occupied at a previous step remains occupied in the
current prefix. -/
theorem occupiedBefore_subset_occupiedAt {n : ℕ} (f : Fin n ↪ V) (part : V → ℕ)
    (position bucket : ℕ) :
    occupiedBefore f part position bucket ⊆ occupiedAt Finset.univ f (part ∘ f) bucket := by
  intro w hw
  obtain ⟨i, _, hi, hwi⟩ := (mem_occupiedBefore f part position bucket w).mp hw
  exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hwi⟩

/-- A prefix on positions `0,…,n`, including the first-free history for
every position that has a predecessor. -/
structure Prefix (G : SimpleGraph V) (T : ℕ → Finset V) (part : V → ℕ)
    (last n : ℕ) where
  assigned : Fin (n + 1) ↪ V
  atLayer : ∀ i, assigned i ∈ T i.val
  adjacent : ∀ i : Fin n, G.Adj (assigned i.castSucc) (assigned i.succ)
  bucket_le : ∀ i, part (assigned i) ≤ last
  skipped : ∀ (i : Fin n) (k : ℕ), k < part (assigned i.succ) →
    candidates G T part i.succ.val (assigned i.castSucc) k ⊆
      occupiedBefore assigned part i.succ.val k

/-- The stored first-free certificates apply against the occupancy of any
current prefix containing those earlier steps. -/
theorem Prefix.skipped_in_current {G : SimpleGraph V} {T : ℕ → Finset V}
    {part : V → ℕ} {last n : ℕ} (P : Prefix G T part last n)
    (i : Fin n) {k : ℕ} (hk : k < part (P.assigned i.succ)) :
    candidates G T part i.succ.val (P.assigned i.castSucc) k ⊆
      occupiedAt Finset.univ P.assigned (part ∘ P.assigned) k :=
  (P.skipped i k hk).trans (occupiedBefore_subset_occupiedAt _ _ _ _)

/-- Append one globally unused candidate found by the first-free rule,
retaining every earlier choice and its skipped-bucket record. -/
theorem Prefix.exists_extension {G : SimpleGraph V} {T : ℕ → Finset V}
    {part : V → ℕ} {last n : ℕ} (P : Prefix G T part last n) {j : ℕ} (hj : j ≤ last)
    {w : V} (hw : w ∈ candidates G T part (n + 1) (P.assigned (Fin.last n)) j)
    (hnew : w ∉ (Finset.univ : Finset (Fin (n + 1))).map P.assigned)
    (hskip : ∀ k < j, candidates G T part (n + 1) (P.assigned (Fin.last n)) k ⊆
      occupiedAt Finset.univ P.assigned (part ∘ P.assigned) k) :
    ∃ Q : Prefix G T part last (n + 1),
      (∀ i, Q.assigned i.castSucc = P.assigned i) ∧ Q.assigned (Fin.last (n + 1)) = w := by
  have hfree : w ∉ Set.range P.assigned := by
    rintro ⟨i, hi⟩
    exact hnew (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
  let f := Fin.Embedding.snoc P.assigned hfree
  have hold (i : Fin (n + 1)) : f i.castSucc = P.assigned i := Fin.Embedding.snoc_castSucc
  have hlast : f (Fin.last (n + 1)) = w := Fin.Embedding.snoc_last
  have hw' := (mem_candidates G T part (n + 1) (P.assigned (Fin.last n)) j w).mp hw
  have hOldOccupied (position bucket : ℕ) :
      occupiedBefore P.assigned part position bucket ⊆ occupiedBefore f part position bucket := by
    intro v hv
    obtain ⟨i, hi, hpart, hval⟩ := (mem_occupiedBefore _ _ _ _ _).mp hv
    exact (mem_occupiedBefore _ _ _ _ _).mpr ⟨i.castSucc, hi, by rw [hold, hpart], by rw [hold, hval]⟩
  have hFullOccupied (bucket : ℕ) :
      occupiedAt Finset.univ P.assigned (part ∘ P.assigned) bucket ⊆
        occupiedBefore f part (n + 1) bucket := by
    intro v hv
    obtain ⟨i, hi, hval⟩ := Finset.mem_map.mp hv
    have hpart : part (P.assigned i) = bucket := (Finset.mem_filter.mp hi).2
    exact (mem_occupiedBefore _ _ _ _ _).mpr ⟨i.castSucc, i.isLt, by rw [hold, hpart],
      by rw [hold, hval]⟩
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩, hold, hlast⟩
  · intro i
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simpa only [hlast, Fin.val_last] using hw'.1
    · simpa only [hold, Fin.val_castSucc] using P.atLayer u
  · intro i
    refine Fin.lastCases ?_ (fun u => ?_) i
    · change G.Adj (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))
      simpa only [hold, hlast] using hw'.2.1
    · simpa only [Fin.succ_castSucc, hold] using P.adjacent u
  · intro i
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simpa only [hlast, hw'.2.2] using hj
    · simpa only [hold] using P.bucket_le u
  · intro i
    refine Fin.lastCases ?_ (fun u => ?_) i
    · intro k hk
      change candidates G T part (n + 1) (f (Fin.last n).castSucc) k ⊆
        occupiedBefore f part (n + 1) k
      have hkj : k < j := by simpa only [Fin.succ_last, hlast, hw'.2.2] using hk
      simpa only [hold] using (hskip k hkj).trans (hFullOccupied k)
    · intro k hk
      have hk' : k < part (P.assigned u.succ) := by
        simpa only [Fin.succ_castSucc, hold] using hk
      simpa only [Fin.succ_castSucc, Fin.val_castSucc, hold] using
        (P.skipped u k hk').trans (hOldOccupied u.succ.val k)

/-- Iterate a first-free callback on all nonterminal prefixes. The final
embedding starts at the given root, visits the prescribed lists in order
and has a first-free history at every nonroot vertex. -/
theorem exists_path_of_first_free_steps (G : SimpleGraph V) (T : ℕ → Finset V)
    (part : V → ℕ) (last m : ℕ) (root : V) (hroot : root ∈ T 0)
    (hrootBucket : part root ≤ last)
    (next : ∀ n < m, ∀ P : Prefix G T part last n, P.assigned 0 = root →
      ∃ j ≤ last, ∃ w ∈ candidates G T part (n + 1) (P.assigned (Fin.last n)) j,
        w ∉ (Finset.univ : Finset (Fin (n + 1))).map P.assigned ∧
        ∀ k < j, candidates G T part (n + 1) (P.assigned (Fin.last n)) k ⊆
          occupiedAt Finset.univ P.assigned (part ∘ P.assigned) k) :
    ∃ P : Prefix G T part last m, P.assigned 0 = root := by
  have build (n : ℕ) (hn : n ≤ m) : ∃ P : Prefix G T part last n, P.assigned 0 = root := by
    induction n with
    | zero =>
      let f : Fin 1 ↪ V := ⟨fun _ => root, fun i j _ => Subsingleton.elim i j⟩
      refine ⟨⟨f, ?_, fun i => i.elim0, fun _ => hrootBucket, fun i => i.elim0⟩, rfl⟩
      intro i
      have hi : i.val = 0 := congrArg Fin.val (Fin.eq_zero i)
      change root ∈ T i.val
      simpa only [hi] using hroot
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih (by omega)
      obtain ⟨j, hj, w, hw, hnew, hskip⟩ := next n (by omega) P hP
      obtain ⟨Q, hQ, _⟩ := P.exists_extension hj hw hnew hskip
      refine ⟨Q, ?_⟩
      simpa only [Fin.castSucc_zero] using (hQ 0).trans hP
  exact build m le_rfl

#print axioms Prefix.skipped_in_current
#print axioms Prefix.exists_extension
#print axioms exists_path_of_first_free_steps

end Erdos559.CycleGreedyPath
