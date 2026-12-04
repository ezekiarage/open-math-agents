import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
The deterministic closure step in the long-cycle case of Conlon–Nenadov–Trujić,
Lemma 4.2 (https://arxiv.org/html/2110.01897v2#S4).
The prefix contains the chosen root. The suffix stops just before the root;
its last edge is supplied separately. The middle path contains both endpoints
that the arms have to reach.
-/

namespace Erdos559.CyclePathClosure

variable {V : Type*}

/-- Consecutive edges of a list-indexed path, without a closing edge. -/
def Along {n : ℕ} (G : SimpleGraph V) (f : Fin n → V) : Prop :=
  ∀ i j, i.val + 1 = j.val → G.Adj (f i) (f j)

private theorem append_along (G : SimpleGraph V) {a b : ℕ}
    (f : Fin (a + 1) → V) (g : Fin (b + 1) → V)
    (hf : Along G f) (hg : Along G g) (hjoin : G.Adj (f (Fin.last a)) (g 0)) :
    Along G (Fin.append f g) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · intro hij
      simpa only [Fin.append_left] using hf i j hij
    · intro hij
      change i.val + 1 = a + 1 + j.val at hij
      have hi := i.isLt
      have hilast : i = Fin.last a := Fin.ext (by simp; omega)
      have hjzero : j = 0 := Fin.ext (by change j.val = 0; omega)
      simpa only [Fin.append_left, Fin.append_right, hilast, hjzero] using hjoin
  · refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · intro hij
      change a + 1 + i.val + 1 = j.val at hij
      have hj := j.isLt
      omega
    · intro hij
      change a + 1 + i.val + 1 = a + 1 + j.val at hij
      simpa only [Fin.append_right] using hg i j (by omega)

private theorem append_first {a b : ℕ} (f : Fin (a + 1) → V) (g : Fin (b + 1) → V) :
    Fin.append f g 0 = f 0 := by
  have h : (0 : Fin ((a + 1) + (b + 1))) = (0 : Fin (a + 1)).castAdd (b + 1) :=
    Fin.ext (by simp)
  rw [h, Fin.append_left]

private theorem append_last {a b : ℕ} (f : Fin (a + 1) → V) (g : Fin (b + 1) → V) :
    Fin.append f g (Fin.last (a + 1 + b)) = g (Fin.last b) :=
  Fin.append_right f g (Fin.last b)

private theorem along_close (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (f : Fin (n + 1) → V)
    (hf : Along G f) (hclose : G.Adj (f (Fin.last n)) (f 0)) :
    ∀ i, G.Adj (f i) (f (i + 1)) := by
  intro i
  have hval : (i + 1).val = (i.val + 1) % (n + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  by_cases hi : i.val + 1 < n + 1
  · exact hf i (i + 1) (by rw [hval, Nat.mod_eq_of_lt hi])
  · have hsize := i.isLt
    have hilast : i = Fin.last n := Fin.ext (by simp; omega)
    have hwrap : i + 1 = 0 := Fin.ext (by
      rw [hval, show i.val + 1 = n + 1 by omega, Nat.mod_self, Fin.val_zero])
    rw [hwrap, hilast]
    exact hclose

/-- Splice three paths through consecutive segments of a cyclic list profile.
The ranges of different pieces are disjoint, while the central path can use
overlapping lists. -/
theorem close_cycle_of_paths (G : SimpleGraph V) {a b c L : ℕ} [NeZero L]
    (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (T : Fin L → Finset V) (first : Fin (a + 1) ↪ V)
    (middle : Fin (b + 1) ↪ V) (last : Fin (c + 1) ↪ V)
    (hfirst : ∀ i, first i ∈ T (Fin.cast hL ((i.castAdd (b + 1)).castAdd (c + 1))))
    (hmiddle : ∀ i, middle i ∈ T (Fin.cast hL ((i.natAdd (a + 1)).castAdd (c + 1))))
    (hlast : ∀ i, last i ∈ T (Fin.cast hL (i.natAdd (a + 1 + (b + 1)))))
    (pathFirst : Along G first) (pathMiddle : Along G middle) (pathLast : Along G last)
    (firstJoin : G.Adj (first (Fin.last a)) (middle 0))
    (lastJoin : G.Adj (middle (Fin.last b)) (last 0))
    (closingEdge : G.Adj (last (Fin.last c)) (first 0))
    (firstMiddle : ∀ i j, first i ≠ middle j) (firstLast : ∀ i j, first i ≠ last j)
    (middleLast : ∀ i j, middle i ≠ last j) :
    ∃ f : Fin L ↪ V, (∀ i, f i ∈ T i) ∧ ∀ i, G.Adj (f i) (f (i + 1)) := by
  subst L
  let fm := Fin.append first middle
  have hfm : Function.Injective fm :=
    Fin.append_injective_iff.mpr ⟨first.injective, middle.injective, firstMiddle⟩
  have hdisjoint : ∀ i j, fm i ≠ last j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · intro j
      simpa only [fm, Fin.append_left] using firstLast i j
    · intro j
      simpa only [fm, Fin.append_right] using middleLast i j
  let f := Fin.append fm last
  have hinj : Function.Injective f :=
    Fin.append_injective_iff.mpr ⟨hfm, last.injective, hdisjoint⟩
  refine ⟨⟨f, hinj⟩, ?_, ?_⟩
  · change ∀ i, f i ∈ T i
    refine Fin.addCases (motive := fun i => f i ∈ T i) ?_ ?_
    · intro i
      refine Fin.addCases (motive := fun j => f (j.castAdd (c + 1)) ∈ T (j.castAdd (c + 1)))
        ?_ ?_ i
      · intro j
        simpa only [f, fm, Fin.append_left, Fin.cast_refl, id_eq] using hfirst j
      · intro j
        simpa only [f, fm, Fin.append_left, Fin.append_right, Fin.cast_refl, id_eq] using hmiddle j
    · intro i
      simpa only [f, Fin.append_right, Fin.cast_refl, id_eq] using hlast i
  · change ∀ i, G.Adj (f i) (f (i + 1))
    have pfm : Along G fm := append_along G first middle pathFirst pathMiddle firstJoin
    have lastOfFirstMiddle : fm (Fin.last (a + 1 + b)) = middle (Fin.last b) :=
      append_last first middle
    have hmjoin : G.Adj (fm (Fin.last (a + 1 + b))) (last 0) := by
      rw [lastOfFirstMiddle]
      exact lastJoin
    have pf : Along G f := append_along G fm last pfm pathLast hmjoin
    have hfLast : f (Fin.last (a + 1 + (b + 1) + c)) = last (Fin.last c) :=
      append_last (a := a + 1 + b) fm last
    have hfFirst : f 0 = first 0 := (append_first (a := a + 1 + b) fm last).trans
      (append_first first middle)
    apply along_close G (n := a + 1 + (b + 1) + c) (by omega) f pf
    rw [hfLast, hfFirst]
    exact closingEdge

/-- A reserved left and right arm may be chosen after the central path. The
middle path starts and ends at reachable vertices and avoids both arm
reservations. Its endpoints are therefore free to be selected by the path
embedding argument. -/
theorem close_cycle_of_reachable_endpoints (G : SimpleGraph V) {a b c L : ℕ} [NeZero L]
    (hL : (a + 1) + (b + 1) + (c + 1) = L) (T : Fin L → Finset V)
    (root : V) (leftReach rightReach leftReserve rightReserve : Set V)
    (reserveDisjoint : Disjoint leftReserve rightReserve)
    (middle : Fin (b + 1) ↪ V)
    (hmiddle : ∀ i, middle i ∈ T (Fin.cast hL ((i.natAdd (a + 1)).castAdd (c + 1))))
    (middleAvoids : ∀ i, middle i ∉ leftReserve ∧ middle i ∉ rightReserve)
    (pathMiddle : Along G middle)
    (startReachable : middle 0 ∈ leftReach) (endReachable : middle (Fin.last b) ∈ rightReach)
    (leftArm : ∀ x ∈ leftReach, ∃ f : Fin (a + 1) ↪ V,
      f 0 = root ∧ Along G f ∧ G.Adj (f (Fin.last a)) x ∧
      ∀ i, f i ∈ leftReserve ∧ f i ∈ T (Fin.cast hL ((i.castAdd (b + 1)).castAdd (c + 1))))
    (rightArm : ∀ y ∈ rightReach, ∃ f : Fin (c + 1) ↪ V,
      Along G f ∧ G.Adj y (f 0) ∧ G.Adj (f (Fin.last c)) root ∧
      ∀ i, f i ∈ rightReserve ∧ f i ∈ T (Fin.cast hL (i.natAdd (a + 1 + (b + 1))))) :
    ∃ f : Fin L ↪ V, (∀ i, f i ∈ T i) ∧ ∀ i, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨first, hroot, pathFirst, firstJoin, hfirst⟩ := leftArm _ startReachable
  obtain ⟨last, pathLast, lastJoin, closingEdge, hlast⟩ := rightArm _ endReachable
  refine close_cycle_of_paths G hL T first middle last
    (fun i => (hfirst i).2) hmiddle (fun i => (hlast i).2) pathFirst pathMiddle pathLast
    firstJoin lastJoin (by simpa only [hroot] using closingEdge) ?_ ?_ ?_
  · intro i j hij
    exact (middleAvoids j).1 (hij ▸ (hfirst i).1)
  · intro i j hij
    exact Set.disjoint_left.mp reserveDisjoint (hfirst i).1 (hij.symm ▸ (hlast j).1)
  · intro i j hij
    exact (middleAvoids i).2 (hij.symm ▸ (hlast j).1)

/-- Data for the long-cycle splice in CNT Lemma 4.2. Each arm has `ℓ` edges.
The middle contains both endpoints and has `L - 2 * ℓ` edges. The first
segment owns the shared root, so the final segment has one fewer vertex. -/
structure ReservedArmsPath (G : SimpleGraph V) (ℓ : ℕ) {L : ℕ}
    (T : Fin L → Finset V) where
  a : ℕ
  b : ℕ
  c : ℕ
  leftLength : a + 1 = ℓ
  middleLength : b = L - 2 * ℓ
  rightLength : c + 2 = ℓ
  total : (a + 1) + (b + 1) + (c + 1) = L
  root : V
  leftReach : Set V
  rightReach : Set V
  leftReserve : Set V
  rightReserve : Set V
  reserveDisjoint : Disjoint leftReserve rightReserve
  middle : Fin (b + 1) ↪ V
  middleMem : ∀ i, middle i ∈ T (Fin.cast total ((i.natAdd (a + 1)).castAdd (c + 1)))
  middleAvoids : ∀ i, middle i ∉ leftReserve ∧ middle i ∉ rightReserve
  pathMiddle : Along G middle
  startReachable : middle 0 ∈ leftReach
  endReachable : middle (Fin.last b) ∈ rightReach
  leftArm : ∀ x ∈ leftReach, ∃ f : Fin (a + 1) ↪ V,
    f 0 = root ∧ Along G f ∧ G.Adj (f (Fin.last a)) x ∧
    ∀ i, f i ∈ leftReserve ∧ f i ∈ T (Fin.cast total ((i.castAdd (b + 1)).castAdd (c + 1)))
  rightArm : ∀ y ∈ rightReach, ∃ f : Fin (c + 1) ↪ V,
    Along G f ∧ G.Adj y (f 0) ∧ G.Adj (f (Fin.last c)) root ∧
    ∀ i, f i ∈ rightReserve ∧ f i ∈ T (Fin.cast total (i.natAdd (a + 1 + (b + 1))))

theorem cycle_of_reserved_arms_path (G : SimpleGraph V) (ℓ : ℕ) {L : ℕ} [NeZero L]
    (T : Fin L → Finset V) (certificate : Nonempty (ReservedArmsPath G ℓ T)) :
    ∃ f : Fin L ↪ V, (∀ i, f i ∈ T i) ∧ ∀ i, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨w⟩ := certificate
  exact close_cycle_of_reachable_endpoints G w.total T w.root w.leftReach w.rightReach
    w.leftReserve w.rightReserve w.reserveDisjoint w.middle w.middleMem w.middleAvoids
    w.pathMiddle w.startReachable w.endReachable w.leftArm w.rightArm

end Erdos559.CyclePathClosure

#print axioms Erdos559.CyclePathClosure.close_cycle_of_paths
#print axioms Erdos559.CyclePathClosure.close_cycle_of_reachable_endpoints
#print axioms Erdos559.CyclePathClosure.cycle_of_reserved_arms_path
