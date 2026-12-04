import CyclePathClosure
import Mathlib.Data.Fin.Rev

/-!
Cyclic indices for the two reserved arms in CNT Lemma 4.2. The two arms
are initially oriented away from their shared root. The right arm is
reversed when the central path is spliced into the cycle.
-/

open scoped Classical

namespace Erdos559.CycleLongClosure

open CyclePathClosure

variable {V : Type*} {a b c L : ℕ}

/-- An arm includes the endpoint that will belong to the central path. -/
def leftIndex (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (i : Fin (a + 2)) : Fin L :=
  ⟨i.val, by have := i.isLt; omega⟩

def middleIndex (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (i : Fin (b + 1)) : Fin L :=
  ⟨a + 1 + i.val, by have := i.isLt; omega⟩

/-- Starting at vertex 0, traverse the closing edge backwards. -/
def rightIndex (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (i : Fin (c + 3)) : Fin L :=
  ⟨if i.val = 0 then 0 else L - i.val, by
    have := i.isLt
    split <;> omega⟩

theorem leftIndex_zero (hL : (a + 1) + (b + 1) + (c + 1) = L) [NeZero L] :
    leftIndex hL 0 = (0 : Fin L) := by
  apply Fin.ext
  rfl

theorem rightIndex_zero (hL : (a + 1) + (b + 1) + (c + 1) = L) [NeZero L] :
    rightIndex hL 0 = (0 : Fin L) := by
  apply Fin.ext
  simp [rightIndex]

theorem leftIndex_endpoint (hL : (a + 1) + (b + 1) + (c + 1) = L) :
    leftIndex hL (Fin.last (a + 1)) = middleIndex hL 0 := by
  apply Fin.ext
  simp [leftIndex, middleIndex]

theorem rightIndex_endpoint (hL : (a + 1) + (b + 1) + (c + 1) = L) :
    rightIndex hL (Fin.last (c + 2)) = middleIndex hL (Fin.last b) := by
  apply Fin.ext
  simp [rightIndex, middleIndex]
  omega

/-- The suffix omits the root and the endpoint, then reverses direction. -/
def rightInterior (i : Fin (c + 1)) : Fin (c + 3) :=
  ⟨c + 1 - i.val, by have := i.isLt; omega⟩

private theorem rightInterior_positive (i : Fin (c + 1)) : 0 < (rightInterior i).val := by
  have := i.isLt
  simp only [rightInterior]
  omega

private theorem rightInterior_injective (c : ℕ) :
    Function.Injective (rightInterior (c := c)) := by
  intro i j h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  simp only [rightInterior] at hv
  exact Fin.ext (by omega)

private theorem leftIndex_body (hL : (a + 1) + (b + 1) + (c + 1) = L) (i : Fin (a + 1)) :
    leftIndex hL i.castSucc = Fin.cast hL ((i.castAdd (b + 1)).castAdd (c + 1)) := by
  apply Fin.ext
  rfl

private theorem middleIndex_body (hL : (a + 1) + (b + 1) + (c + 1) = L) (i : Fin (b + 1)) :
    middleIndex hL i = Fin.cast hL ((i.natAdd (a + 1)).castAdd (c + 1)) := by
  apply Fin.ext
  rfl

private theorem rightIndex_body (hL : (a + 1) + (b + 1) + (c + 1) = L) (i : Fin (c + 1)) :
    rightIndex hL (rightInterior i) = Fin.cast hL (i.natAdd (a + 1 + (b + 1))) := by
  apply Fin.ext
  have h := (rightInterior_positive i).ne'
  simp only [rightIndex, if_neg h, Fin.val_cast, Fin.val_natAdd]
  change L - (c + 1 - i.val) = _
  have := i.isLt
  omega

/-- Use ordinary forward paths to both reachable endpoints to build the
existing cycle certificate. Endpoint vertices are owned by the middle
path and the shared root is owned by the left arm. -/
theorem reservedArmsPath_of_middle_path (G : SimpleGraph V) (ℓ : ℕ)
    (hL : (a + 1) + (b + 1) + (c + 1) = L)
    (ha : a + 1 = ℓ) (hb : b = L - 2 * ℓ) (hc : c + 2 = ℓ)
    (T : Fin L → Finset V) (root : V)
    (leftReach rightReach leftReserve rightReserve : Set V)
    (hdisjoint : Disjoint leftReserve rightReserve)
    (middle : Fin (b + 1) ↪ V)
    (hmiddle : ∀ i, middle i ∈ T (middleIndex hL i))
    (havoid : ∀ i, middle i ∉ leftReserve ∧ middle i ∉ rightReserve)
    (hpath : Along G middle)
    (hstart : middle 0 ∈ leftReach) (hend : middle (Fin.last b) ∈ rightReach)
    (hleft : ∀ x ∈ leftReach, ∃ f : Fin (a + 2) ↪ V,
      f 0 = root ∧ f (Fin.last (a + 1)) = x ∧ Along G f ∧
      (∀ i, f i ∈ T (leftIndex hL i)) ∧ ∀ i : Fin (a + 1), f i.castSucc ∈ leftReserve)
    (hright : ∀ y ∈ rightReach, ∃ f : Fin (c + 3) ↪ V,
      f 0 = root ∧ f (Fin.last (c + 2)) = y ∧ Along G f ∧
      (∀ i, f i ∈ T (rightIndex hL i)) ∧ ∀ i : Fin (c + 1), f (rightInterior i) ∈ rightReserve) :
    Nonempty (ReservedArmsPath G ℓ T) := by
  refine ⟨⟨a, b, c, ha, hb, hc, hL, root, leftReach, rightReach, leftReserve, rightReserve,
    hdisjoint, middle, ?_, havoid, hpath, hstart, hend, ?_, ?_⟩⟩
  · intro i
    simpa only [middleIndex_body] using hmiddle i
  · intro x hx
    obtain ⟨f, hroot, hx, hAlong, hmem, hReserve⟩ := hleft x hx
    let first : Fin (a + 1) ↪ V :=
      ⟨fun i => f i.castSucc, fun _ _ he => Fin.ext (congrArg (fun j : Fin (a + 2) => j.val) (f.injective he))⟩
    refine ⟨first, hroot, ?_, ?_, ?_⟩
    · intro i j hij
      exact hAlong i.castSucc j.castSucc hij
    · rw [← hx]
      exact hAlong (Fin.last a).castSucc (Fin.last (a + 1)) rfl
    · intro i
      refine ⟨hReserve i, ?_⟩
      change f i.castSucc ∈ _
      simpa only [leftIndex_body] using hmem i.castSucc
  · intro y hy
    obtain ⟨f, hroot, hy, hAlong, hmem, hReserve⟩ := hright y hy
    let last : Fin (c + 1) ↪ V :=
      ⟨fun i => f (rightInterior i), f.injective.comp (rightInterior_injective c)⟩
    refine ⟨last, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      apply SimpleGraph.Adj.symm
      apply hAlong (rightInterior j) (rightInterior i)
      have hi := i.isLt
      have hj := j.isLt
      simp only [rightInterior]
      omega
    · rw [← hy]
      exact (hAlong (rightInterior 0) (Fin.last (c + 2)) (by simp [rightInterior])).symm
    · rw [← hroot]
      exact (hAlong 0 (rightInterior (Fin.last c)) (by simp [rightInterior])).symm
    · intro i
      refine ⟨hReserve i, ?_⟩
      change f (rightInterior i) ∈ _
      simpa only [rightIndex_body] using hmem (rightInterior i)

/-- Ordered middle edges from the prefix embedding have the form used by
the cycle splice. -/
theorem along_of_ordered_edges (G : SimpleGraph V) (f : Fin (b + 1) → V)
    (h : ∀ i : Fin b, G.Adj (f i.castSucc) (f i.succ)) : Along G f := by
  intro i j hij
  let k : Fin b := ⟨i.val, by have := j.isLt; omega⟩
  have hi : k.castSucc = i := Fin.ext rfl
  have hj : k.succ = j := Fin.ext hij
  simpa only [hi, hj] using h k

#print axioms reservedArmsPath_of_middle_path
#print axioms along_of_ordered_edges

end Erdos559.CycleLongClosure
