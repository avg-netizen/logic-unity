import LogicUnity.CrossRepo.HeightWilkenTracePlay
import LogicUnity.CrossRepo.DotWilkenHeightChainGrid

/-!
# A stack of active row-two predecessors

The predecessors of each new marker form an initial segment of the
stack. The first forbidden chain length bounds the number retained.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper
open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace install install_same install_before Links)
open HeightWilkenTrace (Legal Play)
open RnChainVeblenCube (chainValue)
open DotWilkenHeight (StrictTwoChain chainValue_le_of_nativeChain nativeChainLast)
open scoped Ordinal Classical
variable {R : Rows} {A B : ℕ → O} {S U V : Finset O}
variable {N n i j k : ℕ} {a b c d x y u v z : O} {f g : O → O} {t r : Trace}
open RnSerialCalibration (rows_refl rows_le rows2_rows1)
open RnAnFamily (rows1_between)
open RnKappaIndex (rows1_trans)
open RnAllRowCore313 (rowTwo_between_of_rowOne)
open RnBeyondCore (rows2_trans)


def Stack (R : Rows) (A : ℕ → O) (i : ℕ) : Prop := ∀ j < i, Links R A j (A j)

theorem Stack.push (s : Stack R A i) (ji : j ≤ i) (l : Links R A j c) :
    Stack R (install A j c) (j+1) := by
  intro m hm k hk
  rw [install_before (show k < j by omega)]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl|e
  · rw [install_same]
    exact l _ hk
  rw [install_before e]
  exact s m (e.trans_le ji) _ hk

theorem Stack.threshold (hR : presents (· ≤ 2) false R)
    (s : Stack R A i) (hi : n+1 ≤ i) (l : Links R A i c) : chainValue (n+2) ≤ c := by
  let F := install A (n+1) c
  have u : Stack R F (n+2) := s.push hi (fun k hk => l k (hk.trans_le hi))
  let h := fun k : Fin (n+2) => F k
  have p : StrictTwoChain R h := by
    refine ⟨fun j k jk => (u k k.isLt j jk).1,?_⟩
    intro j k jk
    rcases jk.eq_or_lt with rfl|jk
    · exact rows_refl hR (by decide) le_rfl _
    · exact (u k k.isLt j jk).2
  exact (chainValue_le_of_nativeChain hR p).trans_eq (install_same _ _ _)

theorem Stack.enter (hR : presents (· ≤ 2) false R) (s : Stack R A i)
    (b : ∀ m < i, A m < c) (low : c < chainValue (n+2)) :
    ∃ j, j ≤ i ∧ j < n+1 ∧ Links R A j c ∧
      ∀ k < i, R 2 (A k) c → k < j := by
  have stop : ∃ j, ¬(j < i ∧ R 2 (A j) c) := ⟨i, fun h => lt_irrefl i h.1⟩
  let j := Nat.find stop
  have ji : j ≤ i := Nat.find_min' stop (fun h => lt_irrefl i h.1)
  have l : Links R A j c := by
    intro k kj
    have h := of_not_not (Nat.find_min stop kj)
    exact ⟨b _ h.1,h.2⟩
  have s' : Stack R A j := fun q h => s q (h.trans_le ji)
  refine ⟨j,ji,lt_of_not_ge (fun p => low.not_ge (s'.threshold hR p l)),l,?_⟩
  intro k ki e
  by_contra! jk
  apply Nat.find_spec stop
  refine ⟨jk.trans_lt ki,?_⟩
  rcases jk.eq_or_lt with rfl|h
  · exact e
  exact rows2_trans hR (s k ki j h).2 e


end LogicUnity.CrossRepo.HeightChainUpper

#print axioms LogicUnity.CrossRepo.HeightChainUpper.Stack.push
#print axioms LogicUnity.CrossRepo.HeightChainUpper.Stack.threshold
#print axioms LogicUnity.CrossRepo.HeightChainUpper.Stack.enter

