import LogicUnity.CrossRepo.RoadCrossRootPlainRootProof
import LogicUnity.CrossRepo.RoadCrossRootPlainRunNamesProof
/-! The two changed statements, written out; the old forms follow from them. Then the other places with a side condition inside "exactly one": without the condition the uniqueness is false. -/
namespace Definitions6
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
open scoped Ordinal
open Ordinal

/-- As a part of `ArithResults`. -/
theorem seq_one (h : PlainArith.ArithResults) : ∀ x < H, ∀ n, (∃! y, PlainArith.Entry x n y) ∧ ∀ y, PlainArith.Entry x n y → 0 < x → y < x := h.2.2.1.1
/-- As a part of `CountResults`. -/
theorem nat_sum (h : PlainCount.CountResults) : ∀ x < H, ∀ y < H, (∃! z, PlainCount.NatSum x y z) ∧ ∀ z, PlainCount.NatSum x y z → z < H := h.1.2.1.1
theorem same_words : PlainArith.SeqOne ↔ PlainRoot.SeqOneStrict := Iff.rfl
theorem old_seq (h : PlainArith.SeqOne) : ∀ x < H, ∀ n, ∃! y, PlainArith.Entry x n y ∧ (0 < x → y < x) := fun x l n => by
  obtain ⟨⟨y,e,u⟩,b⟩ := h x l n
  exact ⟨y,⟨e,b y e⟩,fun z k => u z k.1⟩
theorem old_nat (h : PlainCount.NatSumKnown) : ∀ x < H, ∀ y < H, ∃! z, PlainCount.NatSum x y z ∧ z < H := fun x l y k => by
  obtain ⟨⟨z,e,u⟩,b⟩ := h.1 x l y k
  exact ⟨z,⟨e,b z e⟩,fun w q => u w q.1⟩
/-- `LeastRows`: without "proper beginning" there are two tapes, here for the rank ω. -/
theorem least_needs : ∃ P Q, Valid P ∧ Valid Q ∧ PlainRank P ω ∧ PlainRank Q ω ∧ P ≠ Q := by
  obtain ⟨-,-,⟨-,-,-,-,-,-,⟨v,r,-⟩,-⟩,⟨⟨v',r',-⟩,-⟩,-⟩ := PlainRoot.rootResults
  exact ⟨_,_,v,v',r,r',by decide⟩
/-- `CoveringKnown`: without "normal" there are two terms. -/
theorem term_needs : ∃ s t : Term, s ≠ t ∧ s.value = t.value := by
  refine ⟨.pow .zero (.pow (.pow .zero .zero) .zero),.pow (.pow .zero .zero) .zero,by simp,?_⟩
  simp [Term.value]
/-- `CanonKnown`: without `Index` there are two sums. -/
theorem sum_needs : ∃ c d : Sums, c ≠ d ∧ c.val = d.val := by
  refine ⟨.low (.ofNat 0) (.low (.ofNat 1) .nil),.low (.ofNat 1) .nil,by simp,?_⟩
  have a : (NONote.ofNat 0).repr = 0 := by simp [NONote.ofNat,NONote.repr]
  have b : (NONote.ofNat 1).repr = 1 := by simp [NONote.ofNat,NONote.repr]
  simp [Sums.val,a,b]
end Definitions6
#print axioms Definitions6.seq_one
#print axioms Definitions6.nat_sum
#print axioms Definitions6.least_needs
#print axioms Definitions6.term_needs
#print axioms Definitions6.sum_needs
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot.seqOneStrict
open LogicUnity.CrossRepo.RoadCrossRoot.Plain
/- `OneAddress`: without the program two addresses lead to the same tape under rule 3, from the tape of rank ω. -/
def om : Tape := stem ++ [([0,1,2,3,4,5],3)]
#eval (PlainRoot.arrive om [0] == PlainRoot.arrive om [1,0,0], (PlainRoot.arrive om [0]).map fun P => (P,rule P))
/- Rule 5: the old row 4 is completed too. -/
def rf : Tape := two ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([4,5,6],1)]
#eval (rule rf, copy rf, (copy rf).map completeAll)
/- The same if only the copy (row 5) is completed: another tape. -/
#eval (copy rf).map fun Q => (complete Q 5, complete Q 5 == completeAll Q)
