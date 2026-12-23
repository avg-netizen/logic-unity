import LogicUnity.CrossRepo.RoadCrossRootPlainArithSeq

/-! # The sequences x[n]

`entry_iff`: on names the plain entry is `CNam.fs`. `seqOne`, `seqKnown`, `bachmannKnown`, `seqFormulas`, `seqRows`, `hardyKnown`, `hardyRows`. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 100000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open PlainMain hiding isName_iff
open PlainMore
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {x y z : O} {i j k : CutAddr} {u v : CNam} {P Q : Tape} {n m : ℕ}

/-- The statement that the words of `SeqOne` make: exactly one entry, and every entry is below x if x > 0. -/
def SeqOneWords : Prop := ∀ x < H, ∀ n, (∃! y, Entry x n y) ∧ ∀ y, Entry x n y → 0 < x → y < x
theorem seqOneWords : SeqOneWords := fun x l n => by
  obtain ⟨u,rfl⟩ := name_ord l
  exact ⟨⟨_,entry_fs u n,fun y h => entry_iff.mp h⟩,fun y h p => by rw [entry_iff.mp h]; exact lt_ord.mp (fs_lt (pos_ne.mp p) n)⟩
theorem stronger (h : SeqOneWords) : SeqOne := fun x l n => by
  obtain ⟨⟨y,a,b⟩,c⟩ := h x l n
  exact ⟨y,⟨a,c y a⟩,fun z k => b z k.1⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith.seqOneWords
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith.stronger
