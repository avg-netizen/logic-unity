import LogicUnity.CrossRepo.RoadCrossRootPlainBaseProof
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainBase LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain
open scoped Ordinal
open Ordinal
#print axioms baseResults
/-- There are bases: the ε-jump, and the one for its fixed points. There are blocks to which J is appended: the first 6 rows of the tape of C. -/
example : (∃ J F, Base J F) ∧ ∃ F, Base (up epsJump) F := ⟨⟨_,_,epsBase⟩,_,baseDerived _ _ epsBase⟩
/-- There is a tape as in `BaseShort`, of rank ε₀. -/
example : ∃ P, Shorter P 0 := baseShort.2 0 (Ordinal.opow_pos _ omega0_pos) omega0_ne_zero.symm (Ordinal.opow_pos _ omega0_pos).ne
