import LogicUnity.CrossRepo.RoadCrossRootPlainRootSecond
import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof

/-! # Tapes with one root: all together

`rootResults` proves `RootResults`. Separately: `ifMeasure` (`PlainRootBase`), `ifRanked` (`PlainRootSecond`), and `seqOneStrict`, a stronger form of `PlainArith.SeqOne` found by audit 19. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot

/-- **All statements of `RootResults` hold.** -/
theorem rootResults : RootResults :=
  ⟨coverage,earlierProgram,⟨calmRight,calmTest,calmFinite,oneAddress,commonStart,chainRoots,notNeeded⟩,⟨sixFails,fewRows,fiveRows,leastFail⟩,
    ⟨carefulProgram,carefulSound,carefulAnswers⟩,examples⟩

open PlainArith in
/-- **Exactly one entry x[n], and it is below x.** -/
theorem seqOneStrict : SeqOneStrict := fun x l n => by
  obtain ⟨y,⟨e,b⟩,-⟩ := seqOne x l n
  obtain ⟨u,rfl⟩ := name_ord l
  have h (z) (hz : Entry u.ord n z) : z = y := (entry_iff.mp hz).trans (entry_iff.mp e).symm
  exact ⟨⟨y,e,h⟩,fun z hz p => h z hz ▸ b p⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot
