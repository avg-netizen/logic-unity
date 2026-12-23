import LogicUnity.CrossRepo.RoadCrossRootPlainRootSecond
import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof

/-! # Tapes with one root: all together

`rootResults` proves `RootResults`. Separately: `ifMeasure` (`PlainRootBase`), `ifRanked` (`PlainRootSecond`), and `seqOneStrict`, a second name for `PlainArith.seqOne`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot

/-- **All statements of `RootResults` hold.** -/
theorem rootResults : RootResults :=
  ⟨coverage,earlierProgram,⟨calmRight,calmTest,calmFinite,oneAddress,commonStart,chainRoots,notNeeded⟩,⟨sixFails,fewRows,fiveRows,leastFail⟩,
    ⟨carefulProgram,carefulSound,carefulAnswers⟩,examples⟩

/-- **Exactly one entry x[n], and it is below x.** -/
theorem seqOneStrict : SeqOneStrict := PlainArith.seqOne

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot
