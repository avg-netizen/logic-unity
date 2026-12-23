import LogicUnity.CrossRepo.RoadCrossRootPlainArithSeq
import LogicUnity.CrossRepo.RoadCrossRootPlainArithCover

/-! # Computing with names: all together

`arithResults` proves all statements of `RoadCrossRootPlainArith`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

/-- **All statements of `RoadCrossRootPlainArith` hold.** -/
theorem arithResults : ArithResults :=
  ⟨⟨namesDecided,namesCompared,namesCanonical⟩,⟨arithKnown,heightClosed,tapesClosed⟩,⟨seqOne,seqKnown,bachmannKnown,seqFormulas,seqRows⟩,⟨hardyKnown,hardyRows⟩,
    ⟨coveringDecided,narrowKnown⟩,ranksOfClass⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
