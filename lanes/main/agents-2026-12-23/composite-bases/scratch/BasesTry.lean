import BasesShift
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk Tm OmegaLinedSeeds
instance : Repr Step := ⟨fun s _ => match s with | .cut n => s!"c{n}" | .call n => s!"k{n}"⟩
def B : ℕ → Pat := upgrade epsStep
def L1 : ℕ → Pat := lifted epsStep 1
def litTape' : Pat := stem++product atomRows rootZero
def absTape' : Pat := inflate (stem++product rootZero rootZero) ((stem++factorRows).drop 2)
def sumTape' : Pat := inflate (stem++factorRows) ((stem++product rootZero rootZero).drop 2)
def ptrTape' : Pat := omegaPointer ((inflate (stem++factorRows) ((stem++rootZero).drop 2)).drop 2)
/-- first value of the derived base, on the block of ε₀ -/
def zetaTape : Pat := stem++(rootZero++B (slot rootZero))
def zetaSum : Pat := inflate zetaTape ((stem++product rootZero rootZero).drop 2)
def tm {α} [Repr α] (s : String) (f : Unit → α) : IO Unit := do
  let a ← IO.monoMsNow; let r := f (); let t := toString (repr r); let b ← IO.monoMsNow
  IO.println s!"{s}: {t} [{b-a} ms]"
def rootB : Pat := family B 0
def rootSum : Pat := inflate rootB ((stem++product rootZero rootZero).drop 2)
def rootE : Pat := inflate rootB ((stem++rootZero).drop 2)
#eval do
  for (n,T) in [("eps",epsStep),("upg",B),("lift",L1)] do
    for (m,P) in [("C",stem++factorRows),("lit",litTape'),("abs",absTape'),("sum",sumTape'),("ptr",ptrTape')] do
     for f in [12,24] do
      tm s!"{f} {n} {m} {P.length}" fun _ => nameB T [T,epsStep] f P
#eval do
  for (n,T) in [("upg",B),("eps",epsStep),("lift",L1)] do
    for (m,P) in [("zeta",zetaTape),("zetaSum",zetaSum),("rootB",rootB),("rootE",rootE),("rootSum",rootSum),("rootL",family L1 0)] do
     for f in [6,24,40] do
      tm s!"{f} {n} {m} {P.length}" fun _ => nameB T [T,epsStep] f P
end LogicUnity.CrossRepo.RoadCrossRoot.Compose
