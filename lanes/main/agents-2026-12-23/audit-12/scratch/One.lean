import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
import LogicUnity.CrossRepo.RoadCrossRootTool
/-! The one covered tape with five rows that `Full5.lean` did not confirm at depth 60: a derivation by the rules of `Cls` (calls to the end, then leaf, ω-pointer or sum), printed. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawFrozenSuffixCopy LogicUnity.CrossRepo.RawIsolatedProduct LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def tp : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,4,5,6],2)]
partial def cert (seen : IO.Ref (List (Pat × ℕ))) (P : Pat) : IO (Option ℕ) := do
  if let some d := (← seen.get).lookup P then return some d
  if !OmegaLinedSeeds.patternSyntax P then return none
  let put (d : ℕ) (s : String) : IO (Option ℕ) := do seen.modify ((P,d) :: ·); IO.println s!"{P.length} rows, needs depth {d}: {s}"; (← IO.getStdout).flush; return some d
  if P = base then return ← put 1 "base"
  if (Tool.leafR Tool.reader P).isSome then return ← put 1 "leaf"
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    if let some d ← cert seen (base++D) then return ← put (d+1) "omega"
  for c in List.range P.length do
    if Count.cutAtB P c then
      if let some a ← cert seen (P.take c) then
        if let some b ← cert seen (base++Compose.unLift (c-2) (P.drop c)) then return ← put (max a b + 1) s!"sum at {c}"
  match Compose.childOf P with
  | some Q => if let some d ← cert seen Q then return ← put (d+1) "call" else return none
  | none => IO.println s!"no: {P.length} rows"; return none
def main : IO Unit := do
  let r ← IO.mkRef []
  IO.println s!"answer {← cert r tp}"
