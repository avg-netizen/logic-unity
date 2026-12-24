import LogicUnity.CrossRepo.RoadCrossRootLimitEntriesNames
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA.Raw LogicUnity.TrackA
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
set_option linter.all false
def tst (P : Pat) : String := match Entry.inJT 14 P with | some true => "in" | some false => "OUT" | none => "?"
def cs (P : Pat) : String := match LogicUnity.TrackA.Raw.case P with | .successor => "succ" | .limit => "limit" | .M => "M" | _ => "other"
def om : Bl := .leaf [LogicUnity.CrossRepo.RawPointerWords.nodeRow 3 4]
def C : Bl := seedB
def ws : List (String × Ww) := [("eps",.st .eps),("cp eps",.cp (.st .eps)),("cat eps eps",.cat (.st .eps) (.st .eps)),("ov eps w",.ov (.st .eps) om),
  ("ins0 C C",.st (.ins 0 C C)),("ins1 C C",.st (.ins 1 C C)),("cp ins0 C C",.cp (.st (.ins 0 C C))),("cat eps ins0",.cat (.st .eps) (.st (.ins 0 C C))),("cat ins0 eps",.cat (.st (.ins 0 C C)) (.st .eps)),("ov ins0 w",.ov (.st (.ins 0 C C)) om)]
def go : IO Unit := do
  IO.println s!"C {repr C.rows} {tst (stem++C.rows)}"
  for (w,W) in ws do
    let P := stem ++ (Bl.row C W).rows
    let c := (List.range 1).map fun m => match rawStep P m with | some Q => s!"{Q.length}:{tst Q}" | none => "-"
    IO.println s!"{w} | {P.length} {cs P} wide {(Comp.rdP (P.drop 3)).isSome} {tst P} | call {c} | {if P.length < 20 then toString (repr (P.drop 3)) else ""}"
    (← IO.getStdout).flush
#eval go
