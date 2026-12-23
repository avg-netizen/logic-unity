import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootMainOrder
import LogicUnity.CrossRepo.RoadCrossRootToolWide
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RawCallOrder
mutual
partial def pA : Wide.At → String
  | .sd => "C" | .ix c => s!"eps({pT c})" | .mv i p q c => s!"[{i};{pA p};{pA q};{pT c}]"
partial def pT : Wide.Tm → String
  | .z => "0" | .pw e r => s!"w^({pT e})+{pT r}" | .at a r => s!"{pA a}+{pT r}"
end
def row (r : Row × ℕ) : String := String.join (r.1.map fun n => if n < 10 then toString n else String.ofList [Char.ofNat (87+n)]) ++ "/" ++ toString r.2
def shw (P : Pat) : String := " ".intercalate ((P.drop 2).map row)
def cs (P : Pat) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"
def cl (k : ℕ) (P : Pat) : String := match askB leafAT k P with
  | some true => "A" | some false => "-" | none => "?"
def wt (P : Pat) : String := match Comp.valG Comp.lfW 6 P with | some t => pT t | none => "."
def out (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
/-- args: file, longest tape looked at, depth of calls -/
def _root_.main (a : List String) : IO Unit := do
  let cap := (a.getD 1 "10").toNat!
  let d := (a.getD 2 "2").toNat!
  let L := ((← IO.FS.lines a.head!).toList.map fun l => ((l.splitOn " ").filter (· ≠ "")).map parseRow)
  let mut seen : Std.HashMap Pat String := {}
  let mut full : Std.HashSet Pat := {}
  for S in L do
    if !(OmegaLinedSeeds.patternSyntax S && stableOK S) then continue
    let mut layer := [S]
    for i in List.range (d+1) do
      for Q in layer do
        for n in List.range (cap+1) do
          let T := Q.take n
          if n ≥ 4 && n ≤ Q.length && !seen.contains T then
            let c := cl 5 T
            seen := seen.insert T c
            if c ≠ "A" then out s!"{n} {c} case {cs T} | {shw T} | from {S.length} depth {i} | {shw S} | {cl 4 S}"
      let new := (layer.flatMap fun Q => [0,1].filterMap fun m => rawStep Q m).filter fun Q => !full.contains Q && Q.length ≤ 24
      full := full.insertMany new
      layer := new
  out s!"done {L.length} {seen.size}"
