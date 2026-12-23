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
def out (s : String) : IO Unit := do IO.eprintln s; (← IO.getStderr).flush
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
#eval show IO Unit from do
  let L := ((← IO.FS.lines "starts.in").toList.map fun l => ((l.splitOn " ").filter (· ≠ "")).map parseRow)
  let mut cand : Array (Pat × Pat × ℕ) := #[]
  let mut seen : Std.HashSet Pat := {}
  for S in L do
    if !(OmegaLinedSeeds.patternSyntax S && stableOK S) then continue
    for (Q,i) in (S,9) :: ([0,1].filterMap fun m => (rawStep S m).map (·,m)) do
      for n in List.range 11 do
        let T := Q.take n
        if n ≥ 4 && n ≤ Q.length && !seen.contains T then
          seen := seen.insert T
          cand := cand.push (T,S,i)
  out s!"{cand.size}"
  for n in List.range 11 do
    for (T,S,i) in cand do
      if T.length = n then
        let c := cl 5 T
        if c ≠ "A" then out s!"{n} {c} case {cs T} | {shw T} | from {S.length} call {i} | {shw S} | {cl 4 S}"
