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
#eval show IO Unit from do
  let c : Pat := [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([4,5,6,7],1)]
  let mut P := LogicUnity.CrossRepo.BOPath.Above.Product.stem ++ c
  for _ in List.range 4 do
    out s!"{shw P} case {cs P} rd {(Comp.rdP (P.drop 3)).map pT} wt {wt P} blk {Wide.blkAQ (P.drop 3)} {cl 5 P}"
    P := (rawStep P 0).getD []
