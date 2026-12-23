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
#eval do
  for P in [farP,farQ] do
    out s!"{P.length} case {cs P} stable {stableOK P} tame {Unst.tameB P.length P} | {shw P} "
    out s!"  {wt P}"
    out s!"  {cl 5 P}"
  match rawStep farQ 0 with
      | some Q => out s!"  call: {Q.length} case {cs Q} stable {stableOK Q} | {shw Q}"
      | none => pure ()
  match rawStep farP 1 with
      | some Q => out s!"  call: {Q.length} case {cs Q} stable {stableOK Q} | {shw Q}"
      | none => pure ()
  for n in List.range 14 do
    let P := farQ.take n
    if OmegaLinedSeeds.patternSyntax P then out s!"take {n}: case {cs P} stable {stableOK P} {cl 4 P} | {wt P}"
