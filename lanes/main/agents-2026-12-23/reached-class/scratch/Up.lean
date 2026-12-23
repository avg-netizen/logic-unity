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
def ext (P : Pat) : List Pat := ((LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count.subs (P.length+1)).flatMap fun s => [1,2,3,4,5].map fun l => P ++ [(s++[P.length+1,P.length+2],l)]).filter OmegaLinedSeeds.patternSyntax
def jmp (U : Pat) : Pat := U ++ BOPath.Above.Product.epsStep (BOPath.Above.Product.slot (U.drop 3))
def isEps (P : Pat) : Bool := match Comp.valG Comp.lfW 5 P with | some (.at _ .z) => true | _ => false
def _root_.main (_ : List String) : IO Unit := do
  let e8 : Pat := LogicUnity.CrossRepo.BOPath.Above.Product.stem ++ [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([4,5,6,7],1),([3,4,7,8],1),([0,1,2,7,8,9],3)]
  let s7 := e8.take 7
  let lk := fun (T : Pat) => (ext T).filter fun Q => (Q.drop 3).all fun r => formOK r
  out s!"{shw s7} {cl 6 s7}"
  for T in [s7,e8] do
    for X in lk T do
      let c := cl 5 X
      if c != "-" then out s!"{c} {shw X}"
      for Y in lk X do
        let c := cl 4 Y
        if c == "A" then out s!"  {c} {shw Y}"
  out "done"
