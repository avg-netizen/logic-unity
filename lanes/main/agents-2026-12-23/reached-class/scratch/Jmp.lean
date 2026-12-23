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
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product BOPath.Successor in
def out (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def ext (P : Pat) : List Pat := ((LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count.subs (P.length+1)).flatMap fun s => [1,2,3,4,5].map fun l => P ++ [(s++[P.length+1,P.length+2],l)]).filter OmegaLinedSeeds.patternSyntax
def _root_.main (_ : List String) : IO Unit := do
  let U0 : Pat := LogicUnity.CrossRepo.BOPath.Above.Product.stem
  let mut L := [U0]
  for i in List.range 5 do
    let mut c := 0
    for U in L do
      let P := U ++ BOPath.Above.Product.epsStep (BOPath.Above.Product.slot (U.drop 3))
      let e := cl 4 U
      if e == "A" then
        c := c+1
        let r := cl 5 P
        if r != "A" then out s!"{P.length} {r} stable {stableOK U} {stableOK P} | {shw U} | {shw (P.drop (U.length-2))} | {wt U}"
    out s!"# {i} : {L.length} {c}"
    if i < 4 then L := (L.flatMap ext).filter fun Q => (Q.drop 3).all fun r => formOK r
