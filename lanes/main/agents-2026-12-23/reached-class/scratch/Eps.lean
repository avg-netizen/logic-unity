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
  let U0 : Pat := LogicUnity.CrossRepo.BOPath.Above.Product.stem
  let mut L := [U0]
  let mut S : List Pat := []
  for i in List.range 4 do
    L := (L.flatMap ext).filter fun Q => (Q.drop 3).all fun r => formOK r
    let E := L.filter fun U => stableOK U && isEps U
    for U in E do out s!"eps {U.length} | {shw U} | {wt U} | jump {cl 5 (jmp U)}"
    S := S ++ E
  let mut seen : Std.HashSet Pat := {}
  for U in S do
    for R in [jmp U,jmp (jmp U)] do
      let mut layer := [R]
      for i in List.range 7 do
        for Q in layer do
          for n in List.range 9 do
            let T := Q.take n
            if n ≥ 4 && n ≤ Q.length && !seen.contains T then
              seen := seen.insert T
              let c := cl 5 T
              if c ≠ "A" then out s!"{n} {c} case {cs T} | {shw T} | from {R.length} depth {i} | {shw R}"
        layer := (layer.flatMap fun Q => [0,1].filterMap fun m => rawStep Q m).filter fun Q => Q.length ≤ 24
  out s!"done {S.length} {seen.size}"
