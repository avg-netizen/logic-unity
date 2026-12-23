import LogicUnity.CrossRepo.RoadCrossRootWqoFzeta
import LogicUnity.CrossRepo.RoadCrossRootToolRun
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteLaw
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.DotCrossRootGapScalar LogicUnity.CrossRepo.DotCrossRootGapEmit
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
def sh (P : Pat) : String := String.join (P.map fun r => "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ (if r.2=0 then "" else s!"/{r.2}"))
def w : ONote := .oadd 1 1 0
def pw (e : ONote) (r : ONote := 0) : ONote := .oadd e 1 r
def tapeO (o : ONote) : Pat := stem ++ emit rootZero (DotCrossRootGapCompile.digits o)
/-- comparison of the ranks of two chain tapes by their names (walks) -/
def cmpT' (P Q : Pat) : String := match endpointE epsStep 400 P, endpointE epsStep 400 Q with
  | some i, some j => match cmpE epsStep i j with | .eq => "equal rank" | .lt => "smaller" | .gt => "larger"
  | _, _ => "no name"
/-- unary steps, then call n -/
partial def callN (P : Pat) (n : Nat) : Option Pat := match Raw.case P with
  | .M => (Raw.M P).bind (callN · n) | .limit => rawStep P n | _ => none
def fsN (o : ONote) (n : Nat) : ONote := match o.fundamentalSequence with | .inr f => f (2^(n+1)-1+shift o) | .inl _ => 0
/-- the index by the law -/
def law (o : ONote) (n : Nat) : ONote := let rec go : ONote → ONote
  | .zero => 0
  | .oadd e m .zero => if e = w then (if m = 1 then pw (.ofNat (2^(n+1)-1)) else .oadd e (m-1) (pw (.ofNat (2^(n+1)-1)))) else fsN (.oadd e m 0) n
  | .oadd e m r => .oadd e m (go r)
  go o
def tst (nm : String) (o : ONote) : IO Unit := do
  let P := tapeO o
  IO.println s!"{nm}: {repr o}: {P.length} rows, chain {LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.inChain P}"
  for n in [0,1] do
    let some Q := callN P n | IO.println "no call"
    let L := law o n
    IO.println s!"  call {n}: {Q.length} rows; law {repr L}: {cmpT' Q (tapeO L)}; x[n] = {repr (fsN o n)}: {cmpT' Q (tapeO (fsN o n))}"

#eval sh (tapeO w)
#eval sh (tapeO (pw w))
#eval sh (tapeO (pw w 1))
#eval sh (tapeO (.oadd w 2 0))
#eval sh (tapeO (pw (pw 2)))
#eval sh (tapeO (pw (pw w)))
#eval sh (rootZero ++ seg rootZero 7)
#eval tst "w^2" (pw 2)
#eval tst "w^w" (pw w)
#eval tst "w^w*2" (.oadd w 2 0)
#eval tst "w^w+w" (pw w w)
#eval tst "w^(w+1)" (pw (pw 1 1))
#eval tst "w^(w+1)+w^w" (pw (pw 1 1) (pw w))
#eval tst "w^(w*2)" (pw (.oadd 1 2 0))
#eval tst "w^(w^2)" (pw (pw 2))
#eval tst "w^(w^w)" (pw (pw w))
#eval tst "w^(w^w*w)" (pw (pw (pw 1 1)))
