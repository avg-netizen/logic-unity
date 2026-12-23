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


def sg (U X : Pat) : Pat := U ++ seg X (slot U)
def U1 := sg rootZero rootZero
def wwB : Pat := [nodeRow 3 4,nodeRow 4 5]
def ini (X : Pat) : Pat := X ++ [nodeRow 3 (slot X)]
def sgs (U X : Pat) : Nat → Pat | 0 => U | k+1 => sg (sgs U X k) X
def fin : Nat → Pat | 0 => atomRows | k+1 => ini (fin k)
def show1 (nm : String) (T : Pat) (f : Nat → List (String × Pat)) : IO Unit := do
  IO.println s!"{nm}: {T.length+3} rows, chain {LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.inChain (stem++T)}  {sh T}"
  for n in [0,1] do
    let some Q := callN (stem++T) n | IO.println "no call"
    IO.println s!"  call {n}: {Q.length} rows; {(f n).map fun (s,L) => s ++ ": " ++ cmpT' Q (stem++L)}"
def NN (n : Nat) := 2^(n+1)
def F1 : Pat := freeB rootZero 1
def F2 : Pat := freeB rootZero 2
def G1 : Pat := freeB baseOne 1
#eval show1 "e_(e0)" F1 fun n => [("law e_(e0[n])",(tapeO (Nat.rec (1:ONote) (fun _ o => pw o) (NN n+1))).drop 3)]
#eval show1 "e_(e0+1)" (sg F1 atomRows) fun n => []
#eval show1 "e_(e0+w)" (sg F1 (fin 1)) fun n => [("law e_(e0+N)",sgs F1 atomRows (NN n))]
#eval show1 "e_(e0+w^w)" (sg F1 wwB) fun n => [("law e_(e0+w^(N-1))",sg F1 (fin (NN n-1))),("e_(x[n])",sg F1 (fin (NN n)))]
#eval show1 "e_(e0*w)" (sg F1 (ini rootZero)) fun n => [("law e_(e0*(N+1))",sgs F1 rootZero (NN n)),("e_(x[n])",sgs F1 rootZero (NN n-1))]
#eval show1 "e_(e0*w+w^w)" (sg (sg F1 (ini rootZero)) wwB) fun n => [("law e_(e0*w+w^(N-1))",sg (sg F1 (ini rootZero)) (fin (NN n-1))),("e_(x[n])",sg (sg F1 (ini rootZero)) (fin (NN n)))]
#eval show1 "e_(e0*w^2)" (sg F1 (ini (ini rootZero))) fun n => [("law e_(e0*w*N)",sgs F1 (ini rootZero) (NN n))]
#eval show1 "e_(t*w), t=e_(e0)" (sg F2 (ini F1)) fun n => [("law e_(t*(N+1))",sgs F2 F1 (NN n)),("e_(x[n])",sgs F2 F1 (NN n-1))]
#eval show1 "e_(z0+w)" (sg baseOne (fin 1)) fun n => [("law e_(z0+N)",sgs baseOne atomRows (NN n))]
#eval show1 "e_(z0+w^w)" (sg baseOne wwB) fun n => [("law e_(z0+w^(N-1))",sg baseOne (fin (NN n-1))),("e_(x[n])",sg baseOne (fin (NN n)))]
#eval show1 "e_(z0*w)" (sg G1 (ini baseOne)) fun n => [("law e_(z0*(N+2))",sgs G1 baseOne (NN n)),("e_(x[n])",sgs G1 baseOne (NN n-2))]
