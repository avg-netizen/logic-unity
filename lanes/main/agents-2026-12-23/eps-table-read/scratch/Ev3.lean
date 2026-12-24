import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootEpsNext
import LogicUnity.CrossRepo.RoadCrossRootEpsLowNames
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo.BOPath.Above.Product (epsStep factorRows)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (tabS nameCl)
def tb := aboveCoreTab epsStep
def nextU := LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.nextU
def st : Pat := LogicUnity.CrossRepo.BOPath.Above.Product.stem
def code (cs : List ℕ) : ℕ := Encodable.encode cs
def feedC (b k : ℕ) := 4*Nat.pair b k
def emitC (b : ℕ) (d : Digits) := 4*Nat.pair b (Encodable.encode d)+1
def readC (p b k : ℕ) := 4*Nat.pair p (Nat.pair b k)+2
def moveC (b k : ℕ) := 4*Nat.pair b k+3
def progs : List (String × List ℕ) := [("C",[]),("emit 1",[emitC 0 [([],1)]]),("emit 2",[emitC 0 [([],2)]]),("feed 1",[feedC 0 1]),("feed 1, emit 1",[feedC 0 1,emitC 0 [([],1)]]),("feed 2",[feedC 0 2]),("reader",[readC 0 0 1]),("move",[moveC 0 1]),("move,emit",[moveC 0 1,emitC 0 [([],1)]]),("move 2",[moveC 0 2])]
def acc (cs : List ℕ) : Option ℕ := (List.range 80).find? fun f => tb (Nat.pair f (code cs)) != rootZero
def ent (cs : List ℕ) : Option (ℕ × Pat) := (acc cs).map fun f => (Nat.pair f (code cs),tb (Nat.pair f (code cs)))
def firstN (g : ℕ → Option CutAddr) (n : ℕ) : Option CutAddr := (List.range n).firstM g
def nm1 (U : Pat) := firstN (fun f => endpointE epsStep f (st++U)) 80
def nm2 (U : Pat) := firstN (fun f => nameCl tabS f (st++U)) 80
def es : List (String × Option (ℕ × Pat)) := progs.map fun (s,cs) => (s,ent cs)
#eval es.map fun (s,e) => (s,e.map fun (p : ℕ × Pat) => (p.1,p.2.length))
-- the entries in this order: rising?
def cm (U V : Pat) : String := match nm1 U,nm1 V with | some i,some j => s!"{repr (cmpE epsStep i j)}" | _,_ => "none"
#eval (es.zip es.tail).map fun (a,b) => match a.2,b.2 with | some x,some y => (a.1,b.1,cm x.2 y.2) | _,_ => (a.1,b.1,"-")
#eval (ent [emitC 0 [([],1)]]).map fun e => e.2 == nextU
-- the ε-jump of an entry against the next listed one
#eval es.map fun (s,e) => (s,e.map fun (p : ℕ × Pat) => (nm1 (Product.advance p.2)).isSome)

