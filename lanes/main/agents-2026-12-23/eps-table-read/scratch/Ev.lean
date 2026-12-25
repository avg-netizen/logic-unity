import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootEpsNext
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo.BOPath.Above.Product (epsStep factorRows)
open LogicUnity.CrossRepo.PointerCover.Stack (stem)
def tb := aboveCoreTab epsStep
-- which of the first places hold something else than the filler
#eval (List.range 400).filter fun k => tb k != rootZero
#eval ((List.range 400).map tb).eraseDups.map List.length
#eval ((List.range 400).filter fun k => tb k == factorRows).take 6
-- hand-made lists of steps: smallest budget that is accepted, rows, own place in the table
def ds (l : List (Pat × ℕ)) : Digits := l
def code (cs : List ℕ) : ℕ := Encodable.encode cs
def place (f : ℕ) (cs : List ℕ) : ℕ := Nat.pair f (code cs)
def feedC (b k : ℕ) := 4*Nat.pair b k
def emitC (b : ℕ) (d : Digits) := 4*Nat.pair b (Encodable.encode d)+1
def readC (p b k : ℕ) := 4*Nat.pair p (Nat.pair b k)+2
def moveC (b k : ℕ) := 4*Nat.pair b k+3
def progs : List (String × List ℕ) := [("C",[]),("emit 1",[emitC 1 [([],1)]]),("emit 2",[emitC 1 [([],2)]]),("feed 1",[feedC 1 1]),("feed 2",[feedC 1 2]),("reader",[readC 0 1 1]),("move",[moveC 1 1]),("move,emit",[moveC 1 1,emitC 1 [([],1)]])]
def acc (cs : List ℕ) : Option ℕ := (List.range 60).find? fun f => tb (place f cs) != rootZero
#eval progs.map fun (s,cs) => (s,acc cs)
