import LogicUnity.CrossRepo.RoadCrossRootWqoFwalk
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.DotCrossRootGapScalar LogicUnity.CrossRepo.DotCrossRootGapEmit
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
def sh (P : Pat) : String := String.join (P.map fun r => "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ (if r.2=0 then "" else s!"/{r.2}"))
def cs (P : Pat) : String := match Raw.case P with | .M => "M" | .limit => "L" | .successor => "S" | .del => "D" | .zero => "Z"
/-- greedy: descend from P to Q: shortest prefix cuts and calls, keep above target: DFS by candidate cut lengths and call index -/
partial def dfs (goal : Pat) (d : Nat) (P : Pat) (acc : List (Nat×Nat)) : Option (List (Nat×Nat)) :=
  if goal.isPrefixOf P then some acc.reverse else
  if d = 0 then none else
    (List.range (P.length+1)).findSome? fun k => if k < 7 then none else
      (if Raw.case (P.take k) == .limit then [0,1] else [0]).findSome? fun i =>
      match rawStep (P.take k) i with
      | some Q => if Q.length ≤ 24 && Q ≠ P then dfs goal (d-1) Q ((k,i)::acc) else none
      | none => none
def Z1 : Pat := rootZero ++ [back 5 7]
def Z2 : Pat := Z1 ++ [BOGainMultiplication.stub (slot Z1), back (slot Z1) (slot Z1+1), back (slot Z1) (slot Z1+2)]
def tgt (Z : Pat) := stem ++ closeAt Z (feedTwo (slot Z))
def W1 : Pat := closeAt Z1 (feedTwo (slot Z1))
def T1 : Pat := factorRows.take 4
#eval sh (tgt W1)
#eval IO.println (repr (dfs (tgt W1) 9 (stem++factorRows) []))
#eval sh (tgt T1)
#eval IO.println (repr (dfs (tgt T1) 7 (stem++factorRows) []))
