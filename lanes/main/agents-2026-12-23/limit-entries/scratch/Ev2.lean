import LogicUnity.CrossRepo.RoadCrossRootLimitEntriesNames
namespace LogicUnity.CrossRepo.BOGainMultiplication
end LogicUnity.CrossRepo.BOGainMultiplication
namespace BOGainMultiplication
end BOGainMultiplication
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA.Raw LogicUnity.TrackA
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath
open LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach BOGainMultiplication LogicUnity.CrossRepo.BOGainMultiplication LogicUnity.CrossRepo.BOPath.Successor
set_option linter.all false
def tst (P : Pat) : String := match Entry.inJT 14 P with | some true => "in" | some false => "OUT" | none => "?"
def cs (P : Pat) : String := match Raw.case P with | .successor => "succ" | .limit => "limit" | .M => "M" | _ => "other"
def cap (T : ℕ → Pat) (j : ℕ) : Pat := T j ++ [nodeRow j (j+(T j).length)]
def two (T T' : ℕ → Pat) (j : ℕ) : Pat := T j ++ T' (j+(T j).length)
def self1 (j : ℕ) : Pat := [stub j]
def blk (V : Pat) (p : ℕ) (j : ℕ) : Pat := (layer p (List.replicate (j-4) ([],0)) V).drop (j-4)
def words : List (String × (ℕ → Pat)) := [("self",self1),("eps",epsStep),("cap eps",cap epsStep),("cap cap eps",cap (cap epsStep)),("eps self",two epsStep self1),("self eps",two self1 epsStep),("eps eps",two epsStep epsStep),
  ("cap(eps self)",cap (two epsStep self1)),("cap eps;eps",two (cap epsStep) epsStep),("mul w",blk [nodeRow 3 4] 0),("pow w",blk [nodeRow 3 4] 1),("mul eps0",blk (advance [nodeRow 3 4]) 0),("pow eps0",blk (advance [nodeRow 3 4]) 1),("mul C",blk Count.coreU 0),("pow C",blk Count.coreU 1)]
def tops : List (String × Pat) := [("w",[nodeRow 3 4]),("cube",Count.cubeU),("C",Count.coreU)]
def main' : IO Unit := do
  for (n,U) in tops do
    for (w,T) in words do
      let P := stem ++ closeAt U (T (slot U))
      let c := (List.range 2).map fun m => match rawStep P m with | some Q => s!"{Q.length}:{tst Q}" | none => "-"
      IO.println s!"{n} | {w} | plain {tst (stem++U++T (slot U))} | closed {P.length} {cs P} {tst P} | calls {c}"
#eval main'
