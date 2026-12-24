import LogicUnity.CrossRepo.RoadMixedCostCompare
import LogicUnity.CrossRepo.RoadMixedCostShare
import LogicUnity.CrossRepo.RoadMixedCostParse
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "LogicUnity.CrossRepo.RoadMixedCost".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.RoadMixedCost
#print axioms rows_len
#print axioms canonical_tape
#print axioms canonical_shortest
#print axioms rewrite_len
#print axioms rewrite_len_eps
#print axioms src_size
#print axioms expr_size
#print axioms form_size
#print axioms calls_cmp
#print axioms calls_tidy
#print axioms script_size
#print axioms fam_legal
#print axioms fam_rows
#print axioms read_subs
#print axioms read_val
#print axioms segs_len
#print axioms move_local
#print axioms descend_local
#check @canonical_tape
#check @canonical_shortest
#check @rewrite_len_eps
#check @src_size
#check @expr_size
#check @calls_cmp
#check @calls_tidy
#check @script_size
#check @read_subs
#check @read_val
#check @move_local
/-- the theorems speak about something: a tape that is accepted, and one that becomes shorter -/
example : (LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.rewriteTape (LogicUnity.CrossRepo.BOPath.Above.Product.epsStep 5) (LogicUnity.CrossRepo.BOPath.Above.Product.epsStep 5)
    (LogicUnity.CrossRepo.PointerCover.Stack.Mixed.tape LogicUnity.CrossRepo.BOPath.Above.Product.epsStep .seed)).isSome = true := by decide
open LogicUnity.CrossRepo.PointerCover.Stack in
#eval let p : Mixed := .move .seed (.move (.move .seed .seed 0 Fin.elim0 []) .seed 0 Fin.elim0 []) 0 Fin.elim0 []
  let T := LogicUnity.CrossRepo.BOPath.Above.Product.epsStep
  ((p.tape T).length, ((Mixed.Normal.canonical p).tape T).length, (Mixed.Normal.rewriteTape (T 5) (T 5) (p.tape T)).map List.length)
