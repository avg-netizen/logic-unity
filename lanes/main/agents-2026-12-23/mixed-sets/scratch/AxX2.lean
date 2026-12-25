import RoadMixedSetBeg
open Lean Elab Command LogicUnity.CrossRepo.MainBench
/-- One walk for all declarations of the four modules: their number and the union of their axioms. -/
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut st : CollectAxioms.State := {}
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    if "RoadMixedSet".isPrefixOf ((env.header.moduleNames[i.toNat]!).components.getLast!.toString) then
      n := n + 1
      st := ((CollectAxioms.collect c).run env |>.run st).2
  logInfo m!"declarations {n}, axioms of all of them {st.axioms}"
#print axioms Dse.link
#print axioms Dse.mixedSetB_iff
#print axioms Dse.outside
#print axioms Dse.fit_sub
#print axioms Dse.fit_rank
#print axioms Dse.fit_chart
#print axioms Dse.far_sub
#print axioms Dse.no_local
#eval (Dse.M [0,1,2]).drop 45
#eval (Dse.M [0,1,1]).drop 45
#eval (Dse.M [0,1,1,2]).drop 45
#eval Dse.mixedSetB [0,1,2,4]
