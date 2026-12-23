import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinEx
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinConst
import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinName
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainMeasFin".isPrefixOf m || "LogicUnity.CrossRepo.RoadCrossRootMainBenchFin".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasFin
#print axioms fin_passes
#print axioms fin_lang
#print axioms fin_common
#print axioms collapse
#print axioms min_places
#print axioms least_tr
#print axioms marks_small
#print axioms prog_right
#print axioms mark_iff
#print axioms next_iff
#print axioms tim_value
#print axioms next_needed
#print axioms tim_needed
#print axioms open_next
#print axioms opn_cond
#print axioms fin_const
#print axioms Near.block
#print axioms mulDecided
#print axioms times_mul
#print axioms uniform
#print axioms times_named
#print axioms times_point
#print axioms evx_lt_iff
#print axioms tmul_fn
#print axioms pw_fn
#print axioms seed_mul
#print axioms gen_eq
