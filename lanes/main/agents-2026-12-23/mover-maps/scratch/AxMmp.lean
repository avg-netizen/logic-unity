import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpMap
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpProg
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpIter
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchMmp".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchMrp
#print axioms act_least
#print axioms scales_act
#print axioms exists_replace
#print axioms from_least
#print axioms words_known
#print axioms words_order
#print axioms comp_has
#print axioms app_fixed
#print axioms scales_reflect
#print axioms goodM_primrec
#print axioms mmp_expand
#print axioms mmp_passes
#print axioms mmp_few
#print axioms mmp_lies
#print axioms mmp_common
#print axioms mmp_not_types
#print axioms mmp_rep
#print axioms mmp_part
#print axioms nam_recover
#print axioms nam_not_agree
#print axioms nam_not_passes
#print axioms ext_high
#print axioms parts_all
#print axioms prog_computable
#print axioms prog_valid
#print axioms min_program
#print axioms goes_iff
#print axioms iter_copy
#print axioms iter_maps
#print axioms not_scales
#print axioms stage_scales
#print axioms stage_copy
#print axioms stage_movers
#print axioms stage_points
