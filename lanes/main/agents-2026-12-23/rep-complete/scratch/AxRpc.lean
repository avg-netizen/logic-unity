import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcAbs
import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcTwo
import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcDet
import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcMov
import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcIts
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchRpc".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchMrp
#print axioms cl_abs
#print axioms abs_iff
#print axioms abs_hull
#print axioms abs_witness
#print axioms other_facts
#print axioms join_exp
#print axioms det_of_steps
#print axioms emb_len
#print axioms pair_det
#print axioms cut_iff
#print axioms cut_largest
#print axioms two_inter
#print axioms two_hull
#print axioms two_emb
#print axioms two_det
#print axioms two_smaller
#print axioms last_exp
#print axioms om_val
#print axioms cl_named
#print axioms exp_fix
#print axioms named_det
#print axioms mul_det
#print axioms mul_other
#print axioms tri_closed
#print axioms add_undet
#print axioms sq_undet
#print axioms clBy_reach
#print axioms emb_next
#print axioms emb_all
#print axioms emb_infinite
#print axioms mov_small
#print axioms Its.its_copyE
#print axioms Its.its_sameE
#print axioms Its.its_mapsE
#print axioms Its.its_selfE
#print axioms above_conjE
#print axioms above_iffE
#print axioms above_below
#print axioms two_sameE
#print axioms stage_patternsE
