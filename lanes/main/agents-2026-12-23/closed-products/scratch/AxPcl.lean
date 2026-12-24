import LogicUnity.CrossRepo.RoadCrossRootMainBenchPclSub
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainMeasPcl".isPrefixOf m || "LogicUnity.CrossRepo.RoadCrossRootMainBenchPcl".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasPcl
#print axioms pcl_rep
#print axioms pcl_passes
#print axioms pcl_common
#print axioms pcl_lang
#print axioms pcl_few
#print axioms pcl_types
#print axioms pcl_not_types
#print axioms pcl_not_omit
#print axioms pcl_lies
#print axioms pcl_sub
#print axioms pcl_hull_differs
#print axioms pcl_const
#print axioms pcl_const_iff
#print axioms pcl_rigid
#print axioms pcl_free
#print axioms pcl_all
#print axioms pcl_test
#print axioms LogicUnity.CrossRepo.MainMeasPcl.cl_iff
#print axioms exists_hull
#print axioms hull_least
#print axioms omega_in
#print axioms no_omega_omega
#print axioms tsx_G
#print axioms read
#print axioms cop_char
#print axioms copy_closed
#print axioms exists_pat
#print axioms LogicUnity.CrossRepo.MainMeasPcl.cp_ext
#print axioms LogicUnity.CrossRepo.MainMeasPcl.iso_iff
#print axioms least_copy
#print axioms LogicUnity.CrossRepo.MainMeasPcl.cp_primrec
#print axioms pat_primrec
