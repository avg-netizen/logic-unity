import LogicUnity.CrossRepo.RoadCrossRootMainBenchPrdConst
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdEx
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainMeasPrd".isPrefixOf m || "LogicUnity.CrossRepo.RoadCrossRootMainBenchPrd".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasPrd
#print axioms prd_passes
#print axioms prd_lang
#print axioms prd_common
#print axioms prd_test
#print axioms prd_uniform
#print axioms prd_occ
#print axioms prd_recover
#print axioms lt'_right
#print axioms cmpx_iff
#print axioms cmpx_primrec
#print axioms addx_iff
#print axioms mulx_iff
#print axioms addx_primrec
#print axioms mulx_primrec
#print axioms ptx_onto
#print axioms letter_iff
#print axioms indA_iff
#print axioms indM_iff
#print axioms let_cl
#print axioms pw_val
#print axioms cc_mj
#print axioms exists_min
#print axioms min_kv
#print axioms to_tr
#print axioms of_tr
#print axioms tr_full
#print axioms wrd_val
#print axioms tst_tr
#print axioms cop_iff
#print axioms occ_tr
#print axioms least_tr
#print axioms good_primrec
#print axioms tr_primrec
#print axioms nmT_primrec
#print axioms copy_ren
#print axioms rigid
#print axioms four_iff
#print axioms add_needed
#print axioms mul_needed
#print axioms closed_needed
#print axioms power_needed
#print axioms kp_copy
#print axioms Ch_mul
#print axioms Ch_strict
#print axioms min_ok
#print axioms min_fails
#print axioms omega_needed
#print axioms prd_const
#print axioms prd_const_iff
#print axioms prd_free
#print axioms prd_need
#print axioms prd_few
