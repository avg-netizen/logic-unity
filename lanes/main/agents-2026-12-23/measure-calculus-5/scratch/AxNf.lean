import MainMeasNfEx
import MainBenchExpLang
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "MainMeasNf".isPrefixOf m || "MainBenchExp".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasNf
#print axioms decomp_passes
#print axioms decomp_common
#print axioms decompN_four
#print axioms decompN_not_recover
#print axioms decompN_lang
#print axioms decomp_not_lang
#print axioms grd_sol
#print axioms vals_grd
#print axioms cand_right
#print axioms direct_iff
#print axioms direct_none
#print axioms direct_leastOf
#print axioms cmpD_iff
#print axioms fullB_iff
#print axioms direct_fin
#print axioms seeds_bound
#print axioms finite_bound
#print axioms finite_sharp
#print axioms npat_least
#print axioms npat_iff
#print axioms nform_iff
#print axioms directTest_eq
#print axioms directTest_primrec
#print axioms direct_tests
