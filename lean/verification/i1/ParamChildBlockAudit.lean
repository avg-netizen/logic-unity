import LogicUnity.CrossRepo.BOTransferCeilings
import Lean

open LogicUnity.CrossRepo ParamChildBlock BOTransferCeilings

#check leaf_expansion
#check rank_append_normal
#check gain_two_normal
#check gain_two_square
#check beats_bridge
#check first_child_square
#check multiplier_ceiling
#check square_lt_long
#check common_ceiling
#check bounded_depth_ceiling
#check must_skip

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`LogicUnity.CrossRepo.ParamChildBlock, `LogicUnity.CrossRepo.BOTransferCeilings] do
    let mut count : Nat := 0
    let mut thms : Nat := 0
    let some idx := env.getModuleIdx? mod | throwError "Missing import {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      let name := info.name
      count := count + 1
      if let .thmInfo _ := info then thms := thms+1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {name}"
    unless thms > 0 do throwError "No theorems found in {mod}"
    logInfo m!"Checked {mod} ({count} declarations, {thms} theorems)"
