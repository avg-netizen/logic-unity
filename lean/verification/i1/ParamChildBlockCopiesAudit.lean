import LogicUnity.CrossRepo.ParamChildBlockCopies
import LogicUnity.CrossRepo.ParamChildBlockCofinality
import Lean

open LogicUnity.CrossRepo ParamChildBlockCopies ParamChildBlockCofinality

#check root_copies
#check node_copies
#check predecessor_redirect
#check redirected_stable
#check root_M_exact
#check node_M_exact
#check body_replay_root
#check node_body_case
#check node_body_M
#check leaf_child_M
#check pointer_rank_eq_iSup
#check copy_growth
#check copyRank_lt_pointer
#check fixed_iff_eventual
#check epsilon_iff_eventual
#check depth_omega_range_iff
#check leafStep_of_finiteDepthKicks
#check gain_two_depth_omega_of_kicks

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`LogicUnity.CrossRepo.ParamChildBlockCopies,
      `LogicUnity.CrossRepo.ParamChildBlockCofinality] do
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
