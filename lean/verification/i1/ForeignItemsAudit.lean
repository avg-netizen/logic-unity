import LogicUnity.CrossRepo.ForeignItemsRank
import LogicUnity.CrossRepo.ForeignItemValue
import LogicUnity.CrossRepo.ForeignSecondCopy
import LogicUnity.CrossRepo.ForeignItemsCalibration
import Lean

/-! Exhaustive axiom audit of the extended Items compiler and its literal calibration.
Every declaration imported from each new module is traversed, including private
helpers and generated declarations. Compilation fails for any axiom outside the
three standard Lean axioms used by the project. -/

open LogicUnity.CrossRepo

#check ForeignItemAtom.runs
#check ForeignItemAtom.stable
#check ForeignItemValue.atom_approaches
#check ForeignItemValue.supB_nextRange
#check ForeignItemValue.supB_svo
#check ForeignItems.Term.ofOld_width
#check ForeignItems.Term.word_ofOld
#check ForeignItems.Cursor.read_ofOld
#check ForeignItems.Term.ofOld_eval
#check ForeignItems.Term.classify
#check ForeignItems.Term.Move.decreases
#check ForeignItems.Owner.source_map
#check ForeignItems.Owner.Request.raw
#check ForeignItems.Term.stable
#check ForeignItems.Term.Move.raw
#check ForeignItems.Term.Move.agree
#check ForeignItems.Term.Lim.raw
#check ForeignItems.Term.Lim.converges
#check ForeignItems.rank_append
#check ForeignItems.Term.rank
#check ForeignItems.Term.rank_iff

#check ForeignSecondCopy.opening
#check ForeignSecondCopy.limit_E
#check ForeignSecondCopy.limit_below_compact
#check ForeignItemsCalibration.contextual_rank
#check ForeignItemsCalibration.limit_rank
#check ForeignItemsCalibration.second_copy_lower
#check ForeignItemsCalibration.pointer_lower
#check ForeignItemsCalibration.depth_omega_one_lt_gain_two
#check ForeignItemsCalibration.first_child_depth_omega_one
#check ForeignItemsCalibration.square_lt_depth_omega_one
#check ForeignItemsCalibration.depth_omega_one_lt_long

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut totalCount : Nat := 0
  let mut totalThms : Nat := 0
  for mod in [`LogicUnity.CrossRepo.ForeignItemAtom,
      `LogicUnity.CrossRepo.ForeignItemValue,
      `LogicUnity.CrossRepo.ForeignItemsSyntax,
      `LogicUnity.CrossRepo.ForeignItemsValue,
      `LogicUnity.CrossRepo.ForeignItemsEncoding,
      `LogicUnity.CrossRepo.ForeignItemsCapture,
      `LogicUnity.CrossRepo.ForeignItemsStability,
      `LogicUnity.CrossRepo.ForeignItemsMoves,
      `LogicUnity.CrossRepo.ForeignItemsLimits,
      `LogicUnity.CrossRepo.ForeignItemsRank,
      `LogicUnity.CrossRepo.ForeignSecondCopy,
      `LogicUnity.CrossRepo.ForeignItemsCalibration] do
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
    totalCount := totalCount+count
    totalThms := totalThms+thms
    logInfo m!"Checked {mod} ({count} declarations, {thms} theorems)"
  logInfo m!"Total: {totalCount} declarations, {totalThms} theorems; standard axioms only"
