import LogicUnity.CrossRepo.RnHardWallSigma
import LogicUnity.CrossRepo.RnRevLexCodes
import Lean

open LogicUnity.CrossRepo

#check RnHardWall.hardWall_of_valueIs
#check RnHardWall.not_valueIs_of_limit_hardWalls
#check RnHardWall.not_valueIs_iSup_of_strictMono
#check RnHardWallSigma.iterationSup_not_valueIs
#check RnHardWallSigma.iterationSup_isLimitOfHardWalls
#check RnHardWallSigma.no_E_continuous_value
#check RnRevLexCodes.blockPat_isLeast_pure
#check RnRevLexCodes.A2_isLeast_pure
#check RnRevLexCodes.forkPat_isLeast_pure

#print axioms RnHardWall.hardWall_of_valueIs
#print axioms RnHardWall.not_valueIs_of_limit_hardWalls
#print axioms RnHardWall.not_valueIs_iSup_of_strictMono
#print axioms RnHardWallSigma.iterationSup_not_valueIs
#print axioms RnHardWallSigma.iterationSup_isLimitOfHardWalls
#print axioms RnHardWallSigma.no_E_continuous_value
#print axioms RnRevLexCodes.blockPat_isLeast_pure
#print axioms RnRevLexCodes.A2_isLeast_pure
#print axioms RnRevLexCodes.forkPat_isLeast_pure

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`LogicUnity.CrossRepo.RnHardWall,
      `LogicUnity.CrossRepo.RnHardWallSigma,
      `LogicUnity.CrossRepo.RnRevLexCodes] do
    let some idx := env.getModuleIdx? mod | throwError "Missing import {mod}"
    let mut count : Nat := 0
    let mut theorems : Nat := 0
    for info in env.header.moduleData[idx.toNat]!.constants do
      count := count + 1
      if let .thmInfo _ := info then theorems := theorems + 1
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {info.name}"
    unless theorems > 0 do throwError "No theorem declarations in {mod}"
    logInfo m!"Checked {mod}: {count} declarations, {theorems} theorems"
