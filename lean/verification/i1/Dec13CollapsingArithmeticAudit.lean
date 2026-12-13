import LogicUnity.CrossRepo.StepwiseCollapsingArithmetic
import LogicUnity.CrossRepo.RawRankCutCertificates
import Lean

open LogicUnity.CrossRepo
open StepwiseCollapsingSyntax
open RawRankCutCertificates
#check cmp_sound
#check Code.valid_iff_good
#check Code.plus_kernel
#check core_eventual
#check literal_rank_spectrum
#check bo_rank_from_squeeze

-- Check the named codes and genuine higher-index support, by reduction.
example : longCode.valid = true := by decide
example : howardCode.valid = true := by decide
example : longCode.cmp howardCode = .lt := by simp [longCode,howardCode,Code.tower,List.range_succ,Code.theta,Code.cmp,Code.visible,Nat.compare_eq_lt.mpr (by decide : (1 : ℕ) < 2),Nat.compare_eq_lt.mpr (by decide : (2 : ℕ) < 3)]
example : howardCode.cmp (Code.tower 3) = .lt := by simp [howardCode,Code.tower,List.range_succ,Code.theta,Code.cmp,Code.visible,Nat.compare_eq_lt.mpr (by decide : (1 : ℕ) < 2),Nat.compare_eq_lt.mpr (by decide : (2 : ℕ) < 3)]
example : (Code.theta 0 (Code.theta 2 .zero)).valid = false := by decide
example : (Code.theta 0 .zero).plus howardCode = howardCode := by simp [howardCode,Code.tower,List.range_succ,Code.theta,Code.plus,Code.cmp,Code.visible,Nat.compare_eq_lt.mpr (by decide : (1 : ℕ) < 2),Nat.compare_eq_lt.mpr (by decide : (2 : ℕ) < 3)]

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.StepwiseCollapsingSyntax",
    "LogicUnity.CrossRepo.StepwiseCollapsingSemantics",
    "LogicUnity.CrossRepo.StepwiseCollapsingArithmetic",
    "LogicUnity.CrossRepo.RawRankCutCertificates"]
  let owned := fun n : Name => wanted.contains n.toString
  let modules := env.header.moduleNames.filter owned
  let declarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  for (name, info) in declarations do
    if let .thmInfo _ := info then theorems := theorems+1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
    logInfo m!"I1_COLLAPSING_ARITHMETIC_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete collapsing arithmetic and literal rank-cut audit"
  logInfo m!"I1_COLLAPSING_ARITHMETIC_CHECKED {modules.size} {declarations.length} {theorems}"
