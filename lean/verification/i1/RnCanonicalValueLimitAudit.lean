import LogicUnity.CrossRepo.RnCanonicalValueLimit
import Lean

open OriginalProblems.Patterns Proofs.N61 LogicUnity.CrossRepo
open RnCanonicalValueLimit

example (v : canonicalRange 2) :
    v.val < RnLimitIterationCode.iterationSup ↔ ∃ k, v.val < (B k).val :=
  below_iterationSup_iff v

example : pattern 2 RnSigmaIntervening.code ∧
    RnLimitIterationCode.iterationSup < canonicalValue 2 RnSigmaIntervening.code ∧
    canonicalValue 2 RnSigmaIntervening.code < RnCrossBlockCode.value 2 0 :=
  canonical_intervening

example : ∃ v : canonicalRange 2,
    IsLeast {w : canonicalRange 2 | RnLimitIterationCode.iterationSup < w.val} v ∧
    v.val ≤ RnSigmaIntervening.value ∧
    valueIndex v = (⨆ k, valueIndex (B k)) ∧
    valueIndex v = (⨆ m : ℕ, valueIndex (B (2^(m+1)-1))) :=
  canonical_limit_boundary

#print axioms RnCanonicalValueLimit.valueIndex_least_above_iSup
#print axioms RnCanonicalValueLimit.iterationSup_not_mem
#print axioms RnCanonicalValueLimit.below_iterationSup_iff
#print axioms RnCanonicalValueLimit.E_index_iSup
#print axioms RnCanonicalValueLimit.canonical_intervening
#print axioms RnCanonicalValueLimit.canonical_limit_boundary

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mod := `LogicUnity.CrossRepo.RnCanonicalValueLimit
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
  logInfo m!"Checked {mod}: {count} declarations, {theorems} theorems; 3 typed contracts"
