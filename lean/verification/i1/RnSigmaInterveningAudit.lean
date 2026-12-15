import LogicUnity.CrossRepo.RnSigmaIntervening
import Lean

/-!
Enforced audit for the five-point counterexample at the sigma boundary.
Every declaration in the implementation module, including private and generated
constants, is audited transitively. Typed examples fix the original valid-code
and unmarked-value contracts and forbid an accidental coverability hypothesis.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo
open Proofs.N61

example : size RnSigmaIntervening.code = 5 := RnSigmaIntervening.code_size

example : pattern 2 RnSigmaIntervening.code := RnSigmaIntervening.code_pattern

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 RnSigmaIntervening.code RnSigmaIntervening.value :=
  RnSigmaIntervening.value_spec hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ f : Fin 5 → Ord, RnSigmaIntervening.Realizes rows f ∧
      f 4 = RnSigmaIntervening.value :=
  RnSigmaIntervening.value_attained hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 5 → Ord} (hf : RnSigmaIntervening.Realizes rows f) :
    RnSigmaIntervening.value ≤ f 4 := RnSigmaIntervening.value_le hR hf

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    RnLimitIterationCode.iterationSup < RnSigmaIntervening.value :=
  RnSigmaIntervening.iterationSup_lt_value hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    RnSigmaIntervening.value < RnCrossBlockCode.value 2 0 :=
  RnSigmaIntervening.value_lt_chain_value hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ IsLeast {v : Ord | RnLimitIterationCode.iterationSup < v ∧
      ∃ c, pattern 2 c ∧ valueIs rows 2 c v} (RnCrossBlockCode.value 2 0) :=
  RnSigmaIntervening.chain_value_not_least hR

#print axioms RnSigmaIntervening.code_pattern
#print axioms RnSigmaIntervening.value_spec
#print axioms RnSigmaIntervening.sibling_source_le
#print axioms RnSigmaIntervening.iterationSup_lt_value
#print axioms RnSigmaIntervening.value_lt_chain_value
#print axioms RnSigmaIntervening.intervening_value
#print axioms RnSigmaIntervening.chain_value_not_least

#eval RnSigmaIntervening.code

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mod := `LogicUnity.CrossRepo.RnSigmaIntervening
  let some idx := env.getModuleIdx? mod | throwError "Missing import {mod}"
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for info in env.header.moduleData[idx.toNat]!.constants do
    let name := info.name
    count := count + 1
    if let .thmInfo _ := info then thms := thms + 1
    if let .axiomInfo _ := info then
      throwError "Axiom declaration in implementation: {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
  unless thms ≥ 16 do throwError "Missing implementation theorems: found {thms}"
  logInfo m!"RnSigmaIntervening audit passed: {count} declarations, {thms} theorems; 8 typed interfaces; allowed axioms propext, Classical.choice, Quot.sound"
