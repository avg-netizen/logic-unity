import LogicUnity.CrossRepo.EffectiveZetaSignedExample
import Lean

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
#check semantic_lt_and_eq
#check strict_epsilon_below_top
#check represent_below_top
#check eventual_signed_diagram
#check inWindow_spec
#check chartBirth_exact
#check above_fixed_depth_supplier
#check direct_window_runtime

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon", "LogicUnity.CrossRepo.EffectiveZetaSigned", "LogicUnity.CrossRepo.EffectiveZetaSignedExample"]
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
    logInfo m!"I1_ZETA_SUPPLIER_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete zeta supplier audit"
  logInfo m!"I1_ZETA_SUPPLIER_CHECKED {modules.size} {declarations.length} {theorems}"
