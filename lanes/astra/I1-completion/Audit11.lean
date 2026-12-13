import LogicUnity.Lanes.AstraA7.ParamCross
import Lean

/- The target pinned outside the proof namespace. -/
example : LogicUnity.CrossRepo.RawMacroLeaves.Ranked LogicUnity.Lanes.AstraA.Named.bo :=
  LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.bo_ranked

#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.bo_ranked

/- Ownership filter adapted from lean/verification/i1/LaneAxiomAudit.lean. -/
open Lean in
run_cmd do
  let env ← getEnv
  let owned := fun n : Name => n.toString.startsWith "LogicUnity.Lanes.AstraA7.Param"
  let modules := env.header.moduleNames.filter owned
  let declarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let declarations := declarations.toArray.qsort fun a b => Name.lt a.1 b.1
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut privateHelpers : Nat := 0
  for (name, info) in declarations do
    if let .thmInfo _ := info then theorems := theorems + 1
    if name.toString.startsWith "_private." then
      privateHelpers := privateHelpers + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
  unless modules.size == 16 && theorems >= 77 do
    throwError "Unexpected module or theorem count"
  logInfo m!"Run 11 checked {modules.size} modules, {declarations.size} declarations, {theorems} theorems, {privateHelpers} private helpers"
