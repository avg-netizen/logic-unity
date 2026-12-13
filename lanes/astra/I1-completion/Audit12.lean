import LogicUnity.Lanes.AstraA7.OrbitOutside
import Lean

namespace I1CompletionRun12
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA7

def tapeTwo : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([2,3,5,6],1)]

theorem literal : tapeTwo = Stages.startTape 2 := rfl

theorem tapeTwo_has_rank : ∃ α, HasRankRaw tapeTwo α :=
  LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.two_ranked

#print axioms literal
#print axioms tapeTwo_has_rank
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Tail.after
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Tail.comp
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Tail.shift
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Tail.add
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.read
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.free_above
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.levels_usable
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Usable.push
end I1CompletionRun12

/- Ownership filter adapted from lean/verification/i1/LaneAxiomAudit.lean. -/
open Lean in
run_cmd do
  let env ← getEnv
  let owned := fun n : Name => n.toString.startsWith "LogicUnity.Lanes.AstraA7.Orbit"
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
  unless modules.size == 36 && theorems >= 199 do
    throwError "Unexpected module or theorem count"
  logInfo m!"Run 12 checked {modules.size} modules, {declarations.size} declarations, {theorems} theorems, {privateHelpers} private helpers"
