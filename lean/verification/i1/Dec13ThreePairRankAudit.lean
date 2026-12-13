import LogicUnity.Lanes.AstraA7.OrbitThreePairRank
import Lean
open LogicUnity.CrossRepo
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
#check Anchored.allows_portable
#check Anchored.donor_rules
#check Anchored.portable_nine_literal
#check Anchored.portable_ten_literal
#check Anchored.donor_wide_allows
#check Anchored.stripe_ranked_of_valid_stable
#check Anchored.three_pairs_ranked

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitPortableRead",
    "LogicUnity.Lanes.AstraA7.OrbitPortableCompletion",
    "LogicUnity.Lanes.AstraA7.OrbitPortableNine",
    "LogicUnity.Lanes.AstraA7.OrbitDonorWorld",
    "LogicUnity.Lanes.AstraA7.OrbitPortableTen",
    "LogicUnity.Lanes.AstraA7.OrbitThreePairOpening",
    "LogicUnity.Lanes.AstraA7.OrbitThreePairRank"]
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
    logInfo m!"I1_THREE_PAIR_RANK_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete three-pair rank audit"
  logInfo m!"I1_THREE_PAIR_RANK_CHECKED {modules.size} {declarations.length} {theorems}"
