import LogicUnity.CrossRepo.RawFourPairRank
import Lean
open LogicUnity.CrossRepo
#check RawFourPairRank.four_pairs_ranked
#check RawFourPairRank.four_stripes_ranked
#check RawFourPairRootedRelay.red_at_outer_frame
#print axioms RawFourPairRank.four_pairs_ranked

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitRootMark",
    "LogicUnity.Lanes.AstraA7.OrbitRootedNine",
    "LogicUnity.Lanes.AstraA7.OrbitRootedRibbon",
    "LogicUnity.Lanes.AstraA7.OrbitRootedEleven",
    "LogicUnity.Lanes.AstraA7.OrbitRootedGrowth",
    "LogicUnity.Lanes.AstraA7.OrbitRootedFourFrames",
    "LogicUnity.CrossRepo.RawFourPairRootedRelay",
    "LogicUnity.CrossRepo.RawFourPairRank"]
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
    logInfo m!"I1_FOUR_PAIR_RANK_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete four-pair rank audit"
  logInfo m!"I1_FOUR_PAIR_RANK_CLOSURE {env.header.moduleNames.size}"
  logInfo m!"I1_FOUR_PAIR_RANK_CHECKED {modules.size} {declarations.length} {theorems}"
