import LogicUnity.CrossRepo.DotRankTransientMoveCopy
import LogicUnity.CrossRepo.DotRankTransientMoveRows
import LogicUnity.CrossRepo.DotRankTransientMoveBlock
import LogicUnity.CrossRepo.DotRankTransientMoveLiteral
import LogicUnity.CrossRepo.DotRankTransientMoveJump
import LogicUnity.CrossRepo.DotRankTransientMoveSound
import LogicUnity.CrossRepo.DotRankNCTIterate
import LogicUnity.CrossRepo.DotRankNCTCofinal
import LogicUnity.CrossRepo.DotRankNCTSuccessor
import LogicUnity.CrossRepo.DotRankNCTLimit
import LogicUnity.CrossRepo.DotRankNCTSound
import LogicUnity.CrossRepo.DotRankNCTSix
import LogicUnity.CrossRepo.DotRankNCTEndpointChain
import LogicUnity.CrossRepo.DotRankNCTEndpointSix
import LogicUnity.CrossRepo.OpusRankWidthMove
import LogicUnity.CrossRepo.ClaudeRank2Linked
import LogicUnity.CrossRepo.ClaudeRank2Sum

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.DotRankTransientMoveCopy,
    `LogicUnity.CrossRepo.DotRankTransientMoveRows,
    `LogicUnity.CrossRepo.DotRankTransientMoveBlock,
    `LogicUnity.CrossRepo.DotRankTransientMoveLiteral,
    `LogicUnity.CrossRepo.DotRankTransientMoveJump,
    `LogicUnity.CrossRepo.DotRankTransientMoveSound,
    `LogicUnity.CrossRepo.DotRankNCTIterate,
    `LogicUnity.CrossRepo.DotRankNCTCofinal,
    `LogicUnity.CrossRepo.DotRankNCTSuccessor,
    `LogicUnity.CrossRepo.DotRankNCTLimit,
    `LogicUnity.CrossRepo.DotRankNCTSound,
    `LogicUnity.CrossRepo.DotRankNCTSix,
    `LogicUnity.CrossRepo.DotRankNCTEndpointChain,
    `LogicUnity.CrossRepo.DotRankNCTEndpointSix,
    `LogicUnity.CrossRepo.OpusRankWidthMove,
    `LogicUnity.CrossRepo.ClaudeRank2Linked,
    `LogicUnity.CrossRepo.ClaudeRank2Sum]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    let m := env.header.moduleData[idx.toNat]!
    let mut n : Nat := 0
    let mut t : Nat := 0
    for ci in m.constants do
      if let .axiomInfo _ := ci then throwError "Unexpected axiom {ci.name}"
      if ci.isTheorem || ci.isDefinition then
        let extra := (← collectAxioms ci.name).filter (!allowed.contains ·)
        unless extra.isEmpty do throwError "Unexpected dependency in {ci.name} {extra}"
        if ci.isTheorem then t := t+1
        n := n+1
    unless n > 0 do throwError "Empty check in {mod}"
    logInfo m!"{mod} checked {n} declarations including {t} theorems"
    total := total+n
    thms := thms+t
  logInfo m!"Passed {targets.size} modules and {total} declarations including {thms} theorems"
