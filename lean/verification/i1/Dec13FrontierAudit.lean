import LogicUnity.Lanes.AstraA8.HistoryInterior
import LogicUnity.Lanes.AstraA8.HistoryExamples
import LogicUnity.Lanes.AstraA8.ExcessFanSeparation
import LogicUnity.Lanes.AstraA8.HistoryHardFresh
import LogicUnity.CrossRepo.RawThreePairRelay
import Lean

/-! External statement pins for the first Dec 13 continuation. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawMacroLeaves RawRelativeClosure
open LogicUnity.Lanes.AstraA8 LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.Lanes.AstraA8.Wide.Excess

namespace Dec13I1

/-- W₆ does not support adding just 6, but one supported stem supplies both 5 and 6. -/
theorem fresh_stem_fixture : Ranked (W₆++[call]) := by
  let K : Pat := H₃++[nodeRow 3 4]
  let D : Pat := [nodeRow 4 5,nodeRow 5 6]
  have ss : Six (K++D) := by change Six W₆;exact six.real.2
  have u : Real [4,3] K := by
    apply (unsaved.1).restrictRight six.real.2 (P:=K)
    · exact (by decide : K <+: W₆)
    · decide
    · decide
  obtain ⟨v,h,fit,read,_⟩ := ready
  have t : Tight [4,3] (K.length+1) D := by unfold Tight OnRows;decide
  have sm : ∀ q∈D, hd q<3 ∨ hd q=src q := by decide
  change Ranked ((K++D)++[call])
  exact rankViaSimpleStem (Γ:=[4,3]) (K:=K) (D:=D) (q:=call) u ss t sm v h fit read (by decide)

#check init_ranked_of_small_excess
#check init_large_rows_balanced
#check outside805_separate
#check fan_separate
#print axioms fresh_stem_fixture
#print axioms rankViaSimpleStem
#print axioms init_ranked_of_small_excess
#print axioms init_large_rows_balanced
#print axioms outside805_separate
#print axioms fan_separate
end Dec13I1

#check LogicUnity.CrossRepo.RawThreePairFirst.three_rank_iff_relay_ends
#check six_iff_hard
#print axioms LogicUnity.CrossRepo.RawThreePairFirst.three_rank_iff_relay_ends

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.WideExcess", "LogicUnity.Lanes.AstraA8.ExcessInit",
    "LogicUnity.Lanes.AstraA8.ExcessFanSeparation", "LogicUnity.Lanes.AstraA8.HistoryInterior",
    "LogicUnity.Lanes.AstraA8.HistoryHardFresh", "LogicUnity.CrossRepo.RawThreePairFirst",
    "LogicUnity.CrossRepo.RawThreePairRelay"]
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
    logInfo m!"I1_DEC13_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete Dec13 frontier audit"
  logInfo m!"I1_DEC13_CHECKED {modules.size} {declarations.length} {theorems}"

