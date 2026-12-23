import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimMeasure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCompare
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemLos
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemRefl
import LogicUnity.CrossRepo.RoadCrossRootMainCoitGameClosed
import LogicUnity.CrossRepo.RoadCrossRootMainCoitGameDist
import LogicUnity.CrossRepo.RoadCrossRootMainCoitGameIdeal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitGameWins
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnCode
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnMeas
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnNormal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnShort
import LogicUnity.CrossRepo.RoadCrossRootMainCoitIterate
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapGap
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapMark
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapRec
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapStage
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevAmple
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevCalc
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevIn
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevMeasure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevName
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevPair
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevRec
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevStep
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitBin
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitClub
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitFun
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitGood
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitGraph
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitKap
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitLev
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitLos
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitNormal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitSet
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitTup
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitUni
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitWf
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartClub
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartCompare
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartExamples
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartFilter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartGap
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartIterate
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartOrder
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartStructure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartTotal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigBounded
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigClosure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigDeriv
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigLadder
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigNext
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigPair
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigShort
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageAdd
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageDen
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageMaps
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageMove
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageNormal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepFm
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepIter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepLos
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepSec
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepSucc
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepUlt
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoAttach
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoExamples
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoIterate
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLevel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoParam
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoSum
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeak
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakSize

/-! No clash of names with the other modules on one measure; the axioms of the new modules; an application. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := [`LogicUnity.CrossRepo.RoadCrossRootMainCoitLimPair,`LogicUnity.CrossRepo.RoadCrossRootMainCoitLimSlow,
    `LogicUnity.CrossRepo.RoadCrossRootMainCoitLimAmple,`LogicUnity.CrossRepo.RoadCrossRootMainCoitLimMeasure]
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  let mut ax : Array Name := #[]
  for (c,_) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    if mods.contains env.header.moduleNames[i.toNat]! then
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        if !ax.contains a then ax := ax.push a
        if !([`propext,`Classical.choice,`Quot.sound].contains a) then bad := bad.push c
  logInfo m!"{n} declarations, axioms {ax}, others {bad}"

open LogicUnity.CrossRepo.MainCoitPart Set Ordinal in
/-- Below the first ample ordinal, the epsilon number ε₀, there is no ample δ > 0. -/
example (d : Ordinal.{0}) (h0 : 0 < d) (h : Ample d) : epsilon 0 ≤ d := by
  rw [epsilon_zero_eq_nfp]
  exact nfp_le_fp (fun a b h => opow_le_opow_right omega0_pos h) zero_le ((ample_iff h0).mp h).le

open LogicUnity.CrossRepo.MainCoitPart Set Ordinal in
/-- `stage_limC` for a V that is normal for the sets of L_δ[V], δ a closed limit. -/
example {A : Type} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{0}} (hE : LimC (typeLT A))
    (h : NormalAt V (place c) (typeLT A)) (I : Type) [LinearOrder I] [WellFoundedLT ((innerShort hE (h.isMeasure hE)).Iter I)] :
    LimC (typeLT ((innerShort hE (h.isMeasure hE)).Iter I)) :=
  (Stg.stage_limC hE (h.isMeasure hE) I).1

section
open LogicUnity.CrossRepo.MainCoitPart
#check @Stg.stage_limC
#check @ample_iff
#check @limC_not_ample
#check @same_sets_iff
#check @limC_fails
#check @add_omega_fails
#check @NormalAt.isMeasure
#check @exists_flip
#check @converse_numbers
end
