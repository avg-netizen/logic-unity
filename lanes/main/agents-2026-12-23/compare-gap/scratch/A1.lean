import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.RoadCrossRootWqoOpen
import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeMain
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some' AtomsOk Cl opR opR_sound opR_settles opR_only cl_op atomTab atomTab_ok opens_eps posBase cl_low cl_pos cl_eps)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Joint (JointInput nameJ nameJ_sound nameJ_halts SoundOn SettlesOn low_closed all_closed low_leaves)
def U1 : Pat := (pairR 2).drop 3
def om : Pat := [([0,1,2,3,4,5],3)]
def info (U : Pat) := ((stem++U).length, decide (Raw.case (stem++U) = .limit), U)
#eval info (product om om)
#eval info (product om U1)
#eval info (product U1 om)
#eval info (product U1 U1)
#eval info (product U1 (product om om))
#check @asmI
#check @gapT
#check @leafCB
#check @clauseK
#check @blkNm

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
