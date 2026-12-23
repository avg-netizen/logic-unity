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
namespace Sx
def cone (P : Pat) : Bool := (endpointQ (tapeFuel P.length) P).isSome
def adv := Product.advance factorRows
def T0 (U : Pat) := (U.length, (readD U).isSome, (asmI U).isSome, cone (stem++U), cone (stem++Product.advance U))
#eval T0 factorRows
#eval T0 adv
#eval T0 (adv ++ epsStep (slot adv))
#eval T0 (factorRows ++ Product.placed epsStep atomRows (slot factorRows))
#eval T0 (factorRows ++ Product.placed epsStep factorRows (slot factorRows))
#eval T0 (Product.advance factorRows ++ Product.placed epsStep factorRows (slot (Product.advance factorRows)))
#eval T0 (factorRows ++ stp 0 factorRows factorRows (slot factorRows))

end Sx
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
