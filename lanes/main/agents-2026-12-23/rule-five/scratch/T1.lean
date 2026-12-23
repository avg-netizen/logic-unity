import LogicUnity.CrossRepo.RoadCrossRootOpsCountClosed
import LogicUnity.CrossRepo.RoadCrossRootPlainBlocks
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)
variable {P Q U : Pat} {k n : ℕ}
def show' (P : Pat) : String := toString (repr (P.drop 2))
def cs (P : Pat) : String := match Raw.case P with | .zero => "zero" | .del => "del" | .successor => "succ" | .M => "M" | .limit => "limit"
#eval compP.drop 2
#eval cs compP
#eval (M compP).map (·.drop 2)
#eval (copied compP).map (·.drop 2)
#eval (completed compP).drop 2
#eval cs (completed compP)
#eval (rawStep (completed compP) 0).map fun P => (P.drop 2, cs P)
#eval ((M compP).map cs)
#eval (List.range 12).foldl (fun (s : Pat × List String) _ => match rawStep s.1 0 with | some Q => (Q, s.2 ++ [toString (Q.drop 2) ++ cs Q]) | none => s) (compP,[])
#eval (List.range 12).foldl (fun (s : Pat × List String) _ => match rawStep s.1 0 with | some Q => (Q, s.2 ++ [toString (Q.drop 2) ++ cs Q]) | none => s) (completed compP,[])
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
