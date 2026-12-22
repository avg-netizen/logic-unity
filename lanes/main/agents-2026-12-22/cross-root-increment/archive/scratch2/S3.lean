import LogicUnity.CrossRepo.RoadCrossRootIncSum
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
#check @NONote.ofNat
#check @NONote.repr
#check @ONote.repr_ofNat
#check (inferInstance : DecidableEq Expr)
#check @first_rank
#check @letterSrc
#print Expr.WF
#check @Mixed.Normal.tidy
example : Mixed.Normal.form first = .move 0 .seed .seed [] := by rfl
example : Mixed.Normal.form letterSrc = .move 0 .seed .seed [(some .seed, 0)] := by rfl
#check @section_normal
#check @cnfVal_cons
#check @Expr.val_add_principal
#check @described_printable
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
