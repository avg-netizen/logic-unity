import LogicUnity.CrossRepo.RoadCrossRootIncSame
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
#check @NONote.repr_add
#check @NONote.repr_zero
#check @NONote.repr_one
example : (0:NONote).repr = 0 := by simp
example : (1:NONote).repr = 1 := by simp
example : ((0:NONote) < 1) := by decide
example (o : Option Expr) (e : NONote) (t : Cnf) : cnfMulPow ((o,e)::t) 1 = [(o,e+1)] := by
  unfold cnfMulPow
  rw [if_pos (by decide)]
example (e : NONote) : (e + 1).repr = e.repr + 1 := by simp
#print cnfAdd
#check @absorb_mul
#check @form_printable
#check @Src.lv4
example : Src.seed.lv4 = some 0 := rfl
#check @offset_spec
#check @level_normal
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
