import LogicUnity.CrossRepo.RoadCrossRootSymJoint
import Mathlib.Tactic.DeriveEncodable
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}


open LogicUnity.CrossRepo.RoadCrossRoot.Walk
inductive Op | opn | cls | inn
mutual
inductive Syn
  | leaf (U : List (List ℕ × ℕ)) (n : ℕ) : Syn
  | eps (o : Op) (U : Syn) (e : Wrd) : Syn
  | stub (U : Syn) : Syn
  | step (o : Op) (U p q : Syn) (e : Wrd) : Syn
inductive Wrd
  | one : Wrd
  | put (X : Syn) : Wrd
  | cat (a b : Wrd) : Wrd
  | rep (a : Wrd) (m : ℕ) : Wrd
  | cap (a : Wrd) : Wrd
end
deriving instance Encodable for Op
deriving instance Encodable for Syn
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
