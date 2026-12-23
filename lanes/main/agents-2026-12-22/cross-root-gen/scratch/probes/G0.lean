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
inductive Op | opn | cls | inn deriving Encodable, DecidableEq, Repr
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
deriving instance Encodable for Syn
#eval (Encodable.decode (α:=Syn) 5).isSome
example (a : Syn) : Encodable.decode (Encodable.encode a) = some a := Encodable.encodek a
#check @linked_level
#check @form_data
#check @describe_in
#check @base_of_described
#check @spend_fixedR
#check @debitR
#check @atRootR
#check @recordR
#check @Mixed.exact
#check @Src.im4
#print Src.im4
#print recognized
#print describe
#print Acts
#print Advances
#print Jumps
#print pre
#check @pre_absorb
#check @segment_two
#check @two_acts
#check @segment_many
#check @many_acts
#check @cap_acts
#check @acts_close
#check @Segment.cap
#check @Segment.placed
#check @Advances.index
#check @cnfVal_cons
#print cnfSorted
#print CleanSum
#print Expr.WF
#print Clean
#print Proper
#check @unique_pair
#check @unique
#check @head_data
#check @le_section
#check @Digs.clean
#print Digs
#check @digs_of_clean
#check @mem_add
#check @epsStep
#print BOGainMultiplication.stub
#check @digit_lt_eps
#check @Written.cost
#check @cmpExpr_spec
#check @cmp_eq_val
#check @cnfAdd
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
