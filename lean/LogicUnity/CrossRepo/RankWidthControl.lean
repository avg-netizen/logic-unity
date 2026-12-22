import LogicUnity.CrossRepo.RankWidthSweep

/-!
# The next two copies of the marker construction

Both copied tapes are already stable. The first uses rows two and
three alone, and the second reads the freshly generated limit row.
-/

namespace LogicUnity.CrossRepo.RankWidth
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix

theorem opened_copy (h : front <+: P) : copied (opened P) = some (middle P) := by
  have h₀ := front_len h
  let i := P.length+1
  let C := P++[nodeRow 4 i]
  have s : opened P = C++[extra i] := by simp [opened,C,i]
  rw [s,copied_concat (by simp only [C,List.length_append,List.length_cons,List.length_nil];omega)]
  change (optMap (fun r : Row×ℕ=>(ap r.1 (extra i).1 3).map (fun z=>(z,r.2)))
    (((C++[extra i]).drop 1).take 2)).map (fun z=>(C++[extra i]).dropLast++z)=_
  have k : ((C++[extra i]).drop 1).take 2 = [([0,1,2,3],1),nodeRow 0 3] := by
    rw [←s,opened]
    obtain ⟨U,rfl⟩ := h
    rw [List.append_assoc,List.drop_append_of_le_length (by decide : 1≤front.length),
      List.take_append_of_le_length (by decide : 2≤(front.drop 1).length)]
    decide
  rw [k,List.dropLast_concat]
  simp (disch:=omega) [middle,C,extra,i,ap,fromEnd,optMap,apEntry,nodeRow,control,close,
    List.getElem?_cons_zero,List.getElem?_cons_succ]

theorem opened_tag (h : front <+: P) : Raw.case (opened P)=.M := by
  have h₀ := front_len h
  unfold Raw.case
  rw [if_neg (by simp only [opened,List.length_append,List.length_cons,List.length_nil];omega),opened_copy h,if_neg (by simp)]
  have s : opened P = P++[nodeRow 4 (P.length+1)]++[extra (P.length+1)] := by simp [opened]
  rw [s,kind_concat (by simp only [List.length_append,List.length_cons,List.length_nil];omega)]
  simp [extra]

theorem middle_copy (h : front <+: P) : copied (middle P) = some (finalTape P) := by
  have h₀ := front_len h
  let i := P.length+1
  let C := P++[nodeRow 4 i,control i]
  have s : middle P = C++[close i] := by simp [middle,C,i]
  rw [s,copied_concat (by simp only [C,List.length_append,List.length_cons,List.length_nil];omega)]
  change (optMap (fun r : Row×ℕ=>(ap r.1 (close i).1 2).map (fun z=>(z,r.2)))
    (((C++[close i]).drop (i-1)).take (i+1-i))).map (fun z=>(C++[close i]).dropLast++z)=_
  rw [show i+1-i=1 by omega,show i-1=P.length by omega,←s,middle,List.drop_left,
    List.take_succ_cons,List.take_zero]
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp (disch:=omega) [finalTape,close,i,ap,fromEnd,optMap,apEntry,nodeRow,
    List.getElem?_cons_zero,List.getElem?_cons_succ,List.dropLast,show ¬ P.length+1+1<4 by omega,
    show ¬ P.length+1<4 by omega,show 4<P.length+1 by omega]
  omega

theorem middle_tag (h : front <+: P) : Raw.case (middle P)=.M := by
  have h₀ := front_len h
  unfold Raw.case
  rw [if_neg (by simp only [middle,List.length_append,List.length_cons,List.length_nil];omega),middle_copy h,if_neg (by simp)]
  have s : middle P = P++[nodeRow 4 (P.length+1),control (P.length+1)]++[close (P.length+1)] :=
    by simp [middle]
  rw [s,kind_concat (by simp only [List.length_append,List.length_cons,List.length_nil];omega)]
  simp [close]

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.opened_copy
#print axioms LogicUnity.CrossRepo.RankWidth.opened_tag
#print axioms LogicUnity.CrossRepo.RankWidth.middle_copy
#print axioms LogicUnity.CrossRepo.RankWidth.middle_tag
