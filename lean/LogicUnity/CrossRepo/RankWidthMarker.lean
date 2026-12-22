import LogicUnity.CrossRepo.RankWidthSeed

/-!
# A five-entry marker above a variable prefix

Only the first four rows are prescribed. The copied successor has
one missing predecessor, so its completion starts with a link to four.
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

def front : Pat := stem++[nodeRow 0 4]

def marker (i : ℕ) : Row×ℕ := ([2,3,4,i,i+1],2)
def wake (i : ℕ) : Row×ℕ := ([0,1,4,i,i+1],2)
def extra (i : ℕ) : Row×ℕ := ([0,1,2,4,i,i+1,i+2],3)
def control (i : ℕ) : Row×ℕ := ([4,i,i+1,i+2],1)
def close (i : ℕ) : Row×ℕ := ([4,i,i+1,i+2,i+3],2)

def push (P : Pat) := P++[marker (P.length+1)]
def opened (P : Pat) := P++[nodeRow 4 (P.length+1),extra (P.length+1)]
def middle (P : Pat) := P++[nodeRow 4 (P.length+1),control (P.length+1),close (P.length+1)]
def finalTape (P : Pat) := P++[nodeRow 4 (P.length+1),control (P.length+1),
  nodeRow (P.length+2) (P.length+3)]

theorem front_valid : Valid front := valid_iff_syntax.mpr (by decide)

theorem front_len (p : front <+: P) : 4 ≤ P.length := p.length_le

theorem push_valid (v : Valid P) (h : front <+: P) : Valid (push P) := by
  have := front_len h
  apply valid_snoc v
  refine ⟨?_,by simp [marker],by simp [marker,fromEnd],by simp [marker,fromEnd],
    by simp [marker,StepAllowed]⟩
  simp [Increasing,marker,List.pairwise_cons];omega

theorem push_stable (s : Stable P) (h : front <+: P) : Stable (push P) := by
  intro D r m a
  rcases List.mem_append.mp m with k|k
  · simpa only [push,List.append_assoc] using s ([marker (P.length+1)]++D) r k a
  obtain rfl := List.mem_singleton.mp k
  change inserted (push P++D) 3 4 = []
  rw [push,←inserted_prefix front_valid ((h.trans (List.prefix_append ..)).trans
    (List.prefix_append ..)) (by decide : 4≤front.length)]
  decide

theorem push_width (w : Width 5 P) : Width 5 (push P) := by
  intro r m
  rcases List.mem_append.mp m with k|k
  · exact w _ k
  obtain rfl := List.mem_singleton.mp k
  exact le_rfl

theorem push_copy (h : front <+: P) :
    copied (push P) = some (P++[wake (P.length+1)]) := by
  have l := front_len h
  rw [push,copied_concat (by omega)]
  let i := P.length+1
  change (optMap (fun r : Row×ℕ=>(ap r.1 (marker i).1 2).map (fun z=>(z,r.2)))
    (((P++[marker i]).drop 2).take 1)).map (fun z=>(P++[marker i]).dropLast++z)=_
  have k : ((P++[marker i]).drop 2).take 1 = [nodeRow 0 3] := by
    obtain ⟨U,rfl⟩ := h
    rw [List.append_assoc,List.drop_append_of_le_length (by decide : 2≤front.length),
      List.take_append_of_le_length (by decide : 1≤(front.drop 2).length)]
    decide
  rw [k,List.dropLast_concat]
  simp (disch:=omega) [marker,i,ap,fromEnd,optMap,apEntry,nodeRow,wake,List.getElem?_cons_zero,
    List.getElem?_cons_succ]

theorem push_tag (h : front <+: P) : Raw.case (push P)=.M := by
  have l := front_len h
  unfold Raw.case
  rw [if_neg (by simp [push];omega),push_copy h,if_neg (by simp),push,kind_concat (by omega)]
  simp [marker]

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.front_valid
#print axioms LogicUnity.CrossRepo.RankWidth.front_len
#print axioms LogicUnity.CrossRepo.RankWidth.push_valid
#print axioms LogicUnity.CrossRepo.RankWidth.push_stable
#print axioms LogicUnity.CrossRepo.RankWidth.push_width
#print axioms LogicUnity.CrossRepo.RankWidth.push_copy
#print axioms LogicUnity.CrossRepo.RankWidth.push_tag
