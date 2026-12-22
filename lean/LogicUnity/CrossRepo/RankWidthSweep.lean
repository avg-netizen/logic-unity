import LogicUnity.CrossRepo.RankWidthMarker

/-!
# Exact completion of the marker copy

The inserted list consists of address two alone. Its two faces are
followed by the original schedule on the stable prefix.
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

theorem schedule_last (P : Pat) (t : Row×ℕ) (h : suitable t.1=true) :
    schedule (P++[t])=P.length::schedule P := by
  have z := schedule_inflated P [t] 0
  have e : Lift 0 [t]=[t] := Above.lift_id 3 [t]
  rw [e] at z
  have w : schedule [t]=[0] := by simp [schedule,List.range_succ,h]
  simpa only [w,List.map_singleton,Nat.add_zero,List.singleton_append] using z

theorem wake_completed (h : front <+: P) :
    fullcomp (P++[wake (P.length+1)]) (P.length+1)=opened P := by
  let r := wake (P.length+1)
  have e : (P++[r])[P.length]?=some r := by simp
  have u : inserted (P++[r]) 1 4 = [2] := by
    rw [←inserted_prefix front_valid (h.trans (List.prefix_append ..)) (by decide : 4≤front.length)]
    decide
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  change comp (P++[r]) _ (inserted (P++[r]) 1 4)=_
  rw [u]
  have eq : comp (P++[r]) (P.length+1) [2]=splice (P++[r]) P.length r [2] := by
    simpa only [show ([2] : Row).insertionSort (·≤·)=[2] from rfl] using
      (splice_relation P.length e (T:=[2]) (by simp))
  rw [eq]
  have d : (P++[r]).drop (P.length+1)=[] := by
    rw [show P.length+1=(P++[r]).length by simp,List.drop_length]
  unfold splice
  rw [d,List.take_left,List.map_nil,List.append_nil]
  simp [compBlock,completedCore,opened,r,wake,extra,nodeRow,List.range'_succ,Nat.add_assoc]

theorem push_move (s : Stable P) (h : front <+: P) : M (push P)=some (opened P) := by
  rw [M,push_copy h,Option.map_some]
  change some (finish (P++[wake (P.length+1)]) (schedule (P++[wake (P.length+1)])))=_
  rw [schedule_last _ _ (by simp [suitable,wake])]
  unfold finish
  rw [List.foldl_cons,wake_completed h]
  exact congrArg some (finish_before_cut s (D:=[nodeRow 4 (P.length+1),extra (P.length+1)])
    (fun _=>schedule_hit))

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.schedule_last
#print axioms LogicUnity.CrossRepo.RankWidth.wake_completed
#print axioms LogicUnity.CrossRepo.RankWidth.push_move
