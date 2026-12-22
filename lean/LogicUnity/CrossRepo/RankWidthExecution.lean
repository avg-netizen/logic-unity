import LogicUnity.CrossRepo.RankWidthControl

/-!
# Executing the three marker moves with no rank hypothesis

The two copies after the first sweep are already stable. The marker
and its three-row expansion therefore have exactly the same ranks.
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

theorem stable_controls (s : Stable P) :
    Stable (P++[nodeRow 4 (P.length+1),control (P.length+1)]) := by
  rw [show ∀ a b : Row×ℕ, [a,b]=[a]++[b] from fun _ _=>rfl,←List.append_assoc]
  exact stable_append_unsuitable (stable_append_unsuitable s (by simp [suitable,nodeRow]))
    (by simp [control,suitable])

theorem middle_stable (s : Stable P) : Stable (middle P) := by
  let i := P.length+1
  have eq : middle P=P++[nodeRow 4 i,control i]++[close i] := by simp [middle,i]
  rw [eq]
  intro D r m a
  rcases List.mem_append.mp m with k|k
  · simpa only [List.append_assoc] using stable_controls s ([close i]++D) r k a
  obtain rfl := List.mem_singleton.mp k
  apply triv_of_predecessor (r:=close i) (by simp [close,gapLo,gapHi])
  change predecessor (P++[nodeRow 4 i,control i]++[close i]++D) (i+1) ≤ i
  rw [predecessor,Nat.add_sub_cancel,List.append_assoc,List.append_assoc,
    List.getD_append_right _ _ _ _ (show P.length ≤ i by omega),show i-P.length=1 by omega]
  exact le_rfl

theorem final_stable (s : Stable P) : Stable (finalTape P) := by
  have eq : finalTape P=P++[nodeRow 4 (P.length+1),control (P.length+1)]++
      [nodeRow (P.length+2) (P.length+3)] := by simp [finalTape]
  rw [eq]
  exact stable_append_unsuitable (stable_controls s) (by simp [nodeRow,suitable])

theorem opened_move (s : Stable P) (h : front <+: P) :
    M (opened P)=some (middle P) :=
  M_of_triv (opened_copy h) (fun r m a=>by simpa using middle_stable s [] r m a)

theorem middle_move (s : Stable P) (h : front <+: P) :
    M (middle P)=some (finalTape P) :=
  M_of_triv (middle_copy h) (fun r m a=>by simpa using final_stable s [] r m a)

theorem rank_move (t : Raw.case P=.M) (g : M P=some Q) :
    HasRankRaw P a ↔ HasRankRaw Q a := by
  refine ⟨?_,fun r=>.trans t g r⟩
  intro r
  obtain ⟨X,e,k⟩ := rank_m t r
  obtain rfl := Option.some.inj (e.symm.trans g)
  exact k

theorem push_rank_iff (s : Stable P) (h : front <+: P) :
    HasRankRaw (push P) a ↔ HasRankRaw (finalTape P) a := by
  rw [rank_move (push_tag h) (push_move s h),rank_move (opened_tag h) (opened_move s h),
    rank_move (middle_tag h) (middle_move s h)]

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.stable_controls
#print axioms LogicUnity.CrossRepo.RankWidth.middle_stable
#print axioms LogicUnity.CrossRepo.RankWidth.final_stable
#print axioms LogicUnity.CrossRepo.RankWidth.opened_move
#print axioms LogicUnity.CrossRepo.RankWidth.middle_move
#print axioms LogicUnity.CrossRepo.RankWidth.rank_move
#print axioms LogicUnity.CrossRepo.RankWidth.push_rank_iff
