import LogicUnity.CrossRepo.RankWidthPlain

/-!
# The exact upper bound for linked tapes of width less than six

The proof applies to any ranked linked tape with no links in its
suffix. Neither stability nor a width bound on descendants is needed.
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

theorem plain_acc (a : Acc (StepR rawStep) P) :
    ∀ {V : Pat} {b : O}, P = stem++V → Valid P → Linked V → Plain V →
      HasRankRaw P b → b=1 := by
  induction a with
  | intro P _ ih =>
    intro V b eq v l w r
    subst P
    rcases nil_or_last V with rfl|⟨D,t,rfl⟩
    · exact hasRankRaw_unique r RankLinked.empty.rank
    have g : Valid (stem++D++[t]) := by rwa [List.append_assoc]
    have u := plain_upper g l w
    have tag := (active_tags (pivot:=0) RankLinked.empty.valid g u).1
    rw [List.append_assoc] at tag
    by_cases j : (Product.body D t).isNone
    · rw [if_pos j] at tag
      have e : rawStep (stem++(D++[t])) 0 = some (stem++D) := by
        rw [rawStep,tag,←List.append_assoc,List.dropLast_concat]
        rfl
      exact ih _ ⟨0,e⟩ rfl (raw_call_valid v e) (Linked.cat.mp l).1
        (fun _ h=>w _ (List.mem_append_left _ h)) (RankLinked.rank_del tag r)
    rw [if_neg j] at tag
    obtain ⟨Q,m,rq⟩ := rank_m tag r
    obtain ⟨W,e,z,k⟩ := plain_step v l w m
    have t : rawStep (stem++(D++[t])) 0=some Q := by simpa [rawStep,tag] using m
    exact ih _ ⟨_,t⟩ e (raw_call_valid v t) z k rq

theorem plain_rank (v : Valid (stem++V)) (l : Linked V) (w : Plain V)
    (r : HasRankRaw (stem++V) b) : b=1 :=
  plain_acc (raw_calls_accessible r) rfl v l w r

theorem five_plain (v : Valid (stem++V)) (l : Linked V) (w : Width 5 V) : Plain V := by
  intro t m
  obtain ⟨i,e,rfl⟩ := List.getElem_of_mem m
  have h : stem.length+i<(stem++V).length := by simp [e]
  have g := v.rows _ h
  rw [List.getElem_append_right (Nat.le_add_right ..)] at g
  simp only [Nat.add_sub_cancel_left] at g
  have p := g.step_pos
  have a := w _ m
  generalize eq : V[i] = t at a p
  cases l t (eq ▸ m) with
  | upper u =>
    have q := u.2
    exact ⟨by omega,u.1⟩
  | link z _ => simp [z] at a

theorem five_rank (v : Valid (stem++V)) (l : Linked V) (w : Width 5 V)
    (r : HasRankRaw (stem++V) b) : b=1 :=
  plain_rank v l (five_plain v l w) r

theorem below_six (h : n < 6) : linkedSup n = 1 := by
  apply le_antisymm
  · apply csSup_le'
    rintro b ⟨V,k,w⟩
    exact (five_rank k.valid k.linked (width_mono (by omega) w) k.rank).le
  exact le_linkedSup ⟨_,RankLinked.empty,by simp [Width]⟩

theorem threshold : 1 < linkedSup n ↔ 6 ≤ n := by
  constructor
  · intro q
    by_contra! h
    exact q.ne (below_six h).symm
  intro h
  exact (one_lt_eps core_power).trans (lt_linkedSup h (core_mem h))

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.plain_acc
#print axioms LogicUnity.CrossRepo.RankWidth.plain_rank
#print axioms LogicUnity.CrossRepo.RankWidth.five_plain
#print axioms LogicUnity.CrossRepo.RankWidth.five_rank
#print axioms LogicUnity.CrossRepo.RankWidth.below_six
#print axioms LogicUnity.CrossRepo.RankWidth.threshold
