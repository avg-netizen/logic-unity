import LogicUnity.CrossRepo.RankLinkedPosition

/-!
# The six-row large change acts on every supported base

Here support includes all ranked stable linked tapes, without a
restriction on the descendants of the input tape.
-/

namespace LogicUnity.CrossRepo.RankLinked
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

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RoadRankA TailOp
open OpusRankWidthMove (itr itr_zero itr_pos itr_large mvRows mvOp mvRows_len mv_lift op_eq mv_node)
variable {Φ : TailOp} {γ : O}
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
open FiniteArityVeblen (Sec)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

theorem Kernel.self_position (s : Kernel T F)
    (h : Tape U z) (e : (ω:O)^z=z) (l : 0<U.length) :
    Tape (U++movePosition T (slot U)) (Decreasing.ascend (firstLevel F) z) := by
  have g := slot_gt l
  have p : slot U < slot (U++attach pairAt T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right ((pair_frame.attach s.toSegment).pos g)
  have q : slot (U++attach pairAt T (slot U)) < slot (U++attach (atBlock []) T (slot U)) := by
    rw [atBlock,extend_open,slot_add (_++_)]
    exact Nat.lt_add_of_pos_right (show 0<2 by decide)
  have b := (empty.position.atOne s).step h e l
  have w := (h.position.atOne s).step h e l
  unfold Product.atBlock at w
  rw [extend_layer] at w
  have cp := copy_readAt h.valid b.valid l p q
  rw [←as_layer] at cp
  rw [Product.movePosition,←List.append_assoc,←slot_add,←slot_add]
  exact transient b (readAt_upper g p q) (readAt_at g p q)
    (stable_append_unsuitable b.stable (by simp [suitable,readAt])) cp w.stable w.rank

theorem Kernel.axis_copies (s : Kernel T F) (h : Tape U z)
    (e : (ω:O)^z=z) (l : 0<U.length) (n : ℕ) :
    Tape (sequence U (movePosition T (slot U)) n)
      ((Decreasing.ascend (firstLevel F))^[n] z) := by
  induction n with
  | zero => rw [sequence_zero];exact h
  | succ n ih =>
    have r : (ω:O)^((Decreasing.ascend (firstLevel F))^[n] z)=
        (Decreasing.ascend (firstLevel F))^[n] z := by
      cases n with
      | zero => exact e
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact (by_position s.normal s.eps).ascend_eps (fun _=>s.eps.atLevel s.normal _ _) _
    rw [s.toSegment.movePosition.repeat_step l,Function.iterate_succ_apply']
    exact s.self_position ih r (by simp only [Product.sequence,List.length_append];omega)

theorem Kernel.large (s : Kernel T F) : Kernel (largeRows T) (largeOn F) := by
  have m : EpsilonRange (Decreasing.initial (firstLevel F)) :=
    fun x=>s.eps.atLevel s.normal x 1 0
  refine ⟨s.toSegment.movePosition.cap,isNormal_deriv _,m.derive (axis_normal s.normal s.eps),?_⟩
  intro U z h e l
  rw [largeRows,cap_eq,largeOn,←(by_position s.normal s.eps).ascend_sup
    (fun _=>s.eps.atLevel s.normal _ _)]
  exact Tape.close (s.self_position h e l) (s.toSegment.movePosition.pos (slot_gt l))
    (fun m=>s.axis_copies h e l _)

theorem large_works : Works RoadRankA.large where
  pos := large_sound.pos
  size := large_sound.size
  again := large_sound.again
  jumps s := by rw [large_op];exact s.large
  fixes s x := ((large_mem s.normal s.eps).mp ⟨x,rfl⟩).1

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.self_position
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.axis_copies
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.large
#print axioms LogicUnity.CrossRepo.RankLinked.large_works
