import LogicUnity.CrossRepo.RankLinkedCoefficient

/-!
# Position changes at a successor and at the first link

Reading the entire earlier suffix into the coefficient builds the
sliding sequence. A limit row closes that sequence.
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

theorem LevelFrame.read (t : LevelFrame A π) (s : Kernel T F)
    (h : Tape U z) (e : (ω:O)^z=z) (l : 0<U.length) :
    Tape (U++withReader A T (slot U)) (sliding π F z) := by
  have g := slot_gt l
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (s.pos g)
  have q : slot (U++T (slot U)) < slot (U++attach A T (slot U)) := by
    rw [slot_add,slot_add,Product.attach,List.length_append,←Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (t.pos _ _)
  have b := (t.atOne s).step h e l
  have w := (t.coefficient h s).step h e l
  rw [inscribe_layer] at w
  have cp := copy_readAt h.valid b.valid l p q
  rw [←as_layer] at cp
  rw [Product.withReader,←List.append_assoc,←slot_add,←slot_add]
  exact transient b (readAt_upper g p q) (readAt_at g p q)
    (stable_append_unsuitable b.stable (by simp [suitable,readAt])) cp w.stable w.rank

theorem LevelFrame.copies (t : LevelFrame A π) (s : Kernel T F)
    (h : Tape U z) (e : (ω:O)^z=z) (l : 0<U.length) (n : ℕ) :
    Tape (sequence U (withReader A T (slot U)) n) ((sliding π F)^[n] z) := by
  induction n with
  | zero => rw [sequence_zero];exact h
  | succ n ih =>
    have r : (ω:O)^((sliding π F)^[n] z)=(sliding π F)^[n] z := by
      cases n with
      | zero => exact e
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact sliding_eps s.normal s.eps _ _
    rw [(t.toFrames.reader s.toSegment).repeat_step l,Function.iterate_succ_apply']
    exact t.read s ih r (by simp only [Product.sequence,List.length_append];omega)

theorem LevelFrame.succ (t : LevelFrame A π) : LevelFrame (extendBy [] A) (π+1) := by
  refine ⟨t.toFrames.extend _,?_⟩
  intro T F s
  refine ⟨(t.toFrames.extend _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  rw [extend_eq,cap_eq,←sliding_sup s.normal s.eps]
  exact Tape.close (t.read s h e l) ((t.toFrames.reader s.toSegment).pos (slot_gt l))
    (fun m=>t.copies s h e l _)

def Shifts (V : Pat) (b : O) := ∀ ⦃A π⦄, LevelFrame A π → LevelFrame (extendBy V A) (π+b)

theorem Shifts.iter (u : Shifts V b) (t : LevelFrame A π) (n : ℕ) :
    LevelFrame ((extendBy V)^[n] A) (π+b*(n : O)) := by
  induction n with
  | zero => simpa using t
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,←add_assoc]
    exact u ih

theorem Shifts.first (k : Tape V b) (u : Shifts V b) :
    Shifts (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro A π t
  refine ⟨t.toFrames.extend _,?_⟩
  intro T F s
  refine ⟨(t.toFrames.extend _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  obtain ⟨strict,cof⟩ := dyadic_cofinal k.positive
  have w := ((u t).atOne s).step h e l
  rw [extend_open] at w
  change Tape _ (shifted π F z (b*ω))
  rw [extend_open,placed_first (arityPair (slot U) (slot (U++T (slot U)))) _ _ (show 0<2 by decide),shifted_sup s.normal s.eps π strict cof]
  refine Tape.close w ?_ fun m=>?_
  · rw [Product.placed,List.length_append]
    exact Nat.add_pos_left (show 0<2 by decide) _
  rw [extend_iter t.toFrames s.toSegment l]
  exact ((u.iter t (2^(m+1))).atOne s).step h e l

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.LevelFrame.read
#print axioms LogicUnity.CrossRepo.RankLinked.LevelFrame.copies
#print axioms LogicUnity.CrossRepo.RankLinked.LevelFrame.succ
#print axioms LogicUnity.CrossRepo.RankLinked.Shifts.iter
#print axioms LogicUnity.CrossRepo.RankLinked.Shifts.first
