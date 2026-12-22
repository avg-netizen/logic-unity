import LogicUnity.CrossRepo.RankWidthCost

/-!
# Repeated placements above a marked successor

After a copy the old upper addresses shift, and address three now
denotes the new occurrence of the marked successor.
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

def piece (Q D V : Pat) := D ++ relabel (slot Q-3) (Q++D).length V

def series (Q D V : Pat) (k : ℕ) := Q ++ RawTransientClosure.copies (slot Q) (piece Q D V) k

def shiftLen (Q D V : Pat) (k : ℕ) := (piece Q D V).length * k

theorem piece_eq : raise Q D V = stem++Q++piece Q D V := by
  simp [raise,Product.lay,piece,List.append_assoc]

theorem Mark.piece_pos (h : Mark Q D) (V : Pat) : 0<(piece Q D V).length := by
  have := h.pos
  rw [piece,List.length_append]
  omega

theorem series_slot : slot (series Q D V k) = slot Q + shiftLen Q D V k := by
  rw [series,slot_add,copies_len];rfl

theorem Mark.lift (h : Mark Q D) (V : Pat) (k : ℕ) :
    Mark (series Q D V k) (liftAt (slot Q) (shiftLen Q D V k) D) := by
  obtain ⟨A,rfl⟩ := h
  let d := shiftLen Q (nodeRow 0 (slot Q)::A) V k
  refine ⟨liftAt (slot Q) d A,?_⟩
  rw [series_slot]
  change mapRow (sh (slot Q) d) (nodeRow 0 (slot Q)) :: liftAt (slot Q) d A =
    nodeRow 0 (slot Q + d) :: liftAt (slot Q) d A
  have g : 3 ≤ slot Q := by rw [slot_eq];omega
  simp [mapRow,nodeRow,sh,show 0 < slot Q by omega,show 1 < slot Q by omega,
    show 2 < slot Q by omega]
  omega

theorem Mark.lift_jump (h : Mark Q D) (V : Pat) (k x : ℕ) :
    sh (slot Q) (shiftLen Q D V k) (jump (slot Q-3) (Q++D).length x) =
    jump (slot (series Q D V k)-3)
      (series Q D V k++liftAt (slot Q) (shiftLen Q D V k) D).length x := by
  rcases lt_trichotomy x 3 with l|rfl|g
  · rw [id_low _ _ l,id_low _ _ l,sh,if_pos (by rw [slot_eq];omega)]
  · rw [h.jump_eq,(h.lift V k).jump_eq,series_slot,sh,if_neg (lt_irrefl _)]
  rw [raised _ _ g,raised _ _ g,sh,if_neg (by rw [slot_eq,List.length_append];omega)]
  simp only [series,List.length_append,lift_len,copies_len,shiftLen]
  omega

theorem repeat_step (h : Mark Q D) (V : Pat) (k : ℕ) :
    stem++series Q D V (k+1) =
      raise (series Q D V k) (liftAt (slot Q) (shiftLen Q D V k) D) V := by
  have act :
      liftAt (slot Q) (shiftLen Q D V k) (relabel (slot Q-3) (Q++D).length V) =
        relabel (slot (series Q D V k)-3)
          (series Q D V k++liftAt (slot Q) (shiftLen Q D V k) D).length V := by
    simp only [liftAt,relabel,List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map]
    congr 1
    apply List.map_congr_left
    exact fun x _=>h.lift_jump V k x
  rw [piece_eq,piece,←act,←lift_append]
  simp only [series,RawTransientClosure.copies,shiftLen,piece,liftAt,List.append_assoc]

theorem Adds.repeat (a : Adds V b) (h : Mark Q D) (p : AtRank (stem++(Q++D)) x)
    (k : ℕ) (q : AtRank (stem++series Q D V (k+1)) y) : x+b*(k:O) ≤ y := by
  induction k generalizing y with
  | zero =>
    rw [series,copies_one,←List.append_assoc,←piece_eq] at q
    simpa using (a h p q).le
  | succ k ih =>
    rw [repeat_step h] at q
    unfold raise Product.lay at q
    obtain ⟨r,c,_⟩ := q.prefix (by simp;omega)
    have H := h.lift V (k+1)
    have g := a H c q
    have z := c
    rw [←List.append_assoc] at z
    obtain ⟨w,v,_⟩ := z.prefix (by simp;omega)
    rw [Nat.cast_succ,mul_add_one,←add_assoc]
    exact (add_le_add (ih v) le_rfl).trans (g.above (H.strict v c))

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.piece_eq
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.piece_pos
#print axioms LogicUnity.CrossRepo.RankWidth.series_slot
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.lift
#print axioms LogicUnity.CrossRepo.RankWidth.Mark.lift_jump
#print axioms LogicUnity.CrossRepo.RankWidth.repeat_step
#print axioms LogicUnity.CrossRepo.RankWidth.Adds.repeat
