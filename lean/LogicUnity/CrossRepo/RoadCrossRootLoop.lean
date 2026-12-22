import LogicUnity.CrossRepo.RoadCrossRootRemainder

/-!
# Spending an index in unboundedly many feedback steps
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

abbrev seqOf (U : Pat) (T : ℕ → Pat) (n : ℕ) := Product.sequence U (T (slot U)) n

structure Repeats (E : Pat) (T : ℕ → Pat) (U : Pat) (z : O) : Prop extends Base U z where
  paths : ∀ k, InPlace E (seqOf U T (k+1))

theorem Spare.repeats (p : Spare E (capStep T) U z) (s : Segment T)
    (q : Block (U++T (slot U)) a) : Repeats E T U z := by
  refine ⟨p.toBase,fun k=>?_⟩
  rw [seqOf,s.repeat_step p.len]
  exact p.copies s q k

theorem Repeats.now (p : Repeats E T U z) : Spare E T U z := by
  have d := p.paths 0
  rw [seqOf,Product.sequence,copies_one] at d
  exact ⟨p.toBase,d⟩

theorem seq_tail (s : Segment T) (l : 0<U.length) (k : ℕ) :
    seqOf (U++T (slot U)) T k = seqOf U T (k+1) := by
  have v : 0<(U++T (slot U)).length := by rw [List.length_append];exact Nat.add_pos_left l _
  induction k with
  | zero => rw [seqOf,sequence_zero,seqOf,Product.sequence,copies_one]
  | succ k ih =>
    unfold seqOf at ih ⊢
    rw [s.repeat_step v k,ih,s.repeat_step l (k+1)]

theorem Repeats.tail (p : Repeats E T U z) (s : Segment T) (q : Block (U++T (slot U)) a)
    (e : (ω:O)^a=a) : Repeats E T (U++T (slot U)) a := by
  refine ⟨⟨q,List.IsPrefix.trans p.factor (List.prefix_append ..),e⟩,fun k=>?_⟩
  rw [seq_tail s p.len]
  exact p.paths _

def spendStep (T : ℕ → Pat) (state : Pat × List Pat) : Trial (Sum Pat (Pat × List Pat)) :=
  (debit state.1 state.2).thenDo fun ans =>
    match ans with
    | none => ret (.inl (emitDigits T state.1 (collectDigits state.2)))
    | some ys => ret (.inr (state.1++feed T (slot state.1),ys))

def spend (T : ℕ → Pat) (U : Pat) (xs : List Pat) := Trial.cycle (spendStep T) (U,xs)

theorem spend_bound (h : Block E r₀) (s : Advances T F) (e : EpsilonRange F)
    (u : Repeats E (feed T) U (F α)) (d : Amount E xs x) (l : x<F (walkIndex F α n)) :
    ∃ Y, Hits (spend T U xs) Y ∧ Spare E T Y (F (α+x)) := by
  induction n generalizing U α xs x with
  | zero =>
    have q := u.now.here s.toSegment.feed
    refine ⟨_,Trial.stop ?_,u.now.feed_emit s e (d.fits h q l)⟩
    exact (d.debit_stop h q l).next (ret_hits _)
  | succ n ih =>
    have q := u.now.here s.toSegment.feed
    rcases lt_or_ge x (F α) with b|b
    · refine ⟨_,Trial.stop ?_,u.now.feed_emit s e (d.fits h q b)⟩
      exact (d.debit_stop h q b).next (ret_hits _)
    obtain ⟨ys,y,c,f,rfl⟩ := d.debit_step h q b
    have t := u.tail s.toSegment.feed (s.feed_rank u.block u.len) (e _)
    rw [walkIndex,Function.iterate_succ_apply] at l
    obtain ⟨Y,w,r⟩ := ih t f (le_add_self.trans_lt l)
    rw [←add_assoc]
    exact ⟨Y,Trial.more (step:=spendStep T) ((c.next (ret_hits _))) w,r⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.repeats
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Repeats.now
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seq_tail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Repeats.tail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.spend_bound
