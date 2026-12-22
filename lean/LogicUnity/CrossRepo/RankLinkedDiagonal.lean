import LogicUnity.CrossRepo.RankLinkedStable

/-!
# Diagonal tail changes for all ranked linked tapes

The interface in RoadRankADiagonal is strengthened to handle a
deletion anywhere in the starting tape. The finite copy identity and
the fixed point calculation use the same literal tail rows.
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

structure Works (Φ : TailOp) : Prop where
  pos : 0 < Φ.len
  size : ∀ j q, (Φ.rows j q).length = Φ.len
  /-- Appending the rows again is the literal Qi copy of the rows from `q`. -/
  again : ∀ j q d, 4 < j → j < q → liftAt q d (Φ.rows j q) = Φ.rows j (q+d)
  jumps : ∀ {T : ℕ → Pat} {F : O → O}, Kernel T F → Kernel (Φ.op T) (Φ.on F)
  /-- The new function takes values among the fixed points of the old one. -/
  fixes : ∀ {T : ℕ → Pat} {F : O → O}, Kernel T F → ∀ x, F (Φ.on F x) = Φ.on F x

theorem Works.support (h : Works Φ) (g : Kernel T F) (n : ℕ) :
    Kernel (Φ.op^[n] T) (Φ.on^[n] F) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h.jumps ih

theorem Works.iter_len (h : Works Φ) (T : ℕ → Pat) (n j : ℕ) :
    (Φ.op^[n] T j).length = (T j).length+Φ.len*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',TailOp.op,List.length_append,h.size,ih,Nat.mul_succ]
    omega

theorem Works.range_step (h : Works Φ) (g : Kernel T F) (n : ℕ)
    (m : x ∈ Set.range (Φ.on^[n+1] F)) : Φ.on^[n] F x = x := by
  obtain ⟨y,rfl⟩ := m
  rw [Function.iterate_succ_apply']
  exact h.fixes (h.support g n) y

theorem Works.range_anti (h : Works Φ) (g : Kernel T F) (l : k ≤ m)
    (r : x ∈ Set.range (Φ.on^[m] F)) : x ∈ Set.range (Φ.on^[k] F) := by
  induction m, l using Nat.le_induction with
  | base => exact r
  | succ m _ ih => exact ih ⟨x,h.range_step g m r⟩

theorem Works.fixed_below (h : Works Φ) (g : Kernel T F) (l : k < m)
    (r : x ∈ Set.range (Φ.on^[m] F)) : Φ.on^[k] F x = x :=
  h.range_step g k (h.range_anti g (Nat.succ_le_of_lt l) r)

theorem Works.next_mono (h : Works Φ) (g : Kernel T F) (z : O) :
    Monotone fun n : ℕ => nextOf (Φ.on^[n] F) z := by
  apply monotone_nat_of_le_succ
  intro n
  have a := next_spec (h.support g (n+1)).normal z
  exact (next_spec (h.support g n).normal z).2 ⟨a.1.1,h.range_anti g (Nat.le_succ n) a.1.2⟩

/-- The first value of the diagonal function above `z` is the supremum of the first values of
the finite iterates. -/
theorem Works.next_diag (h : Works Φ) (g : Kernel T F) (z : O) :
    nextOf (Φ.diag.on F) z = ⨆ n : ℕ, nextOf (Φ.on^[n] F) z := by
  have nor : ∀ i : ℕ, IsNormal (Φ.on^[i] F) := fun i => (h.support g i).normal
  have a := next_spec (isNormal_derivFamily fun i : ℕ => Φ.on^[i] F) z
  have le (n : ℕ) : nextOf (Φ.on^[n] F) z ≤ ⨆ n : ℕ, nextOf (Φ.on^[n] F) z :=
    Ordinal.le_iSup (fun n : ℕ => nextOf (Φ.on^[n] F) z) n
  refine le_antisymm (a.2 ⟨(next_spec (nor 0) z).1.1.trans_le (le 0),?_⟩) ?_
  · apply (mem_range_derivFamily nor).mpr
    intro i
    refine le_antisymm ?_ (nor i).strictMono.le_apply
    rw [(nor i).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have p := (next_spec (nor (max n (i+1))) z).1.2
    have q := h.fixed_below g (show i < max n (i+1) by omega) p
    exact ((nor i).monotone (h.next_mono g z (le_max_left n (i+1)))).trans
      (q.le.trans (le _))
  · apply Ordinal.iSup_le
    intro n
    have f := (mem_range_derivFamily nor).mp a.1.2 n
    exact (next_spec (nor n) z).2 ⟨a.1.1,_,f⟩

/-- Repeating the appended rows is the same as iterating the base change. -/
theorem Works.seq_eq (h : Works Φ) (s : Segment T) (l : 0 < X.length) (n : ℕ) :
    sequence (X++T (slot X)) (Φ.rows (slot X) (slot (X++T (slot X)))) n =
      X++Φ.op^[n] T (slot X) := by
  induction n with
  | zero => rw [sequence_zero]; rfl
  | succ n ih =>
    have g := slot_gt l
    have p := s.pos g
    rw [sequence_step,ih,Function.iterate_succ_apply',TailOp.op,h.iter_len,h.size,
      h.again _ _ _ g (by rw [slot_add]; omega),slot_add,List.append_assoc,Nat.add_assoc]

theorem Works.seq_block (h : Works Φ) (g : Kernel T F) (b : Tape X z) (e : (ω:O)^z = z)
    (l : 0 < X.length) (n : ℕ) :
    Tape (sequence (X++T (slot X)) (Φ.rows (slot X) (slot (X++T (slot X)))) n)
      (nextOf (Φ.on^[n] F) z) := by
  rw [h.seq_eq g.toSegment l]
  exact (h.support g n).step b e l

theorem Works.close_eq (h : Works Φ) (T : ℕ → Pat) (X : Pat) :
    X++Φ.diag.op T (slot X) =
      closeAt (X++T (slot X)) (Φ.rows (slot X) (slot (X++T (slot X)))) := by
  simp only [closeAt,TailOp.op,TailOp.diag,slot_add,List.length_append,h.size,List.append_assoc,Nat.add_assoc]

/-- **The diagonal over depth.**  Over any block the diagonal rows have rank the first value
above the starting rank in the diagonal range. -/
theorem Works.diag_takes (h : Works Φ) (g : Kernel T F) : Runs (Φ.diag.op T) (Φ.diag.on F) := by
  intro X z b e l
  have one := h.seq_block g b e l 1
  rw [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] at one
  rw [h.close_eq,h.next_diag g,←dyadic_subseq (h.next_mono g z)]
  exact Tape.close one (by rw [h.size]; exact h.pos) fun m => h.seq_block g b e l _

theorem Works.diag_segment (h : Works Φ) (g : Kernel T F) : Segment (Φ.diag.op T) := by
  have s := g.toSegment
  have split (j : ℕ) : Φ.diag.op T j =
      Φ.op T j ++ [nodeRow (j+(T j).length) (j+(T j).length+Φ.len)] := by
    simp only [TailOp.op,TailOp.diag,List.append_assoc]
  constructor
  · intro j w
    obtain ⟨R,e⟩ := s.head _ w
    unfold TailOp.op
    rw [e]
    exact ⟨_,rfl⟩
  intro j w c e l d
  have t := (h.jumps g).toSegment.shift j w c e l d
  have len : (T (j+d)).length = (T j).length := by rw [←s.shift j w c e l d,lift_len]
  rw [split,split,lift_append,t,len,
    lift_row (by omega : 3 ≤ c) (by omega : 3 ≤ j+(T j).length)
      (by omega : c ≤ j+(T j).length+Φ.len),
    sh,if_neg (by omega : ¬j+(T j).length < c)]
  congr 3 <;> omega

/-- **The diagonal of a sound tail change is a sound tail change.** -/
theorem Works.diag (h : Works Φ) : Works Φ.diag where
  pos := Nat.succ_pos _
  size j q := by simp [TailOp.diag,h.size]
  again j q d g l := by
    change liftAt q d (Φ.rows j q ++ [nodeRow q (q+Φ.len)]) =
      Φ.rows j (q+d) ++ [nodeRow (q+d) (q+d+Φ.len)]
    rw [lift_append,h.again j q d g l,
      lift_row (by omega : 3 ≤ q) (by omega : 3 ≤ q) (by omega : q ≤ q+Φ.len),
      sh,if_neg (lt_irrefl q)]
    congr 3; omega
  jumps {T F} g := by
    refine ⟨h.diag_segment g,isNormal_derivFamily _,?_,h.diag_takes g⟩
    intro x
    have f : F (Φ.diag.on F x) = Φ.diag.on F x :=
      derivFamily_fp (f := fun i : ℕ => Φ.on^[i] F) (i := 0) g.normal x
    rw [←f]
    exact g.eps _
  fixes {T F} g x := derivFamily_fp (f := fun i : ℕ => Φ.on^[i] F) (i := 0) g.normal x

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.Works.support
#print axioms LogicUnity.CrossRepo.RankLinked.Works.iter_len
#print axioms LogicUnity.CrossRepo.RankLinked.Works.range_step
#print axioms LogicUnity.CrossRepo.RankLinked.Works.range_anti
#print axioms LogicUnity.CrossRepo.RankLinked.Works.fixed_below
#print axioms LogicUnity.CrossRepo.RankLinked.Works.next_mono
#print axioms LogicUnity.CrossRepo.RankLinked.Works.next_diag
#print axioms LogicUnity.CrossRepo.RankLinked.Works.seq_eq
#print axioms LogicUnity.CrossRepo.RankLinked.Works.seq_block
#print axioms LogicUnity.CrossRepo.RankLinked.Works.close_eq
#print axioms LogicUnity.CrossRepo.RankLinked.Works.diag_takes
#print axioms LogicUnity.CrossRepo.RankLinked.Works.diag_segment
#print axioms LogicUnity.CrossRepo.RankLinked.Works.diag
