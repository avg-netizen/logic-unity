import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.PointerCoverDepth
import LogicUnity.CrossRepo.BOPathArityDerivative
import LogicUnity.CrossRepo.BOPathProjectionDichotomy

namespace LogicUnity.CrossRepo.RoadRankA
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction (allRankSup)
open BOPath.Projection (stableSup)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {X : Pat} {z : O}

/-- The six rows one base change appends at row `q`, for a block that starts at row `j`. -/
def tail (j q : ℕ) : Pat :=
  [back j q, nodeRow j (q+1), readAt j q (q+2), nodeRow j (q+3), readAt j (q+2) (q+4),
    nodeRow j (q+5)]

theorem large_tail (T : ℕ → Pat) (j : ℕ) :
    largeRows T j = T j ++ tail j (j+(T j).length) := by
  simp [largeRows,capStep,movePosition,BOPath.Above.Product.attach,atBlock,extendBy,
    Product.placed,Product.relabel,pairAt,arityPair,tail,add_assoc]

theorem lifted_succ (T : ℕ → Pat) (n : ℕ) : lifted T (n+1) = largeRows (lifted T n) :=
  Function.iterate_succ_apply' _ _ _

theorem lifted_len (T : ℕ → Pat) (n j : ℕ) : (lifted T n j).length = (T j).length+6*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lifted_succ,largeRows_len,ih]; omega

theorem tail_lift {j q : ℕ} (g : 4 < j) (h : j < q) (d : ℕ) :
    liftAt q d (tail j q) = tail j (q+d) := by
  have a : sh q d j = j := if_pos h
  have e (i : ℕ) : sh q d (q+i) = q+i+d := if_neg (by omega)
  have e0 : sh q d q = q+d := if_neg (by omega)
  have s3 : sh q d 3 = 3 := if_pos (by omega)
  have s4 : sh q d 4 = 4 := if_pos (by omega)
  have s0 : sh q d 0 = 0 := if_pos (by omega)
  have s1 : sh q d 1 = 1 := if_pos (by omega)
  have s2 : sh q d 2 = 2 := if_pos (by omega)
  have j0 : j ≠ 0 := by omega
  simp only [liftAt,tail,List.map_cons,List.map_nil,mapRow,back,readAt,nodeRow,if_neg j0,
    a,e,e0,s0,s1,s2,s3,s4,add_assoc]
  simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and]
  omega

/-- Repeating the six rows is the same as iterating the base change. -/
theorem seq_eq (s : Segment T) (l : 0 < X.length) (n : ℕ) :
    sequence (X++T (slot X)) (tail (slot X) (slot (X++T (slot X)))) n =
      X++lifted T n (slot X) := by
  induction n with
  | zero => rw [sequence_zero]; rfl
  | succ n ih =>
    have g := slot_gt l
    rw [sequence_step,ih,lifted_succ,large_tail,lifted_len,
      tail_lift g (by rw [slot_add]; have := s.pos g; omega),slot_add]
    simp [tail,List.append_assoc,add_assoc,Nat.mul_comm]

/-- Every positive number of repetitions is a block, of rank the next point of the
corresponding iterated base change. -/
theorem seq_block (g : Jumps T F) (h : Block X z) (e : (ω:O)^z = z) (l : 0 < X.length) (n : ℕ) :
    Block (sequence (X++T (slot X)) (tail (slot X) (slot (X++T (slot X)))) (n+1))
      (nextOf (stage F (n+1)) z) := by
  rw [seq_eq g.toSegment l,lifted_succ,stage_succ]
  exact (support g n).large.step h e l

/-- The diagonal tape: the block, one base change, and a limit row whose parent is the first
row of that base change. -/
def diagAt (T : ℕ → Pat) (X : Pat) : Pat :=
  closeAt (X++T (slot X)) (tail (slot X) (slot (X++T (slot X))))

/-- **The diagonal over depth.**  One limit row closes all finite iterates of the base change. -/
theorem diag_block (g : Jumps T F) (h : Block X z) (e : (ω:O)^z = z) (l : 0 < X.length) :
    Block (diagAt T X) (⨆ m : ℕ, nextOf (stage F (2^(m+1))) z) := by
  have one := seq_block g h e l 0
  rw [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] at one
  refine Block.close one (by simp [tail]) fun m => ?_
  have p : 2^(m+1) = (2^(m+1)-1)+1 := by have := Nat.one_le_two_pow (n:=m+1); omega
  rw [p]
  exact seq_block g h e l _

theorem next_ceiling (F : O → O) (n : ℕ) :
    nextOf (stage F (n+1)) coreBound = ceilingAt (stage F n) := by
  rw [stage_succ]; rfl

theorem diag_sup (g : Jumps T F) :
    (⨆ m : ℕ, nextOf (stage F (2^(m+1))) coreBound) = height F := by
  refine le_antisymm (Ordinal.iSup_le fun m => ?_) (Ordinal.iSup_le fun n => ?_)
  · have p : 2^(m+1) = (2^(m+1)-1)+1 := by
      have := Nat.one_le_two_pow (n:=m+1); omega
    rw [p,next_ceiling]
    exact Ordinal.le_iSup (fun n => ceilingAt (stage F n)) _
  · have q : n+1 ≤ 2^(n+1) := Nat.lt_two_pow_self.le
    have p : 2^(n+1) = (2^(n+1)-1)+1 := by omega
    refine ((ceiling_strict g).monotone (show n ≤ 2^(n+1)-1 by omega)).trans ?_
    have t := Ordinal.le_iSup (fun m : ℕ => nextOf (stage F (2^(m+1))) coreBound) n
    rwa [p,next_ceiling] at t

/-- The tape of rank `H`. -/
def peak (T : ℕ → Pat) : Pat := stem++diagAt T factorRows

theorem peak_block (g : Jumps T F) : Block (diagAt T factorRows) (height F) := by
  have h := diag_block g factor_block core_power (by decide)
  rwa [diag_sup g] at h

theorem peak_valid (g : Jumps T F) : Valid (peak T) := (peak_block g).root.valid
theorem peak_stable (g : Jumps T F) : Stable (peak T) := (peak_block g).root.stable
theorem peak_rank (g : Jumps T F) : HasRankRaw (peak T) (height F) := (peak_block g).rank

/-- **`H` is attained** by a valid stable ranked tape, and by no Mixed diagram. -/
theorem attained (g : Jumps T F) :
    (∃ P, Valid P ∧ Stable P ∧ HasRankRaw P (height F)) ∧ ∀ p : Mixed, p.rank F < height F :=
  ⟨⟨_,peak_valid g,peak_stable g,peak_rank g⟩,Mixed.below_height g⟩

/-- **`H < U`**, with a whole `ε₀` block of room. -/
theorem stable_room (g : Jumps T F) : height F+ε₀ ≤ stableSup :=
  BOPath.Projection.extend_stable (peak_valid g) (peak_stable g) (peak_rank g)

theorem below_stable (g : Jumps T F) : height F < stableSup :=
  BOPath.Projection.below_stable (peak_valid g) (peak_stable g) (peak_rank g)

/-- **`R ≠ H`**: the Mixed language is not cofinal in the valid ranked tapes. -/
theorem below_all (g : Jumps T F) : height F < allRankSup :=
  (below_stable g).trans_le BOPath.Projection.stable_below

theorem all_room (g : Jumps T F) : height F+ε₀ ≤ allRankSup :=
  (stable_room g).trans BOPath.Projection.stable_below

/-- At the epsilon base the tape is these seventeen rows: the sixteen rows of `large_tape`
(rank `H₀`) and one limit row with parent 11. -/
theorem peak_rows : peak epsStep =
    [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),
      ([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),
      ([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),
      ([3,4,9,13,15,16],3),([0,1,2,9,16,17],3),([0,1,2,11,17,18],3)] := by decide

theorem epsilon_peak :
    Valid (peak epsStep) ∧ Stable (peak epsStep) ∧
      HasRankRaw (peak epsStep) (height fun x => ε_ x) :=
  ⟨peak_valid epsilon_jump,peak_stable epsilon_jump,peak_rank epsilon_jump⟩

end LogicUnity.CrossRepo.RoadRankA

#print axioms LogicUnity.CrossRepo.RoadRankA.diag_block
#print axioms LogicUnity.CrossRepo.RoadRankA.attained
#print axioms LogicUnity.CrossRepo.RoadRankA.stable_room
#print axioms LogicUnity.CrossRepo.RoadRankA.below_all
#print axioms LogicUnity.CrossRepo.RoadRankA.peak_rows
#print axioms LogicUnity.CrossRepo.RoadRankA.epsilon_peak
