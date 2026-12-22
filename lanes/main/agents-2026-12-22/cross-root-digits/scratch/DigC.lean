import DigA

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open RawFrozenSuffixCopy RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA6.BlockAmplification RawIsolatedProduct
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q U V W X D B : Pat} {a b c v x y : O}
variable {n : ℕ} {ss : List Step} {pre ds : Digits} {lt : List Step → Bool} {s t : DState}

/-! ## The copies at an initial node -/

theorem Good.copy (h : Good T n x s v b y) (e : s.block = initial D) (k : Block D c) (j : ℕ) :
    cwalk (family T n) (copyWalk s D j) = some (tapeOf (s.pre++[(D,j+1)]) D) := by
  let L := Above.leaf++D
  have pos : 0 < L.length := by simp [L,Above.leaf]
  have bd := valid_suffix_bounds k.powered.ok rfl (show base.length+1=3 by decide)
  have eqN : stem ++ initial D = (base++L)++[nodeRow 3 (slot D)] := by
    simp only [stem,initial,L,List.append_assoc]
  have tag : Raw.case (stem++initial D) = .limit := by rw [eqN]; exact case_node L 3 _
  have q : ∀ m, rawStep (stem++initial D) m = some (base++reps L (2^(m+1))) := by
    intro m
    rw [rawStep,tag,eqN]
    simpa only [reps,RawTransientClosure.layout_copies 3 L pos bd] using
      (E_suffix (U:=base) (B:=L) (h:=3) rfl le_rfl pos bd (slot D) (m+1))
  have B := h.fits.body
  have K := Body.ofBlock h.block
  have q' : rawStep (base++(Above.leaf++s.block)) (Nat.log2 (j+2)) =
      some (base++reps L (2^(Nat.log2 (j+2)+1))) := by
    rw [e]
    simpa only [stem,List.append_assoc] using q (Nat.log2 (j+2))
  obtain ⟨Z,z,r,_⟩ := lift_call B.valid B.stable K.valid K.isolated q'
  obtain rfl := List.append_cancel_left z
  have w : cwalk (family T n) (s.walk++[.call (Nat.log2 (j+2))]) =
      some (base++Above.stack (sumRows s.pre) (reps L (2^(Nat.log2 (j+2)+1)))) := by
    refine walk_snoc h.walk ?_
    rw [cstep,tapeOf,stack_eq,stack_eq]
    exact r
  have big : j+2 < 2^(Nat.log2 (j+2)+1) := Nat.lt_log2_self
  have len : ∀ m, (reps L m).length = (D.length+1)*m := by
    intro m
    rw [RawTransientClosure.copies_len]
    simp [L,Above.leaf]
  have cutn : (tapeOf (s.pre++[(D,j+1)]) D).length =
      2+(sumRows s.pre).length+(D.length+1)*(j+2) := by
    rw [tape_copy_two,List.length_append,stack_len,len,show base.length=2 from rfl]
    omega
  have step := cut_prefix (P:=base++Above.stack (sumRows s.pre) (reps L (2^(Nat.log2 (j+2)+1))))
    (Q:=tapeOf (s.pre++[(D,j+1)]) D) (k:=2+(sumRows s.pre).length+(D.length+1)*(j+2)) (by
      rw [tape_copy_two]
      refine (List.prefix_append_right_inj base).mpr ?_
      obtain ⟨Y,y⟩ := copies_mono big.le 3 L
      refine ⟨Lift (sumRows s.pre).length Y,?_⟩
      rw [show reps L (2^(Nat.log2 (j+2)+1)) = reps L (j+2)++Y from y.symm]
      simp [Above.stack,Lift,L]) cutn (by omega) (by
      rw [List.length_append,stack_len,len,show base.length=2 from rfl]
      have := (Nat.mul_lt_mul_left (Nat.succ_pos D.length)).mpr big
      simp only [Nat.succ_eq_add_one] at this
      omega)
  have := walk_snoc w step
  rwa [List.append_assoc] at this

end LogicUnity.CrossRepo.RoadCrossRoot.Walk
