import LogicUnity.CrossRepo.JointPinsClosureRestoreMoving

/-!
# A finite terminal source can be compressed

If the source roof lies a finite distance above a rigid point q,
there are two cases. Either the entire input interval can be copied
below q, or its very last member can be sent to q while everything
earlier goes strictly below it. There is no restriction on the width.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsFiniteGapRigidity
variable {i : ℕ}

theorem finite_end_unmarked (e : E n x y) (k : x n < y n)
    (U : IterSucc m q (x n)) : ¬Marked (Response n x y E E) (y n) q q := by
  classical
  rintro ⟨A,L,M⟩
  have D := finite_interval U
  let B := A ∪ D.toFinset
  obtain ⟨f,H⟩ := e.respond B (by
    intro z h
    rcases Finset.mem_union.mp h with h|h
    exacts [L _ h,(D.mem_toFinset.mp h).2.trans_lt k])
  have V (z) (l : q ≤ z) (u : z ≤ x n) : z ∈ B :=
    Finset.mem_union_right _ (D.mem_toFinset.mpr ⟨l,u⟩)
  have fX := through_steps U H.mono V (M _ _ H Finset.subset_union_left)
  exact fX.not_gt (H.bound _ (V _ (iterSucc_le U) le_rfl))

include hreg in
theorem end_marker_system (e : E n x y) (k : x n < y n)
    (R : Reach q (x n)) (U : IterSucc m q (x n))
    (l : q ≤ b) (u : b < y n) (M : Marked (Response n x y E E) (y n) q b) :
    MarkerSystem (Response n x y E E) (y n) (x n) (o) q b (x n) := by
  have nz := (botElem_le hreg q).lt_of_ne fun z =>
    finite_end_unmarked e k U ⟨∅,by simp,fun _ _ _ _ => z.ge.trans (botElem_le hreg _)⟩
  exact ⟨nz,l,u,R,fun _ _ H =>
    ⟨H.mono,fun z _ l => (no_bottom hreg z l).elim,H.bound,H.keep⟩,
    fun _ _ H => response_bot hreg e H,fun _ _ H j => (H.bound _ j).le,M⟩

include hreg in
theorem end_compress (e : E n x y) (k : x n < y n)
    (I : InputRigid (o) q) (R : Reach q (x n)) (U : IterSucc m q (x n)) :
    Compresses (Response n x y E E) (y n) q (y n) ∨
    ∃ b, b ⋖ y n ∧ Marked (Response n x y E E) (y n) q b ∧
      Compresses (Response n x y E E) (y n) q b ∧ Motion (o) (y n) q b := by
  classical
  by_cases J : ∃ b, q ≤ b ∧ b < y n ∧ Marked (Response n x y E E) (y n) q b
  · obtain ⟨b,l,u,M⟩ := J
    have D := end_marker_system hreg e k R U l u M
    have N := finite_end_unmarked e k U
    obtain ⟨w,V⟩ := (D.dichotomy hreg I).resolve_left N
    exact .inr ⟨b,w,M,D.compress hreg I N V.1,V⟩
  left
  intro F L
  let A := insert q F
  have m : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' m
  have g : q ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have h : z < y n := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun d => d.trans_lt ((iterSucc_le U).trans_lt k)) (L _)
  have N : ¬ Marked (Response n x y E E) (y n) q z := fun Z => J ⟨_,g,h,Z⟩
  unfold Marked at N
  push Not at N
  obtain ⟨B,f,H,Y,V⟩ := N (insert z F) (by
    intro r d
    exact (Finset.mem_insert.mp d).elim (fun b => b.trans_lt h) (L _))
  have d : F ⊆ B := fun _ m => Y (Finset.mem_insert_of_mem m)
  refine ⟨B,f,H,d,?_⟩
  intro u m _
  have t : u ≤ z := A.le_max' _ (Finset.mem_insert_of_mem m)
  exact t.eq_or_lt.elim (fun t => (congrArg f t).trans_lt V)
    (fun t => (H.mono _ (d m) _ (Y (Finset.mem_insert_self _ _)) t).trans V)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.end_compress
