import LogicUnity.CrossRepo.JointPinsClosureSlideTop

/-!
# Compressing the inputs before a proper successor source

The predecessor q of a moved source p cannot be marked on any
earlier input. Once the moved input is included in the test,
all such images are bounded by q itself. This uses only the
reflexive reach of q. The conclusion applies at arbitrary roofs.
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

include hreg in
theorem prior_compress (e : E n x y) (j : i < n) (k : x i < y i)
    (I : InputRigid (o) q) (w : q ⋖ x i) :
    Compresses (Response n x y E E) (y n) q (y i) := by
  classical
  have r := e.shape.right _ _ j le_rfl
  have N := finite_unmarked e j k (iterSucc_one.mpr w)
  have nz := (botElem_le hreg q).lt_of_ne fun z =>
    N ⟨∅,by simp,fun _ _ _ _ => z.ge.trans (botElem_le hreg _)⟩
  let G := fun B f => Response n x y E E B f ∧ y i ∈ B
  have J : ¬Marked G (y n) q q := by
    rintro ⟨A,L,U⟩
    refine N ⟨insert (y i) A,?_,fun _ _ H Z => U _ _ ⟨H,Z (by simp)⟩
      (fun _ m => Z (by simp [m]))⟩
    exact fun _ m => (Finset.mem_insert.mp m).elim (fun b => b.trans_lt r) (L _)
  have D (z) (h : q ≤ z) (l : z < y i) : ¬Marked G (y n) q z := by
    intro P
    have K : MarkerSystem G (y n) (x n) (o) q z q :=
      ⟨nz,h,l.trans r,JointPinsCoreHardWalls.reach_refl _,
        fun _ _ H => ⟨H.1.mono,fun z _ l => (no_bottom hreg z l).elim,
          H.1.bound,H.1.keep⟩,fun _ _ H => response_bot hreg e H.1,
        fun _ _ H V => w.le_of_lt ((H.1.mono _ V _ H.2 l).trans_eq (H.1.pin _ j.le H.2)),P⟩
    exact J (K.interior hreg I l r)
  intro F L
  let A := insert q (F.filter (· < y i))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' m
  have v : q ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have l : z < y i := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt (w.lt.trans k)) (fun e => (Finset.mem_filter.mp e).2)
  have H := D z v l
  unfold Marked at H
  push Not at H
  obtain ⟨B,f,Y,Z,U⟩ := H (insert z F) (by
    intro t h
    exact (Finset.mem_insert.mp h).elim (fun e => e.trans_lt (l.trans r)) (L t))
  have V : F ⊆ B := fun _ m => Z (Finset.mem_insert_of_mem m)
  refine ⟨B,f,Y.1,V,?_⟩
  intro u h j
  have t : u ≤ z := A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,j⟩))
  rcases t.eq_or_lt with g|g
  · exact (congrArg f g).trans_lt U
  exact (Y.1.mono _ (V h) _ (Z (Finset.mem_insert_self _ _)) g).trans U

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.prior_compress
