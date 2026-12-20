import LogicUnity.CrossRepo.JointPinsClosurePinBlock

/-!
# Testing the moving point immediately below a common reach maximum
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
variable (T : ClusterTests d p j c) (M : AnyMotion (botElem hreg) d j)
include U D T M hreg

/-- A moving predecessor of the common maximum can be included in
the tests below the outer bound. No isolation of this point is needed. -/
theorem ClusterTests.before_last (H : AnyMotion (o) d v) (h : j < v) (K : v ⋖ k)
    (V : IsGreatest {z | Reach j z} k) : AnchoredBefore d p v c := by
  classical
  have Z := T.low V.1
  have Q := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans D.low).le D.bound) V.1)
  obtain ⟨b,g,r,B,Y,W,S'⟩ := D.near hreg U M T.smaller V
  obtain ⟨u,x,G,N,A⟩ := T.earlier _ g r B
  obtain ⟨L,L',F'⟩ := S'
  let P' := {o,d,b,v,k} ∪ (G ∪ L)
  apply ClusterBound.anchor _ (K.lt.trans Z)
  refine ⟨P',?_,?_⟩
  · intro z m
    have s := K.lt.trans Z
    simp only [P',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [H.choose_spec.lo.trans (H.choose_spec.1.trans s),H.choose_spec.1.trans s,
      r.trans (h.trans s),s,Z,(N _ m).trans_lt x,(L' _ m).trans_lt Z]
  intro F s f I P fd fp
  apply le_of_not_gt
  intro fv
  have O : o ∈ F := I (by simp [P'])
  have d' : d ∈ F := I (by simp [P'])
  have b' : b ∈ F := I (by simp [P'])
  have v' : v ∈ F := I (by simp [P'])
  have k' : k ∈ F := I (by simp [P'])
  have fb := A (fun _ m => I (by simp [P',m])) P fd fp
  have fk := F' (fun _ m => I (by simp [P',m])) P (fd.trans g.le) fb
  have R : Reach b k := W.1
  have fR : Reach (f b) (f k) := P.keep _ _ _ R (fun _ _ => ⟨b',k'⟩)
  have s := P.mono _ b' _ v' (r.trans h)
  have e := W.2 (reach_trans (R.lower fb (s.trans (fv.trans K.lt)).le) fR)
  have X := (H.choose_spec.trim K).map P O d' v' k'
  rw [P.fix _ O H.choose_spec.lo] at X
  have B' := fb.trans_lt s
  have Y' := (fv.trans K.lt).le.trans Q
  have V' := (e.trans Q).trans_lt U.base.bound
  have Z' := Y X.2 V' (i:=1) (by decide) B'.le Y'
    (R.lower B'.le (fv.trans K.lt).le)
  have E' := QuietObstruction.exceptional hreg U X.2 V' (i:=1) (by decide)
    (T.base.trans (g.le.trans B'.le)) Y'
    (fun a => X.1.ne ((Z' a).2 1 (by decide) (fd.trans g.le)))
  exact (U.immediate hreg E'.motion).2 fv (K.lt.trans_le fk)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.before_last
