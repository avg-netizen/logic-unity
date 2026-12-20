import LogicUnity.CrossRepo.JointPinsClosureWindowCut
import LogicUnity.CrossRepo.JointPinsClosureWindowFinite

/-!
# Motion and fixation at the start of a finite reach interval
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

/-- A moving nonsuccessor outside the earlier reaches. -/
structure MovingPoint (q d a p c t δ b r u w v j : Ω) : Prop extends
    ShieldedWindow hreg q d a p c t δ b r u w v where
  within : j ≤ v
  roof : LiftableRoof u j
  active : AnyMotion (o) d j
  dense : ¬Step j

/-- The special case with individual tests at all earlier points. -/
structure MovingBase (q d a p c t δ b r u w v j : Ω) : Prop extends
    MovingPoint hreg q d a p c t δ b r u w v j where
  avoids : Avoids hreg d a p u w v j
  tested : ∀ z, u ≤ z → z < j → BlockThrough d u z j

variable (D : MovingPoint hreg q d a p c t δ b r u w v j)
include D

theorem MovingPoint.reached : Reach u j :=
  (D.reach hreg).lower D.roof.lt.le D.within

theorem MovingPoint.step_up (H : j ⋖ k) : Reach j k := by
  obtain ⟨_,M⟩ := D.active
  exact (next_iff H).mpr (mover_recurrent hreg D.stuck M
    (D.within.trans (D.upper hreg)) D.dense)

theorem MovingPoint.capped (R : Reach j k) : k ≤ v :=
  D.level.blocks ((JointPinsCoreHardWalls.reach_trans (D.reached hreg) R).param
    (D.start hreg)) (D.up hreg).le

theorem MovingPoint.stationary (g : j < k) (R : Reach j k) : ¬AnyMotion (o) d k := by
  intro M
  have I := D.capped hreg R
  have p := D.roof.lt
  exact p.ne' (D.unique M (I.trans D.inside) (D.start hreg) (p.trans g)
    ((D.reach hreg).lower (p.trans g).le I) ((D.start hreg).trans p) g R)

theorem MovingPoint.limits (A : ∀ z, u < z → z < j → ¬Step z → AnyMotion (o) d z)
    (R : FiniteLayer j k) (g : u < l) (h : l ≤ k)
    (N : ¬Step l) : AnyMotion (o) d l := by
  rcases lt_trichotomy l j with b|rfl|b
  · exact A _ g b N
  · exact D.active
  obtain ⟨n,P⟩ := R.lower b.le h
  cases n with
  | zero => exact (b.ne (iterSucc_zero.mp P)).elim
  | succ _ =>
    obtain ⟨_,_,L⟩ := P
    exact (N ⟨_,L⟩).elim

theorem MovingPoint.mark (e : E n x y) (s : i < n)
    (g : j ≤ x i) (R : Reach j (y i)) (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) j j := by
  classical
  have p := D.roof.lt
  have h := e.shape.right _ _ s le_rfl
  have z := (g.trans (e.shape.le _ s.le)).trans_lt h
  obtain ⟨A,L,J⟩ := D.input_mark hreg e s (p.le.trans g) (D.capped hreg R) M
  let B := {u,j,y i} ∪ A
  refine ⟨B,?_,?_⟩
  · intro x m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [p.trans z,z,h,L _ m]
  intro F f P I
  have U : u ∈ F := I (by simp [B])
  have K : j ∈ F := I (by simp [B])
  have Y : y i ∈ F := I (by simp [B])
  have W : Reach (f j) (f (y i)) := P.keep _ _ _ R (fun _ _ => ⟨K,Y⟩)
  rw [P.pin _ s.le Y] at W
  have X := (J _ _ P (fun _ m => I (by simp [B,m]))).trans_lt (P.mono _ U _ K p)
  exact le_of_not_gt fun k => D.roof.zero _ X k (W.lower k.le g)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.reached
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.step_up
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.capped
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.stationary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.limits
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.mark
