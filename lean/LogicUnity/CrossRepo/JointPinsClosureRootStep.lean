import LogicUnity.CrossRepo.JointPinsClosureRootLift

/-!
# Transfer to the next moving point using only tested endpoints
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
variable (D : MovingPoint hreg q d a p c t δ b r u w v j)
variable (A : EarlierRoots hreg q d a p c t δ b r u w v j)
include D A

theorem MovingPoint.guard_low (H : j ⋖ k) (e : E n x y) (K : k < y n)
    (b : y n < δ) (R : ∀ z < y n, j ≤ z → Reach j z) (s : i < n) (Y : d ≤ y i) :
    Marked (Response n x y E E) (y n) d d ∧ (x i < j → x i = y i) := by
  classical
  have h := e.shape.right _ _ s le_rfl
  have V := (show y i ≤ v from (lt_or_ge (y i) j).elim
    (fun m => m.le.trans D.within) (fun m => D.capped hreg (R _ h m)))
  have B := V.trans (D.upper hreg)
  have P := D.stuck.limit.floor e b s Y B
  have X := e.shape.le _ s.le
  have A' := row_system hreg e s D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower P (X.trans B))
  have L (z) (p : z < y n) (M : AnyMotion (o) d z) : ∃ r, z < r ∧ r < y n := by
    have q := le_of_not_gt fun t => D.stationary hreg t (R _ p t.le) M
    exact ⟨_,q.trans_lt H.lt,K⟩
  have M := (A'.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt
    D.stuck.base.bound)).resolve_right (by
      rintro ⟨Q,M⟩
      obtain ⟨_,p,h⟩ := L _ Q.lt ⟨_,M⟩
      exact Q.2 p h)
  refine ⟨M,?_⟩
  intro p
  have Z := H.lt.trans K
  rcases lt_or_ge (x i) u with g|g
  · obtain ⟨_,m,_,l,E,_⟩ := D.shields _ g
    exact (E.hold e (l.trans (D.roof.lt.trans Z)) b s P m M).1
  · have W := (le_of_not_gt (D.step.2 D.roof.lt)).trans_lt Z
    obtain ⟨_,N⟩ := D.active
    have V' := D.within.trans D.inside
    have T := D.band.pre_guard hreg
      (D.band.pair_guard hreg D.first D.unique (N.trim H) (D.start hreg)
        D.roof.lt V' (D.reached hreg)) (D.start hreg) D.roof.lt.le V' H.le
    obtain ⟨C',D',J⟩ := T
    have T' : InputGuard d a u k (x i) := ⟨C',D',fun _ I _ _ P m =>
      J _ I _ _ P (m.trans (p.le.trans V'))⟩
    exact A.fixed hreg D.toShieldedWindow D.roof.zero D.within e b Z.le (.inl Z)
      W s V g p ⟨_,K,T'⟩ M

theorem MovingPoint.guard_high (H : j ⋖ k) (e : E n x y) (K : k < y n)
    (b : y n < δ) (R : ∀ z < y n, j ≤ z → Reach j z) (s : i < n) (Y : j ≤ y i) :
    Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ k → x m = y m := by
  have J := D.motion.1.le.trans (D.roof.lt.le.trans Y)
  obtain ⟨M,L⟩ := D.guard_low hreg A H e K b R s J
  have X := le_of_not_gt fun g => g.not_ge (Y.trans_eq (L g).symm)
  have h := e.shape.right _ _ s le_rfl
  have V := D.capped hreg (R _ h Y)
  have B := V.trans (D.upper hreg)
  have Q := D.mark hreg e s X (R _ h Y) M
  refine ⟨Q,?_⟩
  intro m r p
  rcases lt_or_ge (x m) j with v|v
  · have a := r.lt_of_ne fun q => by
      subst m
      exact v.not_ge (X.trans (e.shape.left _ _ s le_rfl).le)
    rcases lt_or_ge (y m) d with l|l
    · have q : m < i := by
        by_contra! j'
        rcases j'.eq_or_lt with rfl|j'
        exacts [l.not_ge J,l.not_ge (J.trans (e.shape.right _ _ j' r).le)]
      exact D.stuck.limit.prior e b s J B q l
    exact (D.guard_low hreg A H e K b R a l).2 v
  exact marked_finite e Q r (((FiniteLayer.base j).next H).lower v p)

theorem MovingPoint.controlled :
    ControlledBase hreg q d a p c t δ b r u w v j :=
  ⟨D,fun _ => A.bound hreg D.toShieldedWindow D.roof.zero D.within,
    fun {_ _ _ _ _} => D.guard_high hreg A⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.guard_low
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.guard_high
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingPoint.controlled
