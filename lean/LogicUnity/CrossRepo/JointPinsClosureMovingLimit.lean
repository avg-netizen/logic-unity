import LogicUnity.CrossRepo.JointPinsClosureMovingFinitePass

/-!
# The first limit past a controlled interval is liftable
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

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.cofinal_levels (Z : LayerEnd v j) (l : k < j) :
    ∃ s, FiniteLayer v s ∧ k ≤ s ∧ s < j ∧ PrefixLevel a s := by
  have g := max_lt Z.lt l
  have L := (Z.all _ g).resolve_left (le_max_left _ _).not_gt
  exact ⟨_,L,le_max_right _ _,g,D.tail_level hreg L⟩

theorem MovingInterval.clear_next (Z : LayerEnd v j) (l : k < j) : ¬Age a k j := by
  obtain ⟨s,_,h,u,L⟩ := D.cofinal_levels hreg Z l
  exact fun A => u.not_ge (L.blocks A h)

theorem MovingInterval.liftable (Z : LayerEnd v j) (k : j ≤ c) : LiftableRoof a j := by
  have B := D.band
  have U := D.stuck
  have G := ((D.start hreg).trans D.step.lt).trans_le D.age.le
  have X := G.trans Z.lt
  have t' := k.trans B.high
  have b' := t'.trans_lt U.base.bound
  refine ⟨X,?_,fun _ h v R => D.clear_next hreg Z v (R.param h)⟩
  intro n x y e Y i s g
  have V := Y.trans_lt b'
  have L (i) (s : i < n) := (e.shape.right _ _ s le_rfl).trans_eq Y
  have F (i) (s : i < n) (g : d ≤ y i) :=
    U.limit.floor e V s g ((L _ s).le.trans t')
  have W := D.first.1.le.trans g
  have A := row_system hreg e s D.first.lo ((U.limit.reach hreg U.lt.le).2.lower
    (F _ s W) ((e.shape.le _ s.le).trans ((L _ s).le.trans t')))
  obtain ⟨_,l',p'⟩ := Z.limit hreg (L _ s)
  have M := A.interior hreg (U.limit.rigid hreg U.lt U.base.bound) l' (p'.trans_eq Y.symm)
  have R (i) (h : i < n) (m : d ≤ y i) : x i = y i ∧ FixThrough d n x y := by
    obtain ⟨_,T,q,z,_⟩ := D.cofinal_levels hreg Z ((e.shape.le _ h.le).trans_lt (L _ h))
    exact D.tail_hold hreg (Z.lt.le.trans k) T (z.trans_le t') (fun _ y => (y.trans z).le.trans k)
      e (z.trans_eq Y.symm) V h (F _ h m) q M
  intro h m
  rcases m.eq_or_lt with rfl|m
  · refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
    intro P
    obtain ⟨y',Q⟩ := R _ s W
    have w := g.trans_eq y'.symm
    have K := ((D.r_le hreg).trans D.age.le).trans_lt Z.lt
    have H := B.post_promote_aux hreg U D.prior D.first D.next D.layer.lt e V
      (K.trans_eq Y.symm) s w (.inr (Y.le.trans k)) ((L _ s).le.trans k) Q
    have E := H.age e (w.trans_lt (e.shape.left _ _ s le_rfl))
    exact D.clear_next hreg Z (P.trans_eq Y) (Y ▸ E)
  rcases lt_or_ge (y h) d with b'|b'
  · have j' : h < i := by
      by_contra! u
      rcases u.eq_or_lt with rfl|u
      exacts [b'.not_ge W,b'.not_ge (W.trans (e.shape.right _ _ u m.le).le)]
    exact U.limit.prior e V s W ((L _ s).le.trans t') j' b'
  exact (R _ m b').1

theorem MovingInterval.next_limit_motion (Z : LayerEnd v j)
    (M : AnyMotion (o) d k) (l : j ≤ k) (h : k ≤ c) : AnyMotion (o) d j := by
  have L := D.liftable hreg Z (l.trans h)
  have T := L.terminal (Reach.lower D.band.top.1 (L.lt.le.trans l) h) l
  obtain ⟨_,R⟩ := M
  exact T.pull_motion hreg l R (D.first.1.trans L.lt)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.cofinal_levels
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.clear_next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.liftable
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.next_limit_motion
