import LogicUnity.CrossRepo.JointPinsClosureMovingTail

/-!
# Every finite remainder yields a passage with recurrent control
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

theorem MovingInterval.tail_lt (C' : v ≤ c) (g : v < t) (L : FiniteLayer v j)
    (h : j ≤ t) (wide : ∀ z < j, z ≤ c) : j < t := by
  refine h.lt_of_ne ?_
  intro J
  subst j
  have U := D.stuck
  have X := U.moving
  unfold FixedBetween at X
  push Not at X
  obtain ⟨n,x,y,e,k,K,i,s,l,b',N⟩ := X
  have w := U.base.proper _ _ _ e K _ s (U.limit.1.trans l).le b'
  have m := (e.shape.le _ s.le).lt_of_ne N
  obtain ⟨z,_⟩ := U.minimal.local_lower hreg U.base e k K s (U.limit.1.trans l) m w
  have P := row_system hreg e s D.first.lo
    ((U.limit.reach hreg U.lt.le).2.lower l.le b')
  have M := P.interior hreg (U.limit.rigid hreg U.lt U.base.bound) z
    (k.trans_le (e.shape.le _ le_rfl))
  have i' := max_lt g (m.trans z)
  exact N (D.tail_hold hreg C' (L.lower (le_max_left _ _) i'.le) i'
    (fun _ h => wide _ (h.trans i')) e (i'.trans (k.trans_le (e.shape.le _ le_rfl)))
    K s l.le (le_max_right _ _) M).1

theorem MovingInterval.tail_pass (C' : v ≤ c) (g : v < t)
    (Z : Motion (o) l d s') (G : u ≤ s') (V : s' ≤ c)
    (H : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ s')
    (L : FiniteLayer v j) (L' : l ≤ j)
    (P : c < j → s' = c ∧ l = j) :
    c = t ∧ Passage d a j t δ ∧ RecurrentActions a j := by
  have E := D.stuck.immediate hreg Z
  have X := (V.trans D.band.high).lt_of_ne fun e => D.stuck.no_top hreg (e ▸ Z)
  have W (z) (h : z < j) : z ≤ c := by
    rcases le_or_gt j c with p|p
    · exact h.le.trans p
    obtain ⟨y,k⟩ := P p
    exact (E.le_of_lt (h.trans_eq k.symm)).trans_eq y
  have Y : j ≤ t := by
    rcases le_or_gt j c with p|p
    · exact p.trans D.band.high
    exact (P p).2.ge.trans (le_of_not_gt (E.2 X))
  have y := D.tail_lt hreg C' g L Y W
  have Q : ControlledEnd hreg q d a p c t δ s' l j :=
    ⟨D.band,D.stuck,D.prior,D.least,D.first,(D.start hreg).trans_le G,E,Z,H,
      L',Y,P,D.tail_level hreg L,D.extend_guard hreg C' L Z G V L',
      fun e h b i => D.tail_hold hreg C' L y W e h b i⟩
  obtain ⟨h,R⟩ := Q.total hreg
  exact ⟨h,R,(D.open_actions hreg).extend L⟩

theorem MovingInterval.finite_pass (C' : v ≤ c) (g : v < t)
    (J : ∃ z, NearLayer v z ∧ ∀ x, AnyMotion (o) d x → x ≤ c → x ≤ z) :
    c = t ∧ Passable RecurrentActions d t δ := by
  obtain ⟨z,Y,T⟩ := J
  by_cases M : ∀ x, AnyMotion (o) d x → x ≤ c → x ≤ u
  · obtain ⟨W,R,A⟩ := D.tail_pass hreg C' g D.motion le_rfl D.low M
      (FiniteLayer.base _) D.age.le (fun h => (h.not_ge C').elim)
    exact ⟨W,_,_,R,.inr A⟩
  push Not at M
  obtain ⟨x,F,k,h⟩ := M
  have xu := D.before hreg F h
  let S' := {x | AnyMotion (o) d x ∧ x ≤ c}
  have U : z ∈ upperBounds S' := fun _ i => T _ i.1 i.2
  obtain ⟨m,W,P⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds S') ⟨_,U⟩
  have xm := W (show x ∈ S' from ⟨F,k⟩)
  have z' := le_of_not_gt (P _ U)
  have l := xu.trans_le xm
  have G := (Y.down z').resolve_left l.not_gt
  have E : m ∈ S' := by
    obtain ⟨n,G⟩ := G
    cases n with
    | zero => exact (l.ne (iterSucc_zero.mp G)).elim
    | succ n =>
      obtain ⟨s,_,p⟩ := G
      by_contra N
      exact P s (show s ∈ upperBounds S' from fun _ i =>
        p.le_of_lt ((W i).lt_of_ne fun e => N (e ▸ i))) p.lt
  obtain ⟨⟨w',Q⟩,V⟩ := E
  have A := D.stuck.immediate hreg Q
  obtain ⟨R,B,N⟩ := D.tail_pass hreg C' g Q (h.le.trans xm) V
    (fun _ j k => W ⟨j,k⟩) (G.next A) le_rfl
    (fun h => ⟨le_antisymm V (A.le_of_lt h),rfl⟩)
  exact ⟨R,_,_,B,.inr N⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.tail_lt
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.tail_pass
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.finite_pass
