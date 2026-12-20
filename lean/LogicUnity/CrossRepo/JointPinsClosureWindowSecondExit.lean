import LogicUnity.CrossRepo.JointPinsClosureWindowSecond

/-!
# An active second limit or a restart with a last moving input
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
variable {u' w' : Ω}
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.before_second_exit (N : Motion (o) w' d u') (V : u' ≤ v)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ u')
    (Z : ∀ j ≤ u', ¬SecondLimit u j) :
    ShieldedExit hreg q d a p c t δ b r u w v u' w' := by
  have G := J _ ⟨_,D.motion⟩ (D.up hreg).le
  rcases G.eq_or_lt with g|g
  · subst u'
    have E := le_antisymm (le_of_not_gt (D.step.2 N.hi))
      (le_of_not_gt ((D.stuck.immediate hreg N).2 D.motion.hi))
    subst w'
    exact D.same_exit hreg J
  have L := D.stuck.immediate hreg N
  have H {j} (h : u ≤ j) (l : j ≤ u') := D.through_limits hreg N V h l (fun _ m => Z _ (m.trans l))
  have k := V.trans D.inside
  have Q := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique N (D.start hreg) g k
      ((D.reach hreg).lower g.le V))
    (D.start hreg) g.le k N.hi.le
  refine D.immediate_exit g.le N V (fun M => J _ M)
    ((H g.le le_rfl).1.gate D.motion.1 G L) (fun h k => (H h k).1) ?_ ?_
  · intro j _
    obtain ⟨A,B,T⟩ := Q
    exact ⟨A,B,fun _ I _ _ P m => T _ I _ _ P (m.trans (min_le_right _ _))⟩
  intro l F f P O X A U W m p
  obtain ⟨s,T⟩ := D.skips hreg P O X A U W m p
  exact le_of_not_gt fun h => T (before_second_ends s (Z _ (L.le_of_lt h)))

omit D in
/-- A candidate for the first accumulation of non-successor inputs. All
lower points of the interval have a moving input at or above them. -/
def ActiveTo (d u v j : Ω) :=
  ∀ z, u ≤ z → z < j → ∃ x, z < x ∧ x ≤ v ∧ AnyMotion (o) d x

theorem ShieldedWindow.closed_limit (A : ActiveTo hreg d u v j) (G : u < j) (K : j ≤ v)
    (H : ∀ z < j, ¬SecondLimit u z)
    (L : ∀ z < j, ∃ p, z < p ∧ p < j ∧ AnyMotion (o) d p) :
    AnyMotion (o) d j := by
  have T : LiftableRoof u j := by
    refine D.lift_inside hreg G K ?_ (fun _ g h => before_second_ends g (H _ h)) ?_
    · intro z h
      obtain ⟨_,p,k,_⟩ := L _ h
      exact ⟨_,p,k⟩
    intro z g h
    obtain ⟨_,s,t,_,M⟩ := A _ g h
    exact (D.through_limits hreg M t g s.le (fun _ m => H _ (m.trans_lt h))).1
  exact T.flat.motion hreg ((D.reach hreg).lower G.le K) D.first.lo D.motion.1.le G L

theorem ShieldedWindow.exit_or_second :
    (∃ u' w', ShieldedExit hreg q d a p c t δ b r u w v u' w') ∨
    ∃ j, j ≤ v ∧ SecondLimit u j ∧ (∀ z < j, ¬SecondLimit u z) ∧ ActiveTo hreg d u v j := by
  let T := {j | j ≤ v ∧ AnyMotion (o) d j}
  have H : v ∈ upperBounds T := fun _ h => h.1
  obtain ⟨j,J,N⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds T) ⟨_,H⟩
  have k := le_of_not_gt (N _ H)
  have G : u ∈ T := ⟨(D.up hreg).le,_,D.motion⟩
  have W (z) (g : z < j) : ∃ y, z < y ∧ y ≤ v ∧ AnyMotion (o) d y := by
    have L : ¬∀ y ∈ T, y ≤ z := fun V => N z (show z ∈ upperBounds T from
      fun y m => V y m) g
    push Not at L
    obtain ⟨y,V,m⟩ := L
    exact ⟨_,m,V⟩
  by_cases B : ∃ z ≤ j, SecondLimit u z
  · obtain ⟨z,⟨l,M⟩,P⟩ := (@wellFounded_lt Ω _ _).has_min
      {z | z ≤ j ∧ SecondLimit u z} B
    exact .inr ⟨_,l.trans k,M,fun _ h Z => P _ ⟨h.le.trans l,Z⟩ h,
      fun _ _ s => W _ (s.trans_le l)⟩
  push Not at B
  have K : j ∈ T := by
    by_contra X
    apply X
    refine ⟨k,D.closed_limit hreg (fun _ _ => W _) ((J G).lt_of_ne fun e => X (e ▸ G))
      k (fun _ h => B _ h.le) ?_⟩
    intro z g
    obtain ⟨y,p,q,V⟩ := W _ g
    have A : y ∈ T := ⟨q,V⟩
    exact ⟨_,p,(J A).lt_of_ne (fun e => X (e ▸ A)),V⟩
  obtain ⟨w',Q⟩ := K.2
  exact .inl ⟨_,_,D.before_second_exit hreg Q k (fun _ V m => J ⟨m,V⟩) B⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.before_second_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.closed_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.exit_or_second
