import LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitMovingWindow DotJointPinsReachLimitInputGraphCover
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j : Ω} {n i : ℕ} {x y : ℕ → Ω}

structure LandingFrontier (z d p : Ω) (x y : Ω) : Prop where
  frontier : ∃ m r, p ≤ m ∧ ChainActive z d m ∧ m ≤ x ∧ x < r ∧
    ReachParent m r ∧ Reach r y ∧
    (∀ v, x < v → v < r → ¬Reach v y)

include hreg in
/-- Above every earlier geometric cap, the last source on
the left reaching the actual output must remain active. An
inactive source would put both coordinates inside its earlier
quiet cap. -/
theorem high_right_roof_has_active_landing
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (H : ActualMove (o) d p j t δ n i x y) (High : t < y n) :
    LandingFrontier (o) d p (x i) (y i) := by
  classical
  obtain ⟨r,⟨XR,RY⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {r | x i < r ∧ Reach r (y i)} ⟨y i,H.move,reach_refl _⟩
  have PX := H.parent.trans_lt XR
  have PR := H.reach.lower PX.le (reach_le RY)
  have N : ¬ReachCofinal r r := by
    intro Q
    obtain ⟨a,Xa,AR,R⟩ := Q _ XR
    exact Min _ ⟨Xa,reach_trans R RY⟩ AR
  obtain ⟨m,PM,MR⟩ := reach_parent_of_gap hreg PR PX N
  have MX := le_of_not_gt (fun XM => Min _ ⟨XM,reach_trans MR.reach RY⟩ MR.lt)
  have Mj := MX.trans_lt H.left
  have Y := reach_trans MR.reach RY
  have M : ChainActive (o) d m := by
    rcases split_actual_input hreg U A D B PM Mj with W|⟨a,b,PA,Ma,Ab,Rb,Nb⟩
    · exact W
    have R := reach_trans Rb Y
    have bX := (reach_le Rb).trans MX
    have Bj := bX.trans_lt H.left
    have BN := no_step_of_reach R (bX.trans_lt H.move)
    obtain ⟨l,G⟩ := Earlier _ Bj BN _ Ma Ab
    have Lj : l < j := lt_of_not_ge fun W => A.gap _ (PA.trans_lt Ab.lt) Bj
      ((show Reach b l from G.top.1).lower Bj.le W)
    have Db := Ma.low.trans_lt Ab.lt
    exact (H.move.ne ((G.row.ordinary hreg Nb Db).quiet hreg U J Db Nb G.top
      (Lj.trans_le B) H.row H.bound H.index bX (G.top.2 R) (Lj.trans_le B |>.trans High))).elim
  exact ⟨m,r,PM,M,MX,XR,MR,RY,fun _ XV VR RV => Min _ ⟨XV,RV⟩ VR⟩

include hreg in
theorem high_move_inside_window_lands_on_step
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (H : ActualMove (o) d p j t δ n i x y) (High : t < y n) (Y : y i < j) :
    Step (y i) ∧ ∃ m, p ≤ m ∧ ChainActive (o) d m ∧ m ≤ x i ∧ ReachParent m (y i) := by
  obtain ⟨m,r,PM,M,MX,XR,MR,RY,_⟩ := high_right_roof_has_active_landing
    hreg U A D B J Earlier H High
  have rj := (reach_le RY).trans_lt Y
  have R : Step r := by
    by_contra N
    obtain ⟨_,G⟩ := Earlier _ rj N _ M MR
    rcases G.row H.row H.bound H.index (reach_le RY) H.inside RY H.baseMarked with ⟨_,E⟩|Escape
    · exact H.move.ne (E _ H.index.le XR.le)
    obtain ⟨a,L,P,No⟩ := Escape.unmarked
    exact H.noEscape ⟨Escape.step,Escape.active,a,L.trans rj.le,P,No⟩
  have Eq := (reach_le RY).eq_or_lt.resolve_right (fun X => no_step_of_reach RY X R)
  subst r
  exact ⟨R,m,PM,M,MX,MR⟩

include hreg in
theorem high_move_at_window_reaching_top_lands_on_step
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (Rt : Reach j t)
    (D : ChainActive (o) d p) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (H : ActualMove (o) d p j t δ n i x y) (High : t < x n) :
    y i < j ∧ Step (y i) ∧
      ∃ m, p ≤ m ∧ ChainActive (o) d m ∧ m ≤ x i ∧ ReachParent m (y i) := by
  have Y := H.high_internal hreg U A Rt D High
  exact ⟨Y,high_move_inside_window_lands_on_step
    hreg U A D (reach_le Rt) J Earlier H (High.trans_le (H.row.shape.le _ le_rfl)) Y⟩

#print axioms high_right_roof_has_active_landing
#print axioms high_move_inside_window_lands_on_step
#print axioms high_move_at_window_reaching_top_lands_on_step
end LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
