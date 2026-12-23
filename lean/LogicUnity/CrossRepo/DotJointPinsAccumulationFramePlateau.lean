import LogicUnity.CrossRepo.DotJointPinsAccumulationFrameTransition

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFramePlateau

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
open DotJointPinsAccumulationDeepFrontier DotJointPinsAccumulationHorizon
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationFrameShield DotJointPinsAccumulationFrameTransition
open DotJointPinsAccumulationFrameLimit

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h : Ω}

theorem gap_has_bad_frame (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ r h, δ ≤ Subtype.val (iterCore hreg 1) ∧
      LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧ BadFrame hreg q d t δ r h := by
  obtain ⟨q,d,t,δ,r,h,a,w,k,c,hδ,J,U,Prior,Fail,PB,Max,G,NA,Mr,Ma,I,Early,Rows,D,ch⟩ :=
    gap_has_proper_inner_pocket hreg Gap
  have Outer := (first_fixed_base_level_at_horizon hreg G NA).1.2
  have Seed := proper_pocket_through hreg U J PB G Mr Ma D ch Outer Early Rows I.origins
  obtain ⟨s,_,_,P,_⟩ := maximal_proper_pocket_cut hreg U PB G Mr Max NA Seed
  have N : ¬IncomingPin d r := by
    rintro ⟨b,Pb⟩
    exact (lt_irrefl r) (PB.closed Pb.low Pb.lt Pb.reach)
  exact ⟨q,d,t,δ,r,h,hδ,J,U,Prior,Fail,PB.low,⟨G.row.plain hreg N G.parent.no_cofinal,N⟩,
    PlainPrior.base hreg PB,⟨d,G⟩,Mr,absolute_outside_guard Outer,
    (fun {_ _ _ _} e V R => PB.fixed e V R.le), initial_bad_shield hreg U PB G Mr Max Outer,⟨s,P⟩⟩

theorem bad_frames_accumulate (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (No : ¬PathSuccess (o) q d t δ) (F : BadFrame hreg q d t δ r h) :
    ∃ a b, d < a ∧ a < b ∧ b ≤ h ∧ b ≤ t ∧ IsGreatest {v | Reach a v} b ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a ∧
      FrameBefore d a δ ∧ OutsideGuard d a b δ ∧
      ∀ z < a, ∃ s, z < s ∧ s < a ∧ BadFrame hreg q d t δ s b := by
  classical
  let X := { x : Ω × Ω // BadFrame hreg q d t δ x.1 x.2 }
  have step : ∀ x : X, ∃ y : X, x.val.1 < y.val.1 ∧ y.val.2 ≤ x.val.2 := by
    intro x
    obtain ⟨s,l,L,B,G⟩ := bad_frame_next hreg U J No x.property
    exact ⟨⟨(s,l),G⟩,L,B⟩
  choose nxt spec using step
  let z : ℕ → X := Nat.rec ⟨(r,h),F⟩ (fun _ x => nxt x)
  have inc (n : ℕ) : (z n).val.1 < (z (n+1)).val.1 := (spec (z n)).1
  have dec : Antitone (fun n => (z n).val.2) := antitone_nat_of_succ_le (fun n => (spec (z n)).2)
  obtain ⟨b,⟨N,E⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    (Set.range (fun n => (z n).val.2)) ⟨h,0,rfl⟩
  have EQ (n : ℕ) (j : N ≤ n) : (z n).val.2 = b :=
    le_antisymm ((dec j).trans_eq E) (le_of_not_gt (Min _ ⟨n,rfl⟩))
  have LeH : b ≤ h := E.symm.le.trans (dec (Nat.zero_le N))
  have Bnd (n : ℕ) (j : N ≤ n) : (z n).val.1 ≤ b := by
    obtain ⟨p,G⟩ := (z n).property.geometry
    exact (reach_le G.top.1).trans_eq (EQ n j)
  obtain ⟨a,Up,Least⟩ := (@wellFounded_lt Ω _ _).has_min
    {c : Ω | ∀ n, N ≤ n → (z n).val.1 ≤ c} ⟨b,Bnd⟩
  have Up' (n : ℕ) (j : N ≤ n) : (z n).val.1 < a :=
    (inc n).trans_le (Up (n+1) (j.trans (Nat.le_succ _)))
  have da := (z N).property.low.trans (Up' N le_rfl)
  have ab : a ≤ b := le_of_not_gt (Least _ Bnd)
  have C (x : Ω) (xa : x < a) : ∃ s, x < s ∧ s < a ∧ BadFrame hreg q d t δ s b := by
    by_contra! Z
    have L : ∀ n, N ≤ n → (z n).val.1 ≤ x := fun n j =>
      le_of_not_gt fun H => Z _ H (Up' n j) (EQ n j ▸ (z n).property)
    exact Least _ L xa
  have C' (x : Ω) (xa : x < a) : ∃ s, x < s ∧ s < a ∧
      IsGreatest {v | Reach s v} b ∧ AnyMotion (o) d s ∧
      PlainAnchor d s t δ ∧ PlainPrior d s t δ := by
    obtain ⟨s,X,A,S⟩ := C x xa
    obtain ⟨p,G⟩ := S.geometry
    exact ⟨s,X,A,G.top,S.moves,S.plain,S.prior⟩
  have gd := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨AB,Top,CA,M,Pr,NP⟩ := frame_limit hreg da gd ab C'
  obtain ⟨v,_,va,V⟩ := C d da
  obtain ⟨p,GV⟩ := V.geometry
  refine ⟨a,b,da,AB,LeH,GV.bound,Top,CA,M,Pr,NP,?_,?_,C⟩
  · intro n i x y e W ay Md si dx xa
    obtain ⟨s,X,A,S⟩ := C (x i) xa
    exact S.before e W (A.trans ay) Md si dx X
  · intro n i x y e W si ax xb by' Md Fix
    exact V.outside e W si (va.le.trans ax) xb by' Md Fix

theorem gap_forces_bad_frame_limit (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ a b, δ ≤ Subtype.val (iterCore hreg 1) ∧
      LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧ PriorPaths (o) q d t δ ∧
      ¬PathSuccess (o) q d t δ ∧ d < a ∧ a < b ∧ b ≤ t ∧ IsGreatest {v | Reach a v} b ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a ∧
      FrameBefore d a δ ∧ OutsideGuard d a b δ ∧
      ∀ z < a, ∃ s, z < s ∧ s < a ∧ BadFrame hreg q d t δ s b := by
  obtain ⟨q,d,t,δ,r,h,L,J,U,P,N,F⟩ := gap_has_bad_frame hreg Gap
  obtain ⟨a,b,da,ab,_,bt,T,C,M,Pr,NP,B,O,S⟩ := bad_frames_accumulate hreg U J N F
  exact ⟨q,d,t,δ,a,b,L,J,U,P,N,da,ab,bt,T,C,M,Pr,NP,B,O,S⟩

#print axioms gap_has_bad_frame
#print axioms bad_frames_accumulate
#print axioms gap_forces_bad_frame_limit
end LogicUnity.CrossRepo.DotJointPinsAccumulationFramePlateau
