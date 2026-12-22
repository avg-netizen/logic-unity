import LogicUnity.CrossRepo.DotJointPinsReachLimitHighRows
import LogicUnity.CrossRepo.JointPinsClosureInternal

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d p q t δ j : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- The top-fixed local copy can be chosen as an actual
response on an arbitrary test below the high roof, not only
on a test whose points are at or below the region top. -/
theorem high_respond_fixing_region_top
    (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (High : t < x n) (V : y n < δ) (s : i < n)
    (Low : q < x i) (Move : x i < y i) (Y : y i ≤ t)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ G f, Response n x y E E G f ∧ PosCopy (x n) q G f ∧
      F ⊆ G ∧ f t = t := by
  classical
  obtain ⟨d,N,J,b⟩ := K.local_restart hreg T.restart e High V s Low Move Y
  have Age : Age q (y i) t := JointPinsLaneThresholds.E1_of_reach N.low (b.trans Move).le Y J.top.1
  have U := T.restart.local_level hreg (fun R => Move.ne (R _ _ _ e High V i s Low (Move.le.trans Y)))
  have U' := U
  obtain ⟨W,WL,WT⟩ := U'
  let G := {q,y i,t} ∪ (W ∪ F)
  have qG : q ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have tG : t ∈ G := by simp [G]
  have S : F ⊆ G := fun _ m => by simp [G,m]
  have M := High.trans_le (e.shape.le _ le_rfl)
  obtain ⟨f,H,Gfix⟩ := T.fixed _ _ _ e V i s (Low.trans Move).le Y G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m
    exacts [T.lt.trans M,Y.trans_lt M,M,(WL _ m).trans_lt M,FL _ m])
  have Pos : PosCopy (x n) q G f := ⟨H.mono,fun _ m J => Gfix _ m J.le,H.bound,H.keep⟩
  have A := JointPinsRoom.Age.map Age Pos qG yG tG
  have FY := H.pin _ s.le yG
  have FQ := Gfix _ qG le_rfl
  rw [FY,FQ] at A
  have Ft := (U.blocks A (Move.le.trans Y)).antisymm (WT _ (fun _ m => by simp [G,m]) _ _ _ Pos Gfix)
  exact ⟨G,f,H,Pos,S,Ft⟩

include hreg in
/-- A high moving row cannot cross the first new source that
reaches the region top, provided its earlier parent is marked.
The whole potentially bad high movement is therefore internal
to that earlier window, not a crossing of its endpoint. -/
theorem high_motion_below_next_reach_is_internal
    (U : QuietObstruction q d t δ) (Parent : ReachParent p j) (Rt : Reach j t)
    (e : E n x y) (High : t < x n) (V : y n < δ) (s : i < n)
    (Low : q < x i) (Move : x i < y i) (Y : y i ≤ t)
    (Xj : x i < j) (Mp : Marked (Response n x y E E) (y n) p p) :
    y i < j := by
  classical
  apply lt_of_not_ge
  intro JY
  obtain ⟨A,AL,AT⟩ := Mp
  let G := {p,j,t,y i} ∪ A
  have Tr := High.trans_le (e.shape.le _ le_rfl)
  have pT := Parent.lt.le.trans (reach_le Rt)
  obtain ⟨F,f,R,Pos,I,Ft⟩ := high_respond_fixing_region_top hreg U.minimal U.base e
    High V s Low Move Y G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl)|m
      exacts [pT.trans_lt Tr,(reach_le Rt).trans_lt Tr,Tr,e.shape.right _ _ s le_rfl,AL _ m])
  have pF : p ∈ F := I (by simp [G])
  have jF : j ∈ F := I (by simp [G])
  have tF : t ∈ F := I (by simp [G])
  have yF : y i ∈ F := I (by simp [G])
  have Fp := AT _ _ R (Finset.subset_union_right.trans I)
  have PF := Fp.trans_lt (Pos.mono _ pF _ jF Parent.lt)
  have X := R.pin _ s.le yF
  have FJ : f j < j :=
    ((JY.eq_or_lt.elim (fun E => (congrArg f E).le) (fun E => (Pos.mono _ jF _ yF E).le)).trans_eq X).trans_lt Xj
  have FReach : Reach (f j) t := Ft ▸ Pos.keep _ _ _ Rt (fun _ _ => ⟨jF,tF⟩)
  exact Parent.gap _ PF FJ (FReach.lower FJ.le (reach_le Rt))

#print axioms high_respond_fixing_region_top
#print axioms high_motion_below_next_reach_is_internal
end LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
