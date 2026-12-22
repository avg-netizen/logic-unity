import LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveFrontier
import LogicUnity.CrossRepo.JointPinsClosureReflectInterval

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonAge
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open JointPinsStageOneParamThreshold (E_lower_param)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
variable {d r v l L j : Ω}

/-- Absolute least-top witnesses respect all positive copies;
the roof of the copy is immaterial. -/
theorem absolute_level_universal (H : Level l) :
    ∃ F : Finset Ω, (∀ z ∈ F, z ≤ l) ∧
      ∀ ⦃G s d f⦄, F ⊆ G → PosCopy s d G f → l ≤ f l := by
  classical
  obtain ⟨k,D,T⟩ := H
  obtain ⟨w,W,rfl⟩ := T.1
  let F := Finset.univ.image w
  have all (i) : w i ∈ F := by simp [F]
  refine ⟨F,?_,?_⟩
  · intro z m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact W.1.monotone (Fin.le_last i)
  intro G s d f I P
  exact T.2 (f ∘ w) (W.map (fun i => I (all i)) P.mono P.keep)

theorem global_level_supplies_horizon_anchor (H : Level l) (B : l < j) : AnchoredBefore d r l j := by
  obtain ⟨F,A,T⟩ := absolute_level_universal H
  exact ⟨l,B,F,A,fun {_ _ _} I P _ _ => T I P⟩

/-- Once a full horizon is anchored, the first reach source
above the pivot is anchored by the same finite test plus the
two endpoints, without using stamps. -/
theorem first_reach_source_from_horizon (A : AnchoredBefore d r l j) (RL : Reach v l)
    (R : r < v) (Lj : l < j)
    (First : ∀ w, r < w → w < v → ¬Reach w l) :
    AnchoredBefore d r v j := by
  classical
  obtain ⟨a,Aj,F,FL,FT⟩ := A
  let G := {r,v,l} ∪ F
  have V := reach_le RL
  refine ⟨max a l,max_lt Aj Lj,G,?_,?_⟩
  · intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [R.le.trans (V.trans (le_max_right _ _)),V.trans (le_max_right _ _),
      le_max_right _ _,(FL _ m).trans (le_max_left _ _)]
  intro F' s f I Pos D R'
  apply le_of_not_gt
  intro E
  have Lm := FT (Finset.subset_union_right.trans I) Pos D R'
  have FV := R'.trans_lt (Pos.mono _ (I (by simp [G])) _ (I (by simp [G])) R)
  have Rf : Reach (f v) (f l) := Pos.keep _ _ _ RL
    (fun _ _ => ⟨I (by simp [G]),I (by simp [G])⟩)
  exact First _ FV E (Rf.lower (E.le.trans V) Lm)

/-- A relative left edge is pinned by any anchored ceiling in
its age interval: lowering the edge would map that age across
a previous relative level. -/
theorem relative_left_edge_anchor (A : AnchoredBefore d r L j) (Ag : Age r l L)
    (Lj : L < j)
    (Edge : ∀ w, r < w → w < l → ∃ z, w ≤ z ∧ z < l ∧ PrefixLevel r z) :
    AnchoredBefore d r l j := by
  classical
  obtain ⟨a,Aj,F,FL,FT⟩ := A
  let G := {r,l,L} ∪ F
  refine ⟨max a L,max_lt Aj Lj,G,?_,?_⟩
  · intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [Ag.lo.le.trans (Ag.le.trans (le_max_right _ _)),Ag.le.trans (le_max_right _ _),
      le_max_right _ _,(FL _ m).trans (le_max_left _ _)]
  intro F' s f I Pos D R
  apply le_of_not_gt
  intro Drop
  have Lt := FT (Finset.subset_union_right.trans I) Pos D R
  have G' := Age.map Ag Pos (I (by simp [G])) (I (by simp [G])) (I (by simp [G]))
  obtain ⟨z,Fz,Z,Lev⟩ := Edge _ (R.trans_lt G'.lo) Drop
  have A' : Age r (f l) (f L) := E_lower_param R G'
  exact Z.not_ge (((Ag.le.trans Lt).trans (Lev.blocks A' Fz)))

include hreg in
/-- If a horizon is not anchored although some accessible
ceiling is, the horizon lies strictly inside its relative age
cell, not at the first point of that cell. -/
theorem unanchored_horizon_has_relative_approach
    (No : ¬AnchoredBefore d r l j) (A : AnchoredBefore d r L j)
    (Ag : Age r l L) (Lj : L < j) :
    ∃ w, r < w ∧ w < l ∧ Age r w l := by
  classical
  by_contra N
  apply No (relative_left_edge_anchor A Ag Lj ?_)
  intro w R W
  exact missing_age hreg R W.le (fun E => N ⟨w,R,W,E⟩)

#print axioms global_level_supplies_horizon_anchor
#print axioms first_reach_source_from_horizon
#print axioms relative_left_edge_anchor
#print axioms unanchored_horizon_has_relative_approach
end LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonAge
