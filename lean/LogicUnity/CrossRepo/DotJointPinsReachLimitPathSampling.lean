import LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPathSampling
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ r h cutoff : Ω}

include hreg in
/-- Every finite pattern of active sources genuinely reaching
a common moving endpoint reflects, in one positive copy, into
a single completed earlier path block. Its end can be found
above any prescribed cut below the first unpassed root.
There is no claim of a single block for an infinite union. -/
theorem finite_active_reach_pattern_samples_completed_path
    (U : QuietObstruction q d t δ) (I : PathRigid (o) d)
    (Prior : PriorPaths (o) q d t δ) (Quiet : QuietRegions q d t δ)
    (Cut : cutoff < d) (MotionR : Motion (o) h d r) (RT : r ≤ t)
    (F : Finset Ω)
    (Live : ∀ z ∈ F, z < r ∧ Reach z r ∧ AnyMotion (o) d z) :
    ∃ u a w f, q ≤ u ∧ u < d ∧ cutoff < f d ∧ f d ≤ a ∧
      w < d ∧ PathStep (o) q u a w t δ ∧ OrderOn F f ∧
      (∀ z ∈ F, u < f z ∧ f z ≤ a ∧ Reach (f z) t ∧ AnyMotion (o) u (f z)) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,LB,BD,QB,Reg,_⟩ := Quiet.2 _ (max_lt Quiet.1 Cut)
  obtain ⟨p,K⟩ := exists_covBy_of_noMaxOrder d
  choose next Next using (fun z : Ω => exists_covBy_of_noMaxOrder z)
  let G := {o,d,r} ∪ (F ∪ F.image next)
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have rG : r ∈ G := by simp [G]
  have FG : F ⊆ G := fun _ m => by simp [G,m]
  have RT' := (U.limit.reach hreg U.lt.le).2.lower MotionR.1.le RT
  obtain ⟨f,Pos,Fo,Fr,Lo,Hi,Rd⟩ := motion_response_above hreg
    (U.limit.rigid hreg U.lt U.base.bound) K RT' MotionR BD G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m|m
      · exact MotionR.lo.trans (MotionR.1.trans MotionR.hi)
      · exact MotionR.1.trans MotionR.hi
      · exact MotionR.hi
      · exact (Live _ m).1.trans MotionR.hi
      change z ∈ F.image next at m
      obtain ⟨a,mem,rfl⟩ := Finset.mem_image.mp m
      exact (le_of_not_gt ((Next _).2 (Live _ mem).1)).trans_lt MotionR.hi)
  have Rt := (U.limit.reach hreg U.lt.le).2
  have Fdt := reach_trans Rd Rt
  obtain ⟨u,a,BU,Block,UF,FA⟩ := path_block_at hreg Reg.top.1
    (Reg.rigid_input hreg).path ((botElem_le hreg q).trans_lt ((le_max_left _ _).trans_lt LB))
    Lo.le Fdt
  have QU := QB.trans BU
  have Ud := UF.trans_lt Hi
  obtain ⟨a',w,Pass⟩ := Prior _ QU Ud Block.start Block.root
  have AW := Pass.next hreg Rt Ud I
  have WD := AW.lt_of_ne fun E => U.stuck _ (E ▸ Pass.region.restart)
  obtain ⟨_,AA⟩ := Block.unique hreg Pass.block (Block.last.lower) (Pass.block.last.lower)
  subst a'
  refine ⟨u,a,w,f,QU,Ud,((le_max_right _ _).trans_lt LB).trans Lo,FA,WD,Pass,?_ ,?_⟩
  · exact fun _ m _ l X => Pos.mono _ (FG m) _ (FG l) X
  intro z m
  obtain ⟨ZR,Rz,Mz⟩ := Live _ m
  have ZG := FG m
  have SG : next z ∈ G := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))
  have Mz' := Mz.choose_spec.trim (Next z)
  have Mov : Motion (o) (f (next z)) (f d) (f z) := by
    have T := Mz'.map Pos oG dG ZG SG
    rwa [Fo] at T
  have Rz' : Reach (f z) d := Fr ▸ Pos.keep _ _ _ Rz (fun _ _ => ⟨ZG,rG⟩)
  have Rzt := reach_trans Rz' Rt
  have Zact : AnyMotion (o) u (f z) := by
    rcases UF.eq_or_lt with Eq|Lt
    · exact Eq.symm ▸ (show AnyMotion (o) (f d) (f z) from ⟨_,Mov⟩)
    exact moves_chain hreg (Block.last.inside hreg Fdt Lt FA) ⟨_,Mov⟩
  exact ⟨UF.trans_lt Mov.1,Block.last.greatest _ Rzt Zact,Rzt,Zact⟩

#print axioms finite_active_reach_pattern_samples_completed_path
end LogicUnity.CrossRepo.DotJointPinsReachLimitPathSampling
