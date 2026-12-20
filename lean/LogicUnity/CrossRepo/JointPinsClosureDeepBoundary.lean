import LogicUnity.CrossRepo.JointPinsClosureFrontierRigid

/-!
# A stage gap forces a nested reach past all finite successors

Use the first boundary motion. Its first level interval has a
quiet lower cut. Inside the corresponding reach, the jointly
tested initial segments stop strictly before the moved pair,
and their limit reaches beyond each of its finite successors.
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


open JointPinsFiniteGapRigidity
open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)
variable {r : Ω}

theorem initial_boundary (gap : S < C) :
    ∃ q p t a b r, StartReach (o) q p t ∧ LimitOfTops q ∧ Quiet q S ∧ o < q ∧
      q < b ∧ b < r ∧ r < t ∧ t ⋖ a ∧ a < S ∧ Motion (o) a b r := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨t,_,⟨a,b,r,w,U,M⟩,K⟩ := boundary_in_gap hreg gap
  obtain ⟨q,j,nz,V,Y⟩ := first_point hreg U M.lo
  have v := M.end_lt U
  have g := j.trans_lt (M.1.trans v)
  have D : NoCross q := by
    intro n x y e i h l
    obtain ⟨u,f,s,H⟩ := Y _ l
    exact (le_of_not_gt fun k => s.not_gt (Level.above H e h k)).trans_lt f
  have L := (cut_cases hreg D).resolve_left (fun H => g.not_ge (V.2.2 _ H le_rfl))
  have Q : Quiet q S := by
    intro n x y e h z i m k
    obtain ⟨u,f,s,H⟩ := Y _ k
    exact fixedThrough_of_no_boundary hreg H
      (fun r b => K r ((b.trans_lt f).trans g)) (S) _ _ _ e (f.trans_le h) z i m s
  obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder q
  obtain ⟨_,T⟩ := start_of_quiet hreg L Q P V g
  have qa := T.above hreg M.2 (i:=1) (by decide) (j.trans_lt M.1) v.le
  have h : a < S := by
    obtain ⟨_,_,J⟩ := successor_level hreg U.2.1 w
    exact leastTop_lt_stageOne hreg J
  exact ⟨q,p,t,a,b,r,T,L,Q,nz,qa,M.1,v,w,h,M⟩

theorem deep_boundary (gap : S < C) :
    ∃ q p d b r t a, StartReach (o) q p t ∧ LimitOfTops q ∧ Quiet q S ∧ o < q ∧
      Frontier q d t ∧ q < d ∧ d < b ∧ b < r ∧ r < t ∧ t ⋖ a ∧ a < S ∧
      Motion (o) a b r ∧ Reach d (reachMaxE hreg d) ∧ reachMaxE hreg d ≤ t ∧
      (∀ n z, IterSucc n d z → z < reachMaxE hreg d ∧ Reach d z) ∧
      (∀ z, q < z → z < d → ¬Reach z d) := by
  obtain ⟨q,p,t,a,b,r,T,L,Q,nz,g,l,v,w,h,M⟩ := initial_boundary hreg gap
  have A := T.aligned hreg L Q nz
  have B : ¬AllTests q t := fun D => l.ne (T.tested_between hreg A le_rfl D
    _ _ _ M.2 w.lt h 1 (by decide) g (l.trans v).le)
  obtain ⟨d,H⟩ := frontier_exists hreg (T.next.lt.trans_le T.end_le) B
  have u : d < b := lt_of_not_ge fun k => l.ne
    (H.no_low_motion hreg T L Q nz M.2 h (i:=1) (by decide) (H.high.trans w.le) k)
  have K := reachMaxE_isGreatest hreg (H.high.trans_lt (w.lt.trans h))
  have j : reachMaxE hreg d ≤ t :=
    le_of_not_gt fun m => H.high.not_gt (Level.above T.lvl K.1 le_rfl m)
  refine ⟨q,p,d,b,r,t,a,T,L,Q,nz,H,H.low,u,l,v,w,h,M,K.1,j,?_,?_⟩
  · intro n z I
    have U := H.long hreg T L Q nz I
    exact ⟨U,Reach.lower K.1 (iterSucc_le I) U.le⟩
  exact fun _ m k => (H.level_net hreg T A).clear hreg m k

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.initial_boundary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.deep_boundary
