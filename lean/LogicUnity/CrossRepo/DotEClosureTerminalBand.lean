import LogicUnity.CrossRepo.DotEClosureTerminalPocket

namespace LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T

/-- No strict direct pin is based anywhere in the WHOLE earlier
band [j,v). This excludes even a pin whose target is far above v. -/
theorem before_terminal_no_pin {s u k' : Ω} (js : j≤s) (sv : s<v) (su : s<u)
    (P : DirectPin s u k') : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rs : r<s := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))
  have ds := B.below.low.trans rs
  have sl : s≤l := sv.le.trans ((T.lt_w.trans T.step.lt).le.trans T.le_l)
  have Rr : Reach r s := (show Reach r l from B.top.top.1).lower rs.le sl
  have ul : u≤l := B.top.top.2 (reach_trans Rr P.reach)
  have ju : j≤u := js.trans su.le
  by_cases uv : u<v
  · exact no_incomingPin_of_fixedBelow_at hreg B U L ju ul
      (T.fixed_below _ ju uv.le) ⟨s,ds,su,_,P⟩
  obtain ⟨z,K⟩:=exists_covBy_of_noMaxOrder u
  have M := (P.pull (reach_refl _) su K).motion ds su
  have ut := ul.trans B.top.bound
  have V := U.room ut K
  have Md := QuietObstruction.anchored hreg U le_rfl M V ut
  exact su.ne ((T.fixed_below v T.above_j.le le_rfl) M.2 V
    ((le_of_not_gt uv).trans K.le) Md (i:=1) (by decide) ds.le sv)

theorem terminal_band_single {s : Ω} (js : j≤s) (sv : s≤v) : SinglePin s := by
  rcases sv.lt_or_eq with h|rfl
  · intro u k' u' k'' P su _ _
    exact (before_terminal_no_pin hreg B U L T js h su P).elim
  exact terminal_singlePin hreg B U L T

theorem terminal_band_last {s : Ω} (js : j≤s) (sv : s≤v) : LastInput s :=
  (terminal_band_single hreg B U L T js sv).siblings hreg |>.last

#print axioms before_terminal_no_pin
#print axioms terminal_band_single
#print axioms terminal_band_last
end LogicUnity.CrossRepo.DotEClosureTerminalGuard
