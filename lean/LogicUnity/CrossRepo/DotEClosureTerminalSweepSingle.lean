import LogicUnity.CrossRepo.DotEClosureTerminalSweepReady

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep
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
open LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv u : Ω}

variable (hreg : OmegaRegular Ω)
include hreg

/-- At any newly reached root, two strict targets are impossible.
Reflect the smaller pin through the larger pin, not through the
greatest-reach map. The larger pin pins its output to the new root,
so the image of the smaller pin comes with a reach **to the new
root**. No earlier swept piece can carry that reach. No uniform
multiplicity bound or last-component assumption is used. -/
theorem swept_single_pin (ju : j<u) (H : SweptPrefix d t δ j u) : SinglePin u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have no_two (z z' h h' : Ω) (uz : u<z) (zz' : z<z')
      (Q : DirectPin u z h) (Q' : DirectPin u z' h') : False := by
    obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder z
    have kz' : k≤z' := le_of_not_gt (K.2 zz')
    have P := Q.pull (reach_refl _) uz K
    have z'h' := Q'.shape.right 0 1 (by decide) le_rfl
    let F : Finset Ω := {j,u,z,k,z'}
    obtain ⟨f,R⟩:=Q'.respond F (by
      intro a ha
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      exacts [ju.trans (uz.trans (zz'.trans z'h')),uz.trans (zz'.trans z'h'),
        zz'.trans z'h',kz'.trans_lt z'h',z'h'])
    let C : PosCopy h' u F f := ⟨R.mono,R.fix,R.bound,R.keep⟩
    have fj : f j=j := R.fix _ (by simp [F]) ju
    have fz' : f z'=u := R.pin 0 (by decide) (show z'∈F by simp [F])
    have jfu : j<f u := fj.symm.trans_lt (R.mono _ (by simp [F]) _ (by simp [F]) ju)
    have fuu : f u<u := (R.mono _ (by simp [F]) _ (by simp [F]) (uz.trans zz')).trans_eq fz'
    have Qf := P.map C (by simp [F]) (by simp [F]) (by simp [F])
    have strict := R.mono _ (by simp [F]) _ (by simp [F]) uz
    have Rfu' : Reach (f u) (f z') := C.keep 0 _ _ Q'.reach
      (fun _ _=>⟨by simp [F],by simp [F]⟩)
    have Rfu : Reach (f u) u := fz' ▸ Rfu'
    rcases H (f u) jfu.le fuu with ⟨p,c,pfu,fuc,cu,S⟩|⟨NP,_,_⟩
    · exact (cu.not_ge (S.top.2 (reach_trans ((show Reach p c from S.top.1).lower pfu fuc) Rfu))).elim
    exact NP _ _ strict Qf
  intro z h z' h' Q uz Q' uz'
  rcases lt_trichotomy z z' with zz'|eq|z'z
  · exact (no_two z z' h h' uz zz' Q Q').elim
  · exact eq
  exact (no_two z' z h' h uz' z'z Q' Q).elim

/-- In particular the entire previous swept union, however long,
cannot create a new multiple-input obstruction. -/
theorem swept_siblings (ju : j<u) (H : SweptPrefix d t δ j u) : SiblingPins u :=
  (swept_single_pin hreg ju H).siblings hreg

#print axioms swept_single_pin
#print axioms swept_siblings
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
