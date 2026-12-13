import LogicUnity.CrossRepo.RawTransplantShape
import LogicUnity.CrossRepo.RawFourPairFixture

/-! The three-layer self-sampling program occurs, with
changed addresses, inside the literal four-pair
opening. Test every E child, not just a finite number. -/
namespace LogicUnity.CrossRepo.RawFourPairTransplant
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawStableFrontier RawMacroLeaves RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

open RawFourPairFixture RawTransplantShape

set_option maxRecDepth 50000 in
set_option maxHeartbeats 14000000 in
theorem limit_openings :
    mChain 43 (Stages.startTape 4)=some first4 ∧
    first4=(first4.take 64++[sAt 41 65])++[nodeRow 65 66] ∧
    (first4.take 64).length=64 ∧
    (first4.take 64).drop 41=tr (rename 38 40 41) (spine25.drop 2) :=
  ⟨first4_trace,by decide⟩

theorem limit_valid : Valid first4 := valid_iff_syntax.mpr (by decide)

theorem first4_children (m : ℕ) : rawStep first4 m=
    some (first4.take 64++copies 65 [sAt 41 65] (2^(m+1))) := by
  let Y := first4.take 64++[sAt 41 65]
  have ln : (first4.take 64).length=64 := limit_openings.2.2.1
  have yl : Y.length=65 := by simp [Y,ln]
  have eq : first4=Y++[nodeRow 65 (Y.length+1)] := by
    rw [yl];exact limit_openings.2.1
  have t := node_step (a:=65) (Y:=Y) (eq ▸ limit_valid) (by decide) (by rw [yl]) m
  have h : Y.take (65-1)=first4.take 64 := by
    change (first4.take 64++[_]).take 64=_
    exact List.take_left' ln
  have d : Y.drop (65-1)=[sAt 41 65] := by
    change (first4.take 64++[_]).drop 64=_
    exact List.drop_left' ln
  rwa [←eq,h,d] at t

#print axioms limit_openings
#print axioms first4_children
end LogicUnity.CrossRepo.RawFourPairTransplant
