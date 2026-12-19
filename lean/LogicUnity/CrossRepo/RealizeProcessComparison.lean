import LogicUnity.CrossRepo.RealizeDirectComparison
import LogicUnity.CrossRepo.RealizeQiLimit
import LogicUnity.CrossRepo.RealizeCanonicalSteel

/-!
# Agreement with the original Qi iteration, including transported codes

For a fast orbit scheme, the comparison map recovers the earlier leg at
every stage, and conjugates each active shift to the earlier promoted
map. For the diagonal no embedding into that target is possible.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open AppDyadicCritical LaverFBridge AppRibbonCopy AppMixedSuffix
open RealizeQiSource RealizeQiTrace RealizeQiProcess
open RealizeClosedShifts (Active applyActive system)
open RealizeOrderLimit SubtleOmega FactLogic CompletionLos
open TriplesMeasureSeeds (IterUlt)
universe u
open RealizeOrbitSchedule

namespace Orbit
variable (S : Scheme) {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
  (h : S.Fast)

local notation "T" => RealizeDirect.schedule S

noncomputable def compare (h : S.Fast) : (T).Target U ≃o IterUlt U :=
  (T).small U ((flow_bounded S).mpr h)

theorem leg (i : ℕ) (x : IterUlt U) :
    compare S U h ((T).send U i x) = S.leg U h i x := by
  let b : Bounded (T).f := (flow_bounded S).mpr h
  have e : RealizeLaverLimit.leg b i = readActive (S.into h i) :=
    ((T).bounded_leg b i).symm.trans (fast_limit S h i)
  change (T).small U b _ = _
  rw [Series.small_send,liftR_equal U _ (regular_active (S.into h i)) e,Series.lift_read]
  rfl

theorem promote (i : ℕ) (a : Active S.H) (p : (T).Target U) :
    compare S U h ((T).move U ((T).inject i S.H a) p) =
      S.act U (S.promote h i a) (compare S U h p) := by
  let b : Bounded (T).f := (flow_bounded S).mpr h
  have e : (T).completion ((T).inject i S.H a).val = readActive (S.promote h i a) :=
    ((T).completion_put i (readActive a)).trans (flow_promote S h i a).symm
  change (T).small U b _ = _
  rw [Series.small_move,liftR_equal U _ (regular_active _) e,Series.lift_read]
  rfl

theorem slot_wf (h : S.Fast) : WellFoundedLT (T).Slots := residual_wf _ ((fast_iff S).mpr h)

variable [WellFoundedLT Ω]

theorem code_action (i : ℕ) (a : Active S.H) (w : Code) (p : (T).Target U) :
    letI := slot_wf S h
    compare S U h ((T).move U (eval ((T).targetComp U) ((T).inject i S.H a) w) p) =
      S.act U (eval (compSystem S.H U) (S.promote h i a) w) (compare S U h p) := by
  letI := slot_wf S h
  rw [Series.eval_stage,RealizeQiLimit.eval_limit,promote]

theorem code_point (i : ℕ) (a : Active S.H) (w : Code) :
    letI := slot_wf S h
    compare S U h (RealizeQiTrace.pin ((T).targetComp U) ((T).inject i S.H a) w) =
      RealizeQiTrace.pin (compSystem S.H U) (S.promote h i a) w := by
  letI := slot_wf S h
  rw [Series.pin_stage,RealizeQiLimit.pin_limit,leg]

theorem small_iff : Nonempty ((T).Target U ↪o IterUlt U) ↔ S.Fast :=
  ((T).small_iff U).trans (fast_iff S)

theorem process_comparison (H : Leveled) (D : Deck) (k : ℕ) :
    let S := process H D k
    let h := speed H D k
    let C := RealizeDirect.schedule S
    letI := process_wf H D k
    let f := compare S U h
    Elementary f ∧
    (∀ i x, f (C.send U i x) = S.leg U h i x) ∧
    ∀ i a w p, f (C.move U (eval (C.targetComp U) (C.inject i H a) w) p) =
      S.act U (eval (compSystem H U) (S.promote h i a) w) (f p) := by
  intro S h C
  letI := process_wf H D k
  exact ⟨C.small_elementary U ((flow_bounded S).mpr h),leg S U h,code_action S U h⟩

theorem diagonal_large (H : Leveled) :
    ¬ Nonempty ((canonical H).Target U ↪o IterUlt U) :=
  mt ((canonical H).small_iff U).mp (diagonal H).failed

theorem diagonal_wf (H : Leveled) :
    WellFoundedLT ((canonical H).Target U) ↔ AppMovingSameCapSubsumes.SameCapBlock H := by
  rw [MixedIter.wf_exact,exact_block,Series.steel_iff]
  exact and_iff_left inferInstance

end Orbit
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Orbit.leg
#print axioms LogicUnity.CrossRepo.RealizeDirect.Orbit.promote
#print axioms LogicUnity.CrossRepo.RealizeDirect.Orbit.code_action
#print axioms LogicUnity.CrossRepo.RealizeDirect.Orbit.code_point
#print axioms LogicUnity.CrossRepo.RealizeDirect.Orbit.process_comparison
#print axioms LogicUnity.CrossRepo.RealizeDirect.Orbit.diagonal_large
#print axioms LogicUnity.CrossRepo.RealizeDirect.Orbit.diagonal_wf
