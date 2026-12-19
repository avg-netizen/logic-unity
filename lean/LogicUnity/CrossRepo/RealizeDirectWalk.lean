import LogicUnity.CrossRepo.RealizeDirectTrace

/-!
# Every raw walk and every nonempty request in the larger target

The same interpreted code supplies the map used on the request. Its
pointwise image is the transported answer, with the intermediate facts
and the final fact. Neither the schedule nor the selected stage needs
a bound on forward orbits.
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
open RawOrderedCopy
open RealizeClosedShifts (gen)

namespace Series
variable (C : Series)

variable (i : ℕ) (H : Leveled) {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
  [WellFoundedLT Ω] [WellFoundedLT C.Slots]

local notation "A" => compSystem H U
local notation "B" => C.targetComp U
local notation "F" => C.send U i
local notation "J" => C.inject i H

theorem copy_stage (a : Active H) (P : Pat) (D : Deck) :
    let out := AppPartialCopy.copyData (C.targetAlgebra U).app (C.targetAlgebra U).act
      P (interpret B (J a) D).1 (interpret B (J a) D).2
    out.1 = F ∘ (interpret A a (copy P D)).1 ∧
    out.2 = (interpret A a (copy P D)).2.map J := by
  rw [←RealizeQiTrace.copy_eq]
  exact C.trace_stage i H U a _

theorem fill_stage (a : Active H) (D : Deck) (m : ℕ) (T : Row) :
    let out := AppSemanticCompletion.compData (C.targetAlgebra U).act
      (interpret B (J a) D).1 (interpret B (J a) D).2 m T
    out.1 = F ∘ (interpret A a (fill D m T)).1 ∧
    out.2 = (interpret A a (fill D m T)).2.map J := by
  rw [←fill_eq]
  exact C.trace_stage i H U a _

theorem run_stage {P Q : Pat} (v : Valid P) {ms : List ℕ}
    (run : walk rawStep P ms = some Q) :
    let D := trace P (source P) ms
    Realized B (J (gen H)) Q D ∧
    (interpret B (J (gen H)) D).1 = F ∘ points H U D ∧
    ReflectionCertificates.Cert (imageSystem (C.Target U)).toSys Q (F ∘ points H U D) := by
  intro D
  have r := lifted_walk H U v run
  refine ⟨walk_all _ _ v run,?_,?_,?_⟩
  · rw [(C.trace_stage i H U _ _).1,points_eq]
  · exact fun _ _ h b => (C.send U i).strictMono (r.2.mono _ _ h b)
  · intro a ha
    rw [←List.map_map]
    exact ((into_el U C.slotSteps i).facts _ _).mpr (r.2.rows a ha)

theorem request_stage {P : Pat} {D : Deck} {k : ℕ}
    (h : Realized A (gen H) P D) (hk : k < P.length)
    (suit : suitable P[k].1 = true) (nz : requests P k ≠ []) :
    let θ := points H U D
    let xs := P[k].1.map θ
    let us := (inputs P k).map θ
    let g := C.move U (eval B (J (gen H)) (rowCode D k))
    let ys := (us.map F).map g
    ReqAt (xs.map F) P[k].2 (us.map F) ∧
    ys = (us.map ((process H D k).bond U 0)).map F ∧
    Answer (BelowR Fact (F (θ (k+2)))) (xs.map F) P[k].2 (us.map F) ys ∧
    Fact (fList (xs.map F) (us.map F) ys P[k].2) (P[k].2 + us.length) := by
  intro θ xs us g ys
  have t : ys = (us.map ((process H D k).bond U 0)).map F := by
    dsimp only [ys,g]
    rw [eval_stage,word_lift,List.map_map (l:=us),List.map_map (l:=us) (f:=(process H D k).bond U 0)]
    exact List.map_congr_left fun x _ => C.inject_act i H U (wordAt H (rowCode D k)) x
  refine ⟨?_,t,?_⟩
  · exact ((ImageInvariance.keeps_of_mono (C.send U i).strictMono (xs ++ us)).reqAt
      (fun _ m => List.mem_append_left _ m) (fun _ m => List.mem_append_right _ m) _).mpr
      (RealizeQiProcess.request h hk suit nz)
  · rw [t]
    exact ((into_el U C.slotSteps i).complete _ _ _ _ _).mpr (RealizeQiProcess.answer h hk suit nz)

end Series

theorem residual_wf (C : Series) (h : C.ResiduallyFinite) : WellFoundedLT C.Slots :=
  C.slots_of_steel (fun k => C.visible_steel (C.finite_levels_iff.mpr h k))

theorem process_wf (H : Leveled) (D : Deck) (i : ℕ) :
    WellFoundedLT (schedule (process H D i)).Slots :=
  residual_wf _ (process_separated _ _ _)

end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.copy_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.fill_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.run_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.request_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.process_wf
