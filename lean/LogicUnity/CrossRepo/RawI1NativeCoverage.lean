import LogicUnity.CrossRepo.RawParametricOverlap
import LogicUnity.CrossRepo.RawUnderExact

/-! Pin the current boundary of the native-starter theorem.
It covers the literal call-and-prefix closure of every finite
starter, but rankable tapes with arbitrarily wide unseparated
rows lie outside that entire union. -/
namespace LogicUnity.CrossRepo.RawI1NativeCoverage
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.CrossRepo RawBLPWellFormed RawRelativeClosure RawUnderExact RawMacroLeaves
open scoped Ordinal

theorem native_start_stable (k : ℕ) : Stable (Stages.startTape k) := by
  have x := (Stages.stages k 0 (by omega)).2.2
  have eq : Stages.stage k 0=Stages.startTape k := by
    simp [Stages.stage,Stages.history,Stages.block,Stages.evens,Stages.prev,Stages.left,Stages.cap,
      Stages.a,Stages.startTape,nodeRow,List.range'_succ]
  exact eq ▸ x

theorem native_closure_ranked {k : ℕ} {P : Pat} (h : Under (Stages.startTape k) P) :
    Valid P ∧ Stable P ∧ Ranked P :=
  under_ranked (RawNativeFamilyBoundary.every_starter_valid k) (native_start_stable k)
    (all_start_tapes_ranked k) P h

theorem rankable_outside_native_at_every_width (q : ℕ) (lo : 3≤q) :
    ∃ P,Valid P ∧ Stable P ∧ HasRankRaw P (ω*ω) ∧
      (∃ r∈P,r.1.length=2*q+2 ∧ r.2=q) ∧ ¬∃ k,Under (Stages.startTape k) P := by
  obtain ⟨P,v,s,r,wide,never⟩ := RawParametricOverlap.unbounded_nonnative_double_overlap q lo
  exact ⟨P,v,s,r,wide,fun ⟨k,hit⟩=>never k hit⟩

#print axioms native_closure_ranked
#print axioms rankable_outside_native_at_every_width
end LogicUnity.CrossRepo.RawI1NativeCoverage
