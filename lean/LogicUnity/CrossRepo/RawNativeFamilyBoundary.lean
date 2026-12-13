import LogicUnity.Lanes.AstraA7.OrbitAllNativeStages
import LogicUnity.Lanes.AstraA8.ExcessInit

/-! The universal starter theorem does not prove general
I-1 merely by taking descendants and prefixes. The
independent boundary tape already has a different
literal excess-shape trace. -/
namespace LogicUnity.CrossRepo.RawNativeFamilyBoundary
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableFrontier RawTransientClosure RawRelativeClosure

theorem every_starter_valid (k : ℕ) : Valid (Stages.startTape k) := by
  have p := (Stages.stages k 0 (by omega)).2.1
  have eq : Stages.stage k 0=Stages.startTape k := by
    simp [Stages.stage,Stages.history,Stages.block,Stages.evens,Stages.prev,Stages.left,Stages.cap,
      Stages.a,Stages.startTape,nodeRow,List.range'_succ]
  rwa [eq] at p

theorem starter_excess (k : ℕ) : trace (Stages.startTape k) ⊆ [(4,1)] := by
  have baseTrace : trace (base++[nodeRow 0 3])=[(4,1)] := by decide
  intro x m
  change x∈trace (base++nodeRow 0 3::Stages.pairs 2 3 4 k) at m
  rw [show base++nodeRow 0 3::Stages.pairs 2 3 4 k =
    (base++[nodeRow 0 3])++Stages.pairs 2 3 4 k from by simp,trace_append,baseTrace] at m
  rcases List.mem_append.mp m with a|a
  · exact a
  obtain ⟨r,mem,eq⟩ := List.mem_filterMap.mp a
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  simp [mark,Stages.pair] at eq
  simp [←eq]

/-- Even the entire union of the native prefix/call
closures misses an eight-entry double-overlap tape. -/
theorem outside_not_native (k : ℕ) : ¬ Under (Stages.startTape k) outside805 := by
  intro u
  have s := (trace_under (every_starter_valid k) u).2
  have x : (8,3)∈trace outside805 := by decide
  have m := starter_excess k (s x)
  simp at m

#print axioms outside_not_native
end LogicUnity.CrossRepo.RawNativeFamilyBoundary
