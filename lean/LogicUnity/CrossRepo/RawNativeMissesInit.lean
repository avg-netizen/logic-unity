import LogicUnity.CrossRepo.RawNativeFamilyBoundary

/-! The native starter theorem covers neither Qi's initial pattern, nor its
first M child, nor p_BO: each of them has a six-entry row of step 2, and the
excess trace of every native starter is contained in `[(4,1)]`, a property
inherited by everything below it. So an extension of the rooted mechanism to
p_init has to treat exactly one more excess shape, `(6,2)`, the one the proof
of `Ranked Named.bo` already treats by other means. -/
namespace LogicUnity.CrossRepo.RawNativeMissesInit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.CrossRepo RawBLPWellFormed RawRelativeClosure RawNativeFamilyBoundary

theorem not_native_of_six {Q : Pat} (six : (6,2)∈trace Q) (k : ℕ) :
    ¬ Under (Stages.startTape k) Q := by
  intro u
  have m := starter_excess k ((trace_under (every_starter_valid k) u).2 six)
  simp at m

theorem init_child_not_native (k : ℕ) : ¬ Under (Stages.startTape k) initChild :=
  not_native_of_six (by rw [init_child_trace]; simp) k

theorem init_not_native (k : ℕ) : ¬ Under (Stages.startTape k) Named.init :=
  not_native_of_six (by decide) k

theorem bo_not_native (k : ℕ) : ¬ Under (Stages.startTape k) Named.bo :=
  not_native_of_six (by decide) k

/-- Below p_init the excess shapes are `(4,1)` and `(6,2)` only (A-R807), and
below a native starter `(4,1)` only: the two families differ by one shape. -/
theorem init_excess_alphabet {Q : Pat} (u : Under Named.init Q) (ne : Q≠Named.init) :
    trace Q ⊆ [(4,1),(6,2)] := init_below u ne

end LogicUnity.CrossRepo.RawNativeMissesInit

#print axioms LogicUnity.CrossRepo.RawNativeMissesInit.init_child_not_native
#print axioms LogicUnity.CrossRepo.RawNativeMissesInit.init_not_native
#print axioms LogicUnity.CrossRepo.RawNativeMissesInit.bo_not_native
