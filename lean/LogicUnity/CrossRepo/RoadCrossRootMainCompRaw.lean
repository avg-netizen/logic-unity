import LogicUnity.CrossRepo.RoadCrossRootMainCompLib
import LogicUnity.CrossRepo.BOPathPrimitiveWalk
import LogicUnity.CrossRepo.RoadCrossRootOpsNames
/-!
# The rules and the walks are computable
-/
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawCallOrder BOPath.Above BOPath.Above.Product Walk Calc

@[rcomp] theorem c_rawStep : Computable fun p : Pat × ℕ => rawStep p.1 p.2 := BOPath.Primitive.raw.to_comp
@[rcomp] theorem c_fromEnd : Computable fun p : Row × ℕ => fromEnd p.1 p.2 := by comp
theorem c_rowSyntax : Computable fun p : ℕ × Row × ℕ => OmegaLinedSeeds.rowSyntax p.1 p.2 := by comp
@[rcomp] theorem c_patternSyntax : Computable fun p : Pat => OmegaLinedSeeds.patternSyntax p := by comp
@[rcomp] theorem c_lcp : Computable fun p : Pat × Pat => lcp p.1 p.2 := by comp_rec fun p => p.1.length
@[rcomp] theorem c_copies : Computable fun p : ℕ × Pat × ℕ => RawTransientClosure.copies p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.2
@[rcomp] theorem c_liftAt : Computable fun p : ℕ × ℕ × Pat => liftAt p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_epsStep : Computable fun p : ℕ => epsStep p := by comp
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
