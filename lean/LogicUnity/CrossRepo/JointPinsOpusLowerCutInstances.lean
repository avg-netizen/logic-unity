import LogicUnity.CrossRepo.JointPinsOpusLowerCut
import LogicUnity.CrossRepo.JointPinsEps0StageOneClosure

/-!
# `LowerCut` covers the cuts already proved

The closure results proved one threshold at a time (`< ω²` in `JointPinsCutPrefixLowering`,
`< ε₀` in `JointPinsEps0StageOneClosure`) are instances of
`JointPinsOpusLowerCut.stageOne_E1_coreLimit_of_lowerCut`.  `JointPinsEps0StageOneClosure`
carries its own copy of `CutLowerData`; `lowerCut_of_eps0Cut` converts it.
-/

namespace LogicUnity.CrossRepo.JointPinsOpusLowerCutInstances

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsOpusLowerCut
open Ordinal

set_option linter.unusedSectionVars false

universe u

/-- The `ε₀`-module's copy of `CutLowerData` gives a `LowerCut`. -/
theorem lowerCut_of_eps0Cut {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {B : Ω}
    (h : JointPinsEps0StageOneClosure.CutLowerData B) : LowerCut B :=
  ⟨h.pinnedDownIn, h.lowerBelow⟩

theorem lowerCut_omega_sq : LowerCut ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0})) :=
  lowerCut_of_cutLowerData JointPinsCutPrefixLowering.cutLowerData_omega_sq

theorem lowerCut_eps0 : LowerCut JointPinsZfcEps0Calibration.eps0 :=
  lowerCut_of_eps0Cut JointPinsEps0StageOneClosure.cutLowerData_eps0

/-- The `< ε₀` threshold as an instance of the general law. -/
theorem stageOne_E1_coreLimit_of_lt_eps0 {p : Ordinal.{0}}
    (hp : p < JointPinsZfcEps0Calibration.eps0) :
    E 1 (cons p (fun _ => (iterCore ordinal_omegaRegular 1).1))
      (cons p (fun _ => coreLimit ordinal_omegaRegular)) :=
  stageOne_E1_coreLimit_of_lowerCut ordinal_omegaRegular lowerCut_eps0 hp

end LogicUnity.CrossRepo.JointPinsOpusLowerCutInstances

open LogicUnity.CrossRepo.JointPinsOpusLowerCutInstances in
#print axioms lowerCut_eps0
open LogicUnity.CrossRepo.JointPinsOpusLowerCutInstances in
#print axioms stageOne_E1_coreLimit_of_lt_eps0
