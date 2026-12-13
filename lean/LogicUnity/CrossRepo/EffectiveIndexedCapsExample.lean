import LogicUnity.CrossRepo.EffectiveIndexedCaps
import LogicUnity.CrossRepo.EffectiveEpsilonCoreExample

namespace LogicUnity.CrossRepo.EffectiveIndexedCaps
open EffectiveEpsilonCore

/-- At index omega^omega the transfinite tail omega is included
and the next point is excluded. Finite positive indices stop
right at the double. -/
theorem indexed_row_control :
    doubleRowCheck firstShort omegaCode=true ∧
    doubleRowCheck firstShort (plus omegaCode unit)=false ∧
    doubleRowCheck unit .zero=true ∧ doubleRowCheck unit unit=false := by cbv

#print axioms indexed_row_control
end LogicUnity.CrossRepo.EffectiveIndexedCaps
