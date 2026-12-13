import LogicUnity.CrossRepo.EffectiveEpsilonCore

namespace LogicUnity.CrossRepo.EffectiveEpsilonCore

def unit : Code := power .zero
def omegaCode : Code := power unit
def firstShort : Code := power omegaCode
def epsilonZero : Code := .eps 0

/-- Test both first-row branches and their immediate stopping points. -/
theorem effective_core_control :
    rowOne firstShort (plus firstShort unit)=true ∧
    rowOne firstShort (plus (plus firstShort unit) unit)=false ∧
    rowOne epsilonZero (plus epsilonZero epsilonZero)=true ∧
    rowOne epsilonZero (plus (plus epsilonZero epsilonZero) unit)=false ∧
    addBit unit omegaCode omegaCode=true ∧ addBit omegaCode unit omegaCode=false ∧
    epsilonZero∈window 1 ∧ unit∈window 1 := by
  cbv
  exact ⟨List.Mem.tail _ (List.Mem.head _),List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩

#print axioms effective_core_control
end LogicUnity.CrossRepo.EffectiveEpsilonCore

open LogicUnity.CrossRepo.EffectiveEpsilonCore in
#eval [rowOne firstShort (plus firstShort unit),
  rowOne firstShort (plus (plus firstShort unit) unit),
  rowOne epsilonZero (plus epsilonZero epsilonZero),
  rowOne epsilonZero (plus (plus epsilonZero epsilonZero) unit),
  addBit unit omegaCode omegaCode,addBit omegaCode unit omegaCode]
