import LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon

namespace LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon
open Ordinal Proofs.Dec8
open scoped Ordinal

def baseOne : EffectiveEpsilonCore.Code := .node .zero 1 .zero
def baseOmega : EffectiveEpsilonCore.Code := .node baseOne 1 .zero
def baseOmegaPowOmega : EffectiveEpsilonCore.Code := .node baseOmega 1 .zero

def atOmega : Index :=
  ⟨baseOmega,(EffectiveEpsilonCore.valid_iff _).mp (by cbv)⟩

def atOmegaPowOmega : Index :=
  ⟨baseOmegaPowOmega,(EffectiveEpsilonCore.valid_iff _).mp (by cbv)⟩

def wideSource : Code := .eps atOmegaPowOmega
def doubleSource : Code := EpsilonAlphabet.plus wideSource wideSource
def admittedOffset : Code := EpsilonAlphabet.plus doubleSource (liftBase baseOmega)
def rejectedOffset : Code := EpsilonAlphabet.plus admittedOffset (liftBase baseOne)

theorem transfinite_runtime_controls :
    EpsilonAlphabet.valid wideSource=true ∧
    EpsilonAlphabet.less (.eps atOmega) wideSource=true ∧
    rowOne wideSource admittedOffset=true ∧ rowOne wideSource rejectedOffset=false ∧
    EpsilonAlphabet.addBit doubleSource (liftBase baseOmega) admittedOffset=true := by cbv

#eval [EpsilonAlphabet.less (.eps atOmega) wideSource,
       rowOne wideSource admittedOffset,rowOne wideSource rejectedOffset]

#print axioms transfinite_runtime_controls
end LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon
