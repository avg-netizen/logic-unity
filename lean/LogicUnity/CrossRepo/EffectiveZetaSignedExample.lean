import LogicUnity.CrossRepo.EffectiveZetaSigned

namespace LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open Ordinal Proofs.Dec8 Proofs.N61 OriginalProblems.Patterns
open scoped Ordinal

def e₀ : Code := .eps .zero
def second : Code := .eps e₀
def third : Code := .eps second
def eDouble : Code := plus third third
def atCap : Code := plus eDouble second
def pastCap : Code := plus atCap (.node .zero 1 .zero)

theorem above_fixed_depth_supplier : EffectiveTransfiniteEpsilon.segmentTop<eval third := by
  have h : (ω : Ordinal.{0})<ε_ (0:Ordinal.{0}) := omega0_lt_epsilon 0
  have h' : EffectiveEpsilonCore.segmentTop<eval second := (isNormal_veblen 1).strictMono h
  exact (isNormal_veblen 1).strictMono h'

theorem fixed_point_fragment_runtime :
    valid third=true ∧ rowOne third atCap=true ∧ rowOne third pastCap=false ∧
    addBit eDouble second atCap=true := by cbv

theorem direct_window_runtime :
    birth third=3 ∧ birth atCap=4 ∧ birth pastCap=4 ∧
    inWindow 3 third=true ∧ inWindow 3 atCap=false ∧
    chartBirth [third,atCap,pastCap]=4 := by cbv

#eval [valid third,rowOne third atCap,rowOne third pastCap]

#print axioms above_fixed_depth_supplier
#print axioms fixed_point_fragment_runtime
end LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
