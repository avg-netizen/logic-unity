import LogicUnity.CrossRepo.UnitForestNormalization
import LogicUnity.CrossRepo.RnLimitIterationSource

/-! Focused total-UnitForest normalization gate. Universal results are kernel
proofs. The concrete transient checks below use only kernel reduction. -/

open Ordinal LogicUnity.TrackA
open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open LogicUnity.CrossRepo.UnitForestJEvaluation
open LogicUnity.CrossRepo.UnitForestNormalization
open LogicUnity.CrossRepo.RnLimitIterationSource
open LogicUnity.CrossRepo.RnLimitRowCode
open scoped Ordinal

example (a : Ordinal.{0}) : ω ^ J 1 a = J 1 a := J_one_fixed a

example {a z : Ordinal.{0}} (h : ∀ y : Ordinal.{0}, a < ε_ y ↔ z ≤ y) :
    J 1 a = ε_ z := J_one_eq_eps_of_least h

example (a l : Ordinal.{0}) (h : 2 ≤ l) : J l a = J l (J 1 a) :=
  J_ge_two_eq_J_one a l h

example {a : Code} (h : a.Good) :
    (nextEpsilonIndex a).Good ∧
      ∀ z : Ordinal.{0}, eval a < ε_ z ↔ eval (nextEpsilonIndex a) ≤ z :=
  nextEpsilonIndex_spec h

example (u : U) : (normalizeU u).Good ∧ eval (normalizeU u) = U.t u :=
  normalizeU_spec u

example (u : U) : HasRankU u (eval (normalizeU u)) := normalizeU_rank u

example (u v : U) :
    less (normalizeU u) (normalizeU v) = true ↔ U.t u < U.t v := normalizeU_less u v

example (u v : U) : normalizeU u = normalizeU v ↔ U.t u = U.t v := normalizeU_eq u v

example {c : Code} (h : c.Good) : ∃ u : U, normalizeU u = c := normalizeU_surjective h

example {u : U} (h : U.steps u ≠ 0) : normalizeU (U.M u) = normalizeU u := normalizeU_M h

example {u : U} (h : U.Lim u) (m : ℕ) :
    less (normalizeU (U.E m u)) (normalizeU u) = true := normalizeU_E_lt h m

example {u : U} (h : U.Lim u) :
    (⨆ m : ℕ, eval (normalizeU (U.E (m + 1) u))) = eval (normalizeU u) :=
  normalizeU_E_iSup h

example : normalizeU (.unit .nil (.child .nil .nil)) = .eps .zero := by
  simp [normalizeU, evaluateJ, oneCode, nextEpsilonIndex, plus, power]
example : nextEpsilonIndex (.eps .zero) = oneCode := by
  simp [nextEpsilonIndex, plus]

-- With power^[0] zero = zero, the baseline count is 2^m + 2.
example : normalizeU (U.E 0 (repeated 0 0)) = power^[3] .zero := by
  simp [repeated_E, enclose, U.repUnit, leaves, U.rep,
    normalizeU, evaluateJ, plus, power, Function.iterate_succ_apply']
example : normalizeU (U.E 1 (repeated 0 0)) = power^[4] .zero := by
  simp [repeated_E, enclose, U.repUnit, leaves, U.rep,
    normalizeU, evaluateJ, plus, power, less, Code.head, Function.iterate_succ_apply']
example : normalizeU (U.E 2 (repeated 0 0)) = power^[6] .zero := by
  simp [repeated_E, enclose, U.repUnit, leaves, U.rep,
    normalizeU, evaluateJ, plus, power, less, Code.head, Function.iterate_succ_apply']

-- Positive bases have the distinct exponent count 2^m + 1.
example : normalizeU (U.E 0 (repeated 0 1)) =
    power^[2] (plus (.eps .zero) (.eps .zero)) := by
  simp [repeated_E, enclose, U.repUnit, leaves, U.rep,
    normalizeU, evaluateJ, nextEpsilonIndex, oneCode,
    plus, power, less, makeNode, Code.isAtom, Code.head, Code.coeff, Code.tail,
    Function.iterate_succ_apply']
example : normalizeU (U.E 1 (repeated 0 1)) =
    power^[3] (plus (.eps .zero) (.eps .zero)) := by
  simp [repeated_E, enclose, U.repUnit, leaves, U.rep,
    normalizeU, evaluateJ, nextEpsilonIndex, oneCode,
    plus, power, less, makeNode, Code.isAtom, Code.head, Code.coeff, Code.tail,
    Function.iterate_succ_apply']
example : normalizeU (U.E 1 (repeated 0 2)) =
    power^[3] (plus (.eps oneCode) (.eps oneCode)) := by
  simp [repeated_E, enclose, U.repUnit, leaves, U.rep,
    normalizeU, evaluateJ, nextEpsilonIndex, oneCode,
    plus, power, less, makeNode, Code.isAtom, Code.head, Code.coeff, Code.tail,
    Function.iterate_succ_apply']

#print axioms LogicUnity.CrossRepo.UnitForestJEvaluation.J_one_eq_eps_of_least
#print axioms LogicUnity.CrossRepo.UnitForestJEvaluation.J_ge_two_eq_J_one
#print axioms LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_spec
#print axioms LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_M
#print axioms LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_E_iSup

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.UnitForestJEvaluation.J_one_fixed,
    `LogicUnity.CrossRepo.UnitForestJEvaluation.J_one_eq_eps_of_least,
    `LogicUnity.CrossRepo.UnitForestJEvaluation.J_ge_two_eq_J_one,
    `LogicUnity.CrossRepo.UnitForestJEvaluation.J_add_one_eq_eps_of_least,
    `LogicUnity.CrossRepo.UnitForestNormalization.nextEpsilonIndex_spec,
    `LogicUnity.CrossRepo.UnitForestNormalization.predecessorIndex_spec,
    `LogicUnity.CrossRepo.UnitForestNormalization.evaluateJ_spec,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_spec,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_good,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_eval,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_rank,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_less,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_eq,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_surjective,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_M,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_leaf,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_E_lt,
    `LogicUnity.CrossRepo.UnitForestNormalization.normalizeU_E_iSup]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if (`LogicUnity).isPrefixOf name then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration: {name}"
      if let .thmInfo _ := info then
        let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {name}: {unexpected}"
        checked := checked + 1
  if checked == 0 then
    throwError "The UnitForest audit found no target theorems"
  logInfo m!"UnitForest normalization axiom audit passed for {checked} theorems; {required.size} required interfaces; 12 typed examples; 8 kernel execution checks; allowed axioms: propext, Classical.choice, Quot.sound"
