import LogicUnity.CrossRepo.GeminiCrossRootRestDecide3
import LogicUnity.CrossRepo.RoadCrossRootMainOpen
/-! What `decRestK` decides, whether it is executable code, and what it lacks for `RestDecided`. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RestRead
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RoadCrossRoot RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open GeminiCrossRootRestDecide3 (decRestK decClosingG decExprG decIndexG decExistsMK mBound kBound)
open scoped Ordinal
/-- its Boolean function has everything that `RestDecided` asks for, on ALL tapes, except `Computable` -/
theorem have_all : ∃ f : Pat → Bool, ∀ P, f P = true ↔ RestK P := ⟨fun P => @decide _ (decRestK P), fun P => @decide_eq_true_iff _ (decRestK P)⟩
/-- the missing step, exactly -/
theorem missing (c : Computable fun P : Pat => @decide _ (decRestK P)) : Open.RestDecided := ⟨_, c, fun P _ _ _ => @decide_eq_true_iff _ (decRestK P)⟩
/-- but the statement `have_all` is empty as a statement: classically every predicate has such a function -/
theorem have_all_trivial (K : Pat → Prop) : ∃ f : Pat → Bool, ∀ P, f P = true ↔ K P := by classical exact ⟨fun P => decide (K P), fun P => decide_eq_true_iff⟩
/-- names on the class with `RestK` need no decision of `RestK` (`nameR` is the old program; no decidability in the hypotheses) -/
theorem names_without {P : Pat} {x : Ordinal.{0}} (h : OrdR P) (t : Calc.Target P x) : ∃ n, (Calc.Gen.nameR n P).isSome = true := nameR_some h t
/-- the names target looks only at the tapes of its class, so no test for a class is needed -/
theorem names_on_class {K : Pat → Prop} {f g : Pat →. CutAddr} (e : ∀ P, K P → f P = g P) (h : Open.NamesBy K f) : Open.NamesBy K g := fun P x k v r l => e P k ▸ h P x k v r l
#print axioms missing
#print axioms names_without
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for n in [``decRestK, ``decClosingG, ``decExprG, ``decIndexG, ``decExistsMK, ``mBound, ``kBound] do
    logInfo m!"{n}: noncomputable {isNoncomputable env n}; compiled code {(IR.findEnvDecl env n).isSome}"
end LogicUnity.CrossRepo.RestRead
