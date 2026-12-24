import LogicUnity.CrossRepo.RoadWeakBaseLinTree
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
/-- atomic formulas, connectives and quantifiers -/
def sz : {n k : ℕ} → Fml Tm n k → ℕ
  | _, _, .eq _ _ => 1
  | _, _, .lt _ _ => 1
  | _, _, .mem _ _ => 1
  | _, _, .not φ => sz φ + 1
  | _, _, .and φ ψ => sz φ + sz ψ + 1
  | _, _, .all φ => sz φ + 1
  | _, _, .allS φ => sz φ + 1
open Lean Meta Elab Command in
elab "#sz " t:term : command => liftTermElabM do
  let e ← Term.elabTerm (← `(sz $t)) (some (mkConst ``Nat)); Term.synthesizeSyntheticMVarsNoPostponing
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (← instantiateMVars e))
  logInfo m!"{r}"
#sz dTr.φ
#sz dEmb.φ
#sz dKT.φ
end LogicUnity.CrossRepo.WeakBase.Uni
