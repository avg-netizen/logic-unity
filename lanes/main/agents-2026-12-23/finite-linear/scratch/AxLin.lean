import LogicUnity.CrossRepo.RoadWeakBaseLinCod
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadWeakBaseLin".isPrefixOf m) || ("LogicUnity.CrossRepo.RoadWeakBaseFo".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni
#print axioms tru_ktSent
#print axioms tru_srcSent
#print axioms kt_src_prv
#print axioms ktSent_nat
#print axioms srcSent_nat
#print axioms revSent_not
#print axioms tru_linSent
#print axioms tru_codSent
#print axioms tru_covSent
#print axioms lin_prv
#print axioms kt_cod_prv
#print axioms kt_cov_prv
#print axioms codSent_nat
#print axioms eqSent_not
#check @kt_cod_prv
#check @lin_prv
/-- atomic formulas, connectives and quantifiers -/
def sz {T : ℕ → Type} : {n k : ℕ} → Fml T n k → ℕ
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
  logInfo m!"size {t}: {r}"
#sz ktX
#sz ktSent
-- not `srcSent`: writing the formula out needs more memory than an ordinary run has
