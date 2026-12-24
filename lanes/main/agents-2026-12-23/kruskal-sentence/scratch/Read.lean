import RoadWeakBaseKrsMain
/-! Second reading of `RoadWeakBaseMain`: which constants occur in the statements; sizes of the new sentences; axioms. -/
open Lean Meta Elab Command
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
/-- constants reachable from an expression through types and values of definitions (not proofs of theorems) -/
partial def reach (env : Environment) (stop : NameSet) (todo : List Name) (seen : NameSet) : NameSet := match todo with
  | [] => seen
  | c :: r => if seen.contains c || stop.contains c then reach env stop r seen else
      match env.find? c with
      | some i => let u := i.type.getUsedConstants ++ (match i with | .defnInfo d => d.value.getUsedConstants | _ => #[])
                  reach env stop (u.toList ++ r) (seen.insert c)
      | none => reach env stop r seen
def four : List Name := [``dCod, ``dcLt, ``dRcg, ``dCov]
run_cmd liftTermElabM do
  let env ← getEnv
  for t in [``rca_main, ``Std.nat_main, ``Std.nat_true, ``ktl_main, ``ktl_notions] do
    let ty := ((env.find? t).get!).type
    let l := ty.getUsedConstants.toList.filter fun n => (`LogicUnity).isPrefixOf n
    logInfo m!"{t}: direct: {l}"
    let sents : List Name := [``ktSent, ``linSent, ``codSent, ``ktlSent, ``oneSent]
    let full := reach env {} ty.getUsedConstants.toList {}
    let part := reach env (NameSet.empty |> fun s => sents.foldl (·.insert ·) s) ty.getUsedConstants.toList {}
    logInfo m!"{t}: direct {four.map fun n => ty.getUsedConstants.contains n}; through definitions {four.map full.contains}; the same without opening the sentences {four.map part.contains}"
def sz {T : ℕ → Type} : {n k : ℕ} → Fml T n k → ℕ
  | _, _, .eq _ _ => 1
  | _, _, .lt _ _ => 1
  | _, _, .mem _ _ => 1
  | _, _, .not φ => sz φ + 1
  | _, _, .and φ ψ => sz φ + sz ψ + 1
  | _, _, .all φ => sz φ + 1
  | _, _, .allS φ => sz φ + 1
elab "#sz " t:term : command => liftTermElabM do
  let e ← Term.elabTerm (← `(sz $t)) (some (mkConst ``Nat)); Term.synthesizeSyntheticMVarsNoPostponing
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (← instantiateMVars e))
  logInfo m!"{t}: {r}"
#sz ktX
#sz ktSent
#sz ktlX
#sz ktlSent
#sz oneX
#sz oneSent
#sz allX
#print axioms tru_ktlSent
#print axioms tru_oneSent
#print axioms tru_allSent
#print axioms ktl_kt_prv
#print axioms ktl_cod_prv
#print axioms kt_one_prv
#print axioms ktlSent_nat
#print axioms oneSent_nat
#print axioms allSent_not
#print axioms ktl_main
#print axioms ktl_notions
#print axioms treesX_iff
#print axioms embs_fe
#print axioms fe_embs
#print axioms rca_main
#print axioms Std.nat_main
#print axioms Std.nat_true
end LogicUnity.CrossRepo.WeakBase.Uni
