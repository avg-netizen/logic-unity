import LogicUnity.CrossRepo.RoadMatrixTapeTypes
/-! Which theorems use the values of the patterns (`PatMat.val`)? -/
open Lean in
partial def deps (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: l, s => if s.contains n then deps env l s else
    match env.find? n with
    | none => deps env l (s.insert n)
    | some c => deps env (c.getUsedConstantsAsSet.toList ++ l) (s.insert n)
open Lean Elab Command LogicUnity.CrossRepo RoadMatrixBridge RoadMatrixTapeTypes in
run_cmd do
  let env ← getEnv
  for n in [``form_expand, ``good_form, ``standard_iff, ``form_inj, ``lt_iff_form, ``stdLt_wf_of_ranked, ``RoadMatrixTapeTypes.standard_acc, ``rankWitness_ranked, ``rankWitness_type] do
    logInfo m!"{n}: PatMat.val used: {(deps env [n] {}).contains ``PatMat.val}"
