import Lean
import LogicUnity.CrossRepo.GeminiFiniteProofWired
open Lean LogicUnity.CrossRepo
#check @GeminiFiniteProofWired.wo_of_tree_wqo_uncond
#check @GeminiFiniteProofWired.covers_clash_uncond
#print axioms GeminiFiniteProofWired.wo_of_tree_wqo_uncond
/-- all constants of the project (not mathlib) that a proof rests on -/
partial def go (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: r, s => if s.contains n then go env r s else
      match env.find? n with
      | none => go env r s
      | some c => go env (c.getUsedConstantsAsSet.toList ++ r) (s.insert n)
run_cmd do
  let env ← getEnv
  let s := go env [``GeminiFiniteProofWired.wo_of_tree_wqo_uncond] {}
  logInfo m!"constants {s.toList.length}"
  let p := s.toList.filter fun n => (`LogicUnity).isPrefixOf n
  logInfo m!"project constants {p.length}"
  for w in ["covers_mono", "HasRankRaw", "cmpExpr_spec", "cmpFuel_correct", "toExpr_spec", "qiWellOrder", "cnfVal", "Jumps", "rank"] do
    let h := p.filter fun n => (n.toString.splitOn w).length > 1
    logInfo m!"{w}: {h.take 5}"
  let o := p.filter fun n => match env.find? n with
    | some c => c.getUsedConstantsAsSet.contains ``Ordinal || c.getUsedConstantsAsSet.contains ``ONote.repr || c.getUsedConstantsAsSet.contains ``NONote.repr
    | none => false
  logInfo m!"project constants that mention ordinals: {o}"
