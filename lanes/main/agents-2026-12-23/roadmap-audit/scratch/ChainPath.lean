import Lean
import LogicUnity.CrossRepo.GeminiFiniteProofWired
open Lean LogicUnity.CrossRepo
/-- breadth first: the parent of each constant reached from the start -/
partial def bfs (env : Environment) (target : Name) : List Name → Std.HashMap Name Name → Option (Std.HashMap Name Name)
  | [], _ => none
  | front, par => Id.run do
      let mut par := par
      let mut next := []
      for n in front do
        if let some c := env.find? n then
          for m in c.getUsedConstantsAsSet.toList do
            if !par.contains m then
              par := par.insert m n
              next := m :: next
              if m == target then return some par
      return bfs env target next par
def path (env : Environment) (a target : Name) : List Name := Id.run do
  match bfs env target [a] (({} : Std.HashMap Name Name).insert a a) with
  | none => return []
  | some p =>
    let mut x := target
    let mut l := [x]
    for _ in [0:60] do
      let y := p.getD x x
      if y == x then break
      x := y
      l := x :: l
    return l
run_cmd do
  let env ← getEnv
  let t := ``LogicUnity.TrackA.Raw.HasRankRaw
  for a in [``GeminiFiniteProofWired.wo_of_tree_wqo_uncond, ``GeminiFiniteProofWired.covers_clash_uncond, ``GeminiFiniteProofWired.cmpPreorder,
      ``GeminiFiniteProofWired.realizeRoundtrip, ``PointerCover.Stack.Mixed.Normal.QiCode, ``PointerCover.Stack.Mixed.Normal.before,
      ``RoadFiniteProof.Reduce.Covers, ``RoadFiniteProof.Up.tree] do
    logInfo m!"{a}: {path env a t}"
-- the same search when the proof of `digit_scope` is not followed
run_cmd do
  let env ← getEnv
  let t := ``LogicUnity.TrackA.Raw.HasRankRaw
  let start := ({} : Std.HashMap Name Name).insert ``PointerCover.Stack.Mixed.Normal.digit_scope .anonymous
  let a := ``GeminiFiniteProofWired.wo_of_tree_wqo_uncond
  logInfo m!"without digit_scope: {(bfs env t [a] (start.insert a a)).isSome}"
