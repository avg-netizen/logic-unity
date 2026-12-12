import LogicUnity.CrossRepo.RawMacroRank

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.Window.Literal

example {I : Pat → Prop} (N : Normalizer I) (p : Subtype I) :
    (∃ a, HasRankRaw p.1 a) ↔ Acc N.Calls p :=
  N.rank_iff_calls_acc p

example {I : Pat → Prop} (N : Normalizer I) {v : Subtype I → Ordinal.{0}}
    (laws : N.Values v) {p : Subtype I} (h : Acc N.Calls p) : HasRankRaw p.1 (v p) :=
  N.exact_rank laws h

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.Window.Literal.Silent.rank_iff,
    `LogicUnity.CrossRepo.Window.Literal.Silent.calls,
    `LogicUnity.CrossRepo.Window.Literal.ranked_normalizes,
    `LogicUnity.CrossRepo.Window.Literal.Silent.normal_unique,
    `LogicUnity.CrossRepo.Window.Literal.CoreCall.raw_step,
    `LogicUnity.CrossRepo.Window.Literal.Normalizer.calls_raw,
    `LogicUnity.CrossRepo.Window.Literal.Normalizer.rank_calls_acc,
    `LogicUnity.CrossRepo.Window.Literal.Normalizer.rank_of_calls_acc,
    `LogicUnity.CrossRepo.Window.Literal.Normalizer.rank_iff_calls_acc,
    `LogicUnity.CrossRepo.Window.Literal.Normalizer.ranks_of_measure,
    `LogicUnity.CrossRepo.Window.Literal.Normalizer.values_of_ranks,
    `LogicUnity.CrossRepo.Window.Literal.Normalizer.exact_rank]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing required theorem: {name}"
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
  logInfo m!"Checked {required.size} required theorems and {checked} Unity theorems; only standard axioms"
