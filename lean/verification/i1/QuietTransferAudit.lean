import LogicUnity.Lanes.OpusA12.QuietTransfer
import LogicUnity.Lanes.OpusA13.CeilingClosure

open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8 LogicUnity.Lanes.OpusA12
open scoped Ordinal

example {R : Rows} (hR : presents (· ≤ 1) true R) {a : Ordinal.{0}}
    (ea : (ω : Ordinal.{0})^a=a) :
    ¬ R 1 (a*ω) (a*ω+(a*(1:ℕ)+0)) :=
  moved_base_no_arc hR ea (by simpa using epsilon_pos ea)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.Lanes.OpusA12.lex_lt_iff,
    `LogicUnity.Lanes.OpusA12.lex_eq_iff,
    `LogicUnity.Lanes.OpusA12.moved_lt_iff,
    `LogicUnity.Lanes.OpusA12.moved_eq_iff,
    `LogicUnity.Lanes.OpusA12.inner_lt,
    `LogicUnity.Lanes.OpusA12.eps_mul_omega,
    `LogicUnity.Lanes.OpusA12.principal_eps_mul_omega,
    `LogicUnity.Lanes.OpusA12.tmap_lt_iff,
    `LogicUnity.Lanes.OpusA12.tmap_le_iff,
    `LogicUnity.Lanes.OpusA12.tmap_eq_iff,
    `LogicUnity.Lanes.OpusA12.base_ge,
    `LogicUnity.Lanes.OpusA12.add_small_moved,
    `LogicUnity.Lanes.OpusA12.moved_add_moved_gt,
    `LogicUnity.Lanes.OpusA12.tmap_add_iff,
    `LogicUnity.Lanes.OpusA12.first_epsilon_quiet,
    `LogicUnity.Lanes.OpusA12.moved_rigid,
    `LogicUnity.Lanes.OpusA12.tmap_row_rigid,
    `LogicUnity.Lanes.OpusA12.tmap_eval_quiet,
    `LogicUnity.Lanes.OpusA12.moved_base_no_arc,
        `LogicUnity.Lanes.OpusA12.tmap_eval_first_epsilon,
    `LogicUnity.Lanes.OpusA13.ceiling_has_partner,
    `LogicUnity.Lanes.OpusA13.gamma_of_epsilon_ceiling]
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
