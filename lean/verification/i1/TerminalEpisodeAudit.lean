import LogicUnity.Lanes.AstraA6.TerminalEpisode

open LogicUnity.Lanes.AstraA6 EscapeSite FossilPacketMode

example {d n : ℕ} {g : FossilPacketMode} {s q : EscapeSite d n}
    (h : s.ActivePrefixShift (g.cap q)) :
    q.h < s.h ∧ s.activeRows.take 3 = g.front d q.h s.h :=
  h.cap_front

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.Lanes.AstraA6.EscapeSite.ActiveShift.prefixShift,
    `LogicUnity.Lanes.AstraA6.EscapeSite.ActivePrefixShift.refl,
    `LogicUnity.Lanes.AstraA6.EscapeSite.ActivePrefixShift.trans,
    `LogicUnity.Lanes.AstraA6.EscapeSite.active_length,
    `LogicUnity.Lanes.AstraA6.EscapeSite.ActivePrefixShift.prefix_eq,
    `LogicUnity.Lanes.AstraA6.EscapeSite.PacketEnd.prefixShift,
    `LogicUnity.Lanes.AstraA6.EscapeSite.DirectStep.prefixShift,
    `LogicUnity.Lanes.AstraA6.EscapeSite.direct_path_prefixShift,
    `LogicUnity.Lanes.AstraA6.EscapeSite.packet_episode,
    `LogicUnity.Lanes.AstraA6.EscapeSite.cap_active_rows,
    `LogicUnity.Lanes.AstraA6.EscapeSite.ActivePrefixShift.cap_front,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.episode_origin,
    `LogicUnity.Lanes.AstraA6.EscapeSite.active_prefix_of_pre,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.cap_origin,
    `LogicUnity.Lanes.AstraA6.EscapeSite.beforeLastThree_positive,
    `LogicUnity.Lanes.AstraA6.EscapeSite.advanceAnchor_four_head,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Stage.positive_side_cap,
    `LogicUnity.Lanes.AstraA6.EscapeSite.switched_cap_shape]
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
