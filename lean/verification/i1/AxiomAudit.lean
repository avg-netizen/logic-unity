import LogicUnity.CrossRepo.WindowFiniteSpectrum
import LogicUnity.CrossRepo.WindowDelay
import LogicUnity.Lanes.AstraA6.ResetSeparation

/-! Focused I-1 continuation audit. It checks the new interfaces and the
transitive axioms of all imported LogicUnity theorems. -/

open Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.CrossRepo.Window LogicUnity.CrossRepo.Window.Machine
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6 BlockAmplification FossilPacketMode EscapeSite

private abbrev AuditOrdinal := Ordinal.{0}

example {D : Machine} {size : ℕ → ℕ} {R : Rows}
    (C : D.Coherent size) (value : ℕ → ℕ → AuditOrdinal)
    (order : ∀ n i j, j < size n → i < j → value n i < value n j)
    (witness : D.PreservesMinimalWitnesses size value R) : D.Ranked size :=
  protected_minima_ranked C value order witness

example {D : Machine} {size : ℕ → ℕ} {R : Rows}
    (C : D.Coherent size) (value : ℕ → ℕ → AuditOrdinal)
    (order : ∀ n i j, j < size n → i < j → value n i < value n j)
    (bounded : ∀ n i, i < size n → ∃ b, ∀ k,
      value (n+k) (D.lift n i k) ∈ pool R b) : D.Ranked size :=
  bounded_witness_ranked C value order bounded

example (c : Clock) (n i : ℕ) (positive : 0 < i) (valid : i < dyadicSize n) :
    (∃ a, c.machine.Rank (.cut n i) a) ↔ c.Settles :=
  c.rank_iff_settles n i positive valid

example (c : Clock) (t k i : ℕ) (valid : i < dyadicSize t) :
    ((c.restarted t).stopped (t+k)).machine.Rank (.cut t i) ((2^k*i : ℕ) : AuditOrdinal) :=
  c.finite_continuation_rank t k i valid

example (c : Clock) (t : ℕ) :
    (∀ n i m, n+m ≤ t →
      (c.stopped t).machine.lift n i m = c.machine.lift n i m ∧
      (c.restarted t).machine.lift n i m = c.machine.lift n i m) ∧
    (c.stopped t).machine.Ranked dyadicSize ∧
    ¬ (c.restarted t).machine.Ranked dyadicSize :=
  c.finite_prefix_separation t

example {d n : ℕ} {s t : EscapeSite d n} (h : Reset t s) {a : ℕ}
    (lo : t.h - (t.v-t.h+3) ≤ a) (hi : a < t.h) :
    ∀ r ∈ t.activeRows, a ∉ r.1 := h.owner_gap lo hi

example (d n : ℕ) (x y : Bool) : ¬ Resumes d n x y :=
  not_resumes d n x y

example {d n : ℕ} {s t : EscapeSite d n} (h : Reset t s) :
    ∀ u, ¬ Reset u t := fun _ => h.no_next

example {d n : ℕ} {g : FossilPacketMode} {s v : EscapeSite d n}
    (h : Reset (g.cap v) s) : v.h+7 ≤ v.v := h.cap_gap

example :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} {five : Bool} (u t : EscapeSite d n), SevenRequest five u →
        EndReset t (u.seven five) → anchors.Ranked t :=
  bo_rank_iff_outside_resets

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.Window.Machine.scale_exact,
    `LogicUnity.CrossRepo.Window.Machine.finite_range_recurrent,
    `LogicUnity.CrossRepo.Window.Machine.finite_range_tailMinimum,
    `LogicUnity.CrossRepo.Window.Machine.TailMinimum.unique,
    `LogicUnity.CrossRepo.Window.Machine.TailMinimum.shift,
    `LogicUnity.CrossRepo.Window.Machine.TailMinimum.lt,
    `LogicUnity.CrossRepo.Window.Machine.finite_spectrum_labels,
    `LogicUnity.CrossRepo.Window.Machine.finite_spectrum_ranked,
    `LogicUnity.CrossRepo.Window.Machine.minimal_coordinate_spectrum,
    `LogicUnity.CrossRepo.Window.Machine.minimal_witness_ranked,
    `LogicUnity.CrossRepo.Window.Machine.protected_minima_ranked,
    `LogicUnity.CrossRepo.Window.Machine.bounded_witness_ranked,
    `LogicUnity.CrossRepo.Window.Machine.Clock.coherent,
    `LogicUnity.CrossRepo.Window.Machine.Clock.exact,
    `LogicUnity.CrossRepo.Window.Machine.Clock.rank_after,
    `LogicUnity.CrossRepo.Window.Machine.Clock.finite_rank,
    `LogicUnity.CrossRepo.Window.Machine.Clock.no_rank_of_growth,
    `LogicUnity.CrossRepo.Window.Machine.Clock.rank_iff_settles,
    `LogicUnity.CrossRepo.Window.Machine.Clock.rank_finite,
    `LogicUnity.CrossRepo.Window.Machine.Clock.rank_lt_omega,
    `LogicUnity.CrossRepo.Window.Machine.Clock.stopped_ranked,
    `LogicUnity.CrossRepo.Window.Machine.Clock.finite_continuation_rank,
    `LogicUnity.CrossRepo.Window.Machine.Clock.restarted_no_rank,
    `LogicUnity.CrossRepo.Window.Machine.Clock.prefix_agree,
    `LogicUnity.CrossRepo.Window.Machine.Clock.finite_prefix_separation,
    `LogicUnity.Lanes.AstraA6.EscapeSite.ActiveShift.omits,
    `LogicUnity.Lanes.AstraA6.EscapeSite.terminal_packet_direct,
    `LogicUnity.Lanes.AstraA6.EscapeSite.PacketEnd.owner_gap,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.owner_gap,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.four_owner_gap,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.active_reference,
    `LogicUnity.Lanes.AstraA6.EscapeSite.cap_previous_owner,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.cap_gap,
    `LogicUnity.Lanes.AstraA6.EscapeSite.seven_previous_owner,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.not_seven,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.outside,
    `LogicUnity.Lanes.AstraA6.EscapeSite.Reset.no_next,
    `LogicUnity.Lanes.AstraA6.EscapeSite.reset_wf,
    `LogicUnity.Lanes.AstraA6.EscapeSite.not_resumes,
    `LogicUnity.Lanes.AstraA6.EscapeSite.endReset_iff_reset,
    `LogicUnity.Lanes.AstraA6.EscapeSite.rank_iff_outside_resets,
    `LogicUnity.Lanes.AstraA6.bo_rank_iff_outside_resets]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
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
  if checked == 0 then
    throwError "The I-1 audit found no target theorems"
  logInfo m!"Axiom audit passed for {checked} theorems; allowed axioms: propext, Classical.choice, Quot.sound"
