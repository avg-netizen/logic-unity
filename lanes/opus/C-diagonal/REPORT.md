# Lane OpusC / C-diagonal — report (13:56 CST, 2026-12-10)

*Transcribed by the main session from the subagent's final message: the harness did not
let the subagent write this file. Text as delivered, lightly formatted.*

**Outcome.** Goal (1) is not proved, and weak orientation alone cannot give it. Proved: the
diagonal case split (correcting the brief's claim), a same-dimension reduction showing that
dead unequal states are harmless, an exact live counterexample (so any proof of (1) must use
strictness), and a second example refuting "1_i = 2_i = 0" in one case. Exploration
(exact-checked examples plus local search) points to one residual case.

## Lean (`lean/LogicUnity/Lanes/OpusC/`, namespace `LogicUnity.Lanes.OpusC`)

All four build (`lake build LogicUnity.Lanes.OpusC.{Diagonal,DeadTrim,Normalize,Examples}`);
no `sorry`, no `native_decide`; printed theorems use only propext, Classical.choice,
Quot.sound.

1. `Diagonal.lean` (PROVED). `digit_diag_eqs`: in an upper triangular weakly orienting
   interpretation, at every state, f·1 = 0·t, f·2 = 1·f, t·0 = 1·t, t·1 = 2·f on the
   diagonal (the four inequalities sum to 0 = 0). `unequal_diag_cases`: if f_i ≠ t_i then
   (A) f_i = 0, 0_i = 1_i = 0; or (B) t_i = 0, 1_i = 2_i = 0; or (C) 0 < f_i, 0 < t_i,
   0_i = 1_i = 2_i = 0. The brief's claim "f ≠ t forces 1_i = 2_i = 0" is REFUTED in case
   (A): `Examples.patternA_two_free` (exact, weakly orienting, upper triangular, f₁ = 0,
   t₁ = 1, 2₁ = 1).
2. `DeadTrim.lean` (PROVED, any dimension). `Reach I k := ∃ w, 0 < I.eval w 0 k`,
   `CoReach I k := ∃ w, 0 < I.eval w k last`. `zeroRows` / `zeroCols` zero the rows of
   unreachable and the columns of non-co-reachable states, keeping weak orientation and the
   top-right entry of every word (`zeroRows_eval`, `zeroCols_eval`, `trimRC_corner`).
   `equalize_dead`: given a strict rule, a J of the same dimension keeping first entries ≥ 1,
   weak orientation, the strict rule and triangularity, preserving every diagonal equality,
   with zero diagonal at every dead state. `no_strict_of_dead_unequal`: if no upper
   triangular interpretation of dimension d with diag t = diag f has a strict rule, then none
   in which every state with f_i ≠ t_i is unreachable or not co-reachable has one.
3. `Normalize.lean` (PROVED). `normMarkers` zeroes the rows of ◁ other than row 0 and the
   last, and the columns of ▷ other than column 0 and the last (`normMarkers_weak`,
   `normMarkers_strict`, …); `no_strict_of_dead_unequal'`: the same reduction with
   deadness measured after normalizing — the form to combine with `ProofsBitMoments`.
4. `Examples.lean` (PROVED calibration). `live_unequal_exists`: an exact dimension-2
   interpretation, upper triangular, first entries 1, all eleven rules equalities: f = 0 =
   identity; 1 = 2 = t = ◁ = E, E = [[1,1,0],[0,0,0],[0,0,1]]; ▷ = [[1,0,0],[0,0,1],[0,0,1]];
   at state 1, f₁ = 1 ≠ 0 = t₁ (case B), reachable and co-reachable before and after
   normalizing. So "weak orientation + triangular + first entries ⇒ unequal states are
   dead" is false; removing the unequal case needs strictness.

## EXECUTED (local SLSQP search; not proofs) — `live_probe.py`

Liveness: reaching state i through row 0 of ◁ and digit words of length ≤ 2, leaving it
through digit words and the last column of ▷. Live solutions only in case (B) with
f_i = 1, dimensions 2 and 3 (positive control `probe_control.out`, liveness ≈ 9–63).
Liveness ≈ 1e-8 (effectively 0) in dimensions 2 and 3 (`probe3.out`) for case (B) with
f_i ∈ {0.7, 0.9, 1.1, 1.5}, case (A), case (C) with (f, t) = (1, 2), (2, 1), and (0.5, 1)
in dimension 2. Hand derivation (dimension 2 only, not kernel-checked): case (C) live is
impossible. `fffree_lp.py`: extending the bit-polynomial method to case (B) on ff-free
words (degree ≤ 2d − 1) — the LP over Collatz-orbit pairs among ff-free words of lengths
8, 10, 12 is feasible at D = 1 but infeasible at D = 2 and 3; dead as tested.

## CONJECTURE

A live state with f_i ≠ t_i is of case (B) with f_i = 1 (t_i = 1_i = 2_i = 0, 0_i free).
Falsifier: a weakly orienting upper triangular interpretation, markers normalized, with a
live state breaking it.

## What failed / next

No general-dimension proof that cases (A) and (C) are dead (the dimension-2 mechanism —
commutator collinearity, then the l1 corner — is specific; next: generalize along chains
j < i < k with G = PQ − QP). No reduction for live case-(B) states (next: does a live
case-(B) state force every rule gap through it to vanish?).

Files: the four Lean files; `live_probe.py`, `exact_check.py`, `fffree_lp.py`;
`probe2.out` (superseded), `probe3.out`, `probe_control.out`. No existing file edited, no
git, `LogicUnity.lean` untouched.
