# Draft: branch (i) of the moving-order obstruction (transported caps)

2026-12-15 · Claude subagent (Lean), component 4 (rank existence, `general_i1`),
Candidate A. Lean: `lean/LogicUnity/CrossRepo/AppMovingCapWF.lean` (new; imports
`AppMovingIterationInterface` and `RawMCompletionGrowth`). Checked with
`lake env lean` and `lake build LogicUnity.CrossRepo.AppMovingCapWF`. Every
`#print axioms` report is `propext`, `Classical.choice` and `Quot.sound`, or a subset.
There is no `sorry`, no `native_decide` and no `decide`. No existing file was edited.

## Outcome in one paragraph

Neither well-foundedness of `CapLT` nor a counterexample is proved. The branch is
reduced to one blocking statement, and that statement is now shown to be
**equivalent** to the transported-cap half. It is also **necessary** for Dot's whole
moving route (`general_rank_of_accessible_roots`), not merely sufficient. The statement
is purely about the embedding algebra on ℕ. Let `e_s = act(u_(s+2))`. The direct limit
of the critical levels ℕ along the self-application iteration must be well-founded, one
band `[κ(s+2+b), κ(s+3+b))` at a time (`BandWF b`). Two checked criteria refute a
band: recurring bottom gaps, or a single "overtaking" `e_s y < e_(s+k) y`. Under the
moving route, the second criterion gives a new necessary pointwise law:
`act(u_(s+k+2)) ≤ act(u_(s+2))` on every critical level.

## 1. Transport is one iterated map  [PROVED]

* `step_succ_step`, `iterate_succ_step`: `e_(s+1) ∘ e_s = e_s ∘ e_s`, so
  `e_(s+1)^d ∘ e_s = e_s^(d+1)`. This follows from `transition_iterates` and `act_app`.
* `top_future`: `(S.future d).localCap.top = e_(S.stage)^d (S.localCap.top)`. Crossing d
  stages is the d-th power of the starting stage's own map, not a composite of different
  maps.
* `capLT_iff`: `CapLT X Y ↔ DLim (stage X, top X) (stage Y, top Y)`, where
  `DLim (s',x') (s,x) := ∃ d, s' = s+d ∧ x' < e_s^d x`. The words play no role.

## 2. Exact reduction to bands  [PROVED]

* `cls p` is 0 below the moving pivot κ(s+2), and b+1 in band b. `cls_mono` says it
  never increases along `DLim`. This is the ℕ-valued measure that does not increase
  under transport.
* `acc_fixed`: the region below the pivot is fixed by every later map, so it is always
  accessible.
* `acc_of_bands r`: on the rail `top ≤ κ(stage+2+r)`, the bands b < r suffice. The rail's
  top point κ(s+2+r) needs nothing, because its predecessors drop a band.
* `dlim_wf_iff_bands`: `WellFounded DLim ↔ ∀ b, BandWF b`.
* `capLT_wf_iff`, `capLT_wf_iff_bands`: `WellFounded CapLT ↔ WellFounded DLim ↔ ∀ b,
  BandWF b`. Levels ≤ κ₀ are handled by `acc_fixed`. Higher levels are lifted to states
  with the generator as their word.
* `rail_wf_of_bands`, `band_of_rail_wf`, `rails_wf_iff_bands`: the per-rail form that
  `general_rank_of_two_bounded` consumes. Rail b+1 detects band b exactly.
* `general_rank_of_bands`: (∀ b, `BandWF b`) together with Dot's same-cap half gives
  `∀ P, Valid P → Ranked P`.

## 3. Necessity for the moving route  [PROVED]

* `below_of_capLT`: a falling transported cap is already a single `Below` step.
* `bands_of_accessible_roots`: if every realized state is `Below`-accessible (the exact
  hypothesis of `general_rank_of_accessible_roots`), then every band is well-founded.
  The proof uses the realized stage-0 root of `roots (b+1)` (height κ(b+4)), which
  dominates all of band b at every stage. `bands_of_moving_wf` is the corollary for
  global `WellFounded Below`.

So `∀ b, BandWF b` cannot be avoided on this route. If it fails, the moving semantic
order fails too, and `general_i1` would need a different realization rather than a
better observer.

## 4. Refutation criteria  [PROVED]

* `not_bandWF_of_gaps` (and `rail_not_wf_of_gaps` on states): suppose that for
  infinitely many s, κ(s+2+b)+1 < κ(s+3+b) and κ(s+3+b)+1 < e_s(κ(s+2+b)+1). Then band b
  is ill-founded. The descent is the points (s, κ(s+2+b)+1) at the gap stages.
* `app_transition`, `step_intertwine`: t_s · t_(s+k) = t_(s+k+1), so e_(n+1) ∘ e_s =
  e_s ∘ e_n for every n ≥ s. The map (n,x) ↦ (n+1, e_s x) is an order embedding of the
  tail system from stage s into itself, and it preserves bands (`band_push`).
* `not_bandWF_of_shift_up`: a single overtaking e_s y < e_(s+k) y, with (s+k, y) in band
  b, refutes `BandWF b`. Push the one-step descent forward by e_s; it then repeats
  forever (`shift_up_chain`).
* `step_antitone_of_wf`, `step_antitone_of_accessible_roots`: a well-founded direct limit
  forces e_(s+k) ≤ e_s pointwise. In particular Dot's hypothesis forces
  act(u_(s+k+2)) y ≤ act(u_(s+2)) y for all s, k, y.

## 5. Blocking lemma (exact)

```lean
-- AppMovingCapWF.BandWF, for E = canonicalAlgebra H, g = generator:
def BandWF (b : ℕ) : Prop :=
  WellFounded (fun X Y : {p : ℕ × ℕ // Band E g b p} => DLim E g X.1 Y.1)
-- needed:  ∀ b, BandWF (canonicalAlgebra (leveled_of_F h)) generator b
```

It is equivalent to `WellFounded CapLT` (§2), and it is implied by the hypothesis of
`general_rank_of_accessible_roots` (§3).

## 6. Status and expectations

* **CONJECTURE (heuristic, not checked).** Through the Dougherty–Jech identification of ℕ
  with the critical points of A_j, `DLim` is the critical-point part of the ω-th iterate
  of k = u₂ = j·(j·j) along k_(n+1) = k_(n)·k_(n). So well-foundedness of that iterate,
  an iterability-type hypothesis, should give ∀ b `BandWF b`. If so, it would also give
  the law k_(n+m) ≤ k_(n) on critical points. A ZFC proof would have to explain why
  neither bottom gaps nor overtakings occur at astronomically high levels: e_s on band 0
  already moves through levels above F(4) once s ≥ 1. A finite computation cannot settle
  either criterion beyond stage 0, so none was run.
* What is not done: no ordinal chart converse (WF ⇒ `cap_wf_of_charts` charts). It is not
  needed, since §2 gives the exact equivalence directly. The realized-only variant
  (restricting `Below` to realized endpoints, which `raw_accessibility` actually uses)
  was not analysed. Bands b ≥ 1 are not reduced to band 0.
