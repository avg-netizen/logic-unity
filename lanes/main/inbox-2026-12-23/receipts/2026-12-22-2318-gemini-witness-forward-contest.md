# WITNESSES (F): Arbitrary-Height Structure of the Raised-Contest Window Criterion

- **Date**: 2026-12-22 23:18 CST
- **Target**: Active 3 — WITNESSES (F) (`Window q d n (d-1)` / `Contest q d p i` in `RealizeCompletionRaisedWindow.lean` and `RealizeCompletionRaisedContest.lean`, A-R2457)
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2318-gemini-witness-forward-contest.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardContest.lean` (`LogicUnity.CrossRepo.GeminiWitnessForwardContest`)

## Summary of Results

This round analyzes the A-R2457 pure-arithmetic reduction `Window q d n (d-1)` for forward minimality (F) in the `Raised` family and lifts the repo's dyadic-endpoint barrier, crossing, and necessary-`Triple` laws to **arbitrary integer heights `z`**, while isolating the exact `Triple`-lifting asymmetry between good and bad lower-half rows inside a window.

### 1. Lean-checked general laws `[lane]`

All 13 theorems below are proved in `GeminiWitnessForwardContest.lean` against the repository as it stands (zero warnings/errors, no `sorry`, no `native_decide`):

1. **Congruence and window hierarchy** (`base_mono`, `contest_anti`, `window_anti`) `[lane]`:
   - `Base q d i x` is antitone in `i` (`j ≤ i → Base q d i x → Base q d j x`, pure arithmetic; depends only on `propext`, `Quot.sound`).
   - Consequently both `Contest q d p i` and `Window q d n i` are antitone in `i`, confirming that `i = d - 1` is the single strongest congruence level in the window hierarchy.
2. **Arbitrary-height semantic bridge** (`slice_to_act`) `[lane]`:
   - Previously, `RealizeCompletionRaised{Barrier,Crossing,Necessary}.lean` stated `Holds.four`, `Holds.cross`, and `Range.fork` only for `Holds H q d n f` (dyadic endpoints `z = 2^(q+n)`).
   - `slice_to_act` proves that for any `Range q d n`, `H : Leveled`, arbitrary integer height `z ≥ 2^(q+(d+d))`, and `Slice q d z x`, the algebra element `f = term (initial H) (root H) (shiftWord (x - 1))` satisfies `crit f = 2^q`, `act f 0 = 0`, `act f (2^q) = 2^(q+d)`, `act f (2^(q+d)) = z`, and `Base q d j x ↔ act f (2^(q+j)) = 2^(q+d+j)` for all `j < d`.
3. **Universal height barrier and single-height collapse at `n = 4*d`** (`slice_tight_below_four`, `window_four_iff`) `[lane]`:
   - `slice_tight_below_four`: no bad `Slice q d z x` exists at **any** integer height `z` with `2^(q+(d+d)) ≤ z < 2^(q+4*d)` (not merely powers of two).
   - `window_four_iff`: at the first open window `n = 4*d`, `Window q d (4*d) i` is equivalent to the **single-height, same-table** comparison at `z = 2^(q+4*d)`:
     $$\forall x,\; \mathrm{Low}\;q\;d\;(2^{q+4d})\;x \to \neg\mathrm{Base}\;q\;d\;i\;x \to \exists y < x,\; \mathrm{Low}\;q\;d\;(2^{q+4d})\;y \wedge \mathrm{Base}\;q\;d\;i\;y.$$
     No strictly higher `t ≤ 2^(q+4*d)` is available at `z = 2^(q+4*d)`, and no bad row can occur in `(2^(q+4*d-1), 2^(q+4*d))`.
4. **Arbitrary-height crossing and `Triple` necessity below `8*d`** (`slice_cross_of_bad`, `slice_triple_of_bad`, `window_restricted_below_eight`) `[lane]`:
   - Any bad `Slice q d z x` at height `z ≥ 2^(q+(d+d))` forces `Cross (2^(q+d)) (2^(q+(d+d))) z`.
   - When `z < 2^(q+8*d)`, it forces `Triple (2^(q+d)) (2^(q+(d+d))) z`.
   - Hence for `4*d ≤ n < 8*d`, `Window q d n i` only needs to be checked at heights `z ∈ (2^(q+n-1), 2^(q+n)]` satisfying `Triple (2^(q+d)) (2^(q+(d+d))) z`.
5. **Early-slice retraction and good-vs-bad `Triple`-lifter comparison** (`slice_retract_early`, `beats_of_early_good_slice`, `good_low_of_triple`, `bad_low_of_triple`, `good_low_unbounded`) `[lane]`:
   - Any `Slice q d p y` satisfying `y + 2^z < 2^p` (`2^(q+(d+d)) ≤ z < p`) retracts via `Slice.retract` to a lower-half row `Low q d t y₀` at a strictly higher level `z < t ≤ p` with `y = move t p y₀` and identical `Base q d j` truth values for all `j < d`.
   - Therefore any good `Slice q d p y` with `y + 2^z < 2^p` produces a good `Low q d t y₀` beating every row at height `≤ z` by height alone (`z' < t`).
   - Extracting the exact `Triple` hypothesis from `Range.before_any` (`good_low_of_triple`) and pairing it with `Range.split` (`bad_low_of_triple`) isolates the precise structural asymmetry inside `Window`:
     - A bad `Low q d t y₀` above `z` below `p` is produced whenever `Triple (2^(q+d+i)) z p` (`2 ≤ i < d`).
     - A good `Low q d t y₀` above `z` below `p` is produced whenever `Triple r z p`, where `r = actN (z+1) (shiftWord (x-1)) (2^(q+d) - 1)` for a good `Slice q d z x` satisfies `2^(q+d+i) < r < z`.
   - In particular, good lower-half rows occur at arbitrarily high levels (`good_low_unbounded`), just as bad lower-half rows do (`lifted_breaks` `[Lean]`).

### 2. Bounded computational diagnostics `[computation]`

To test whether a direct small-table counterexample to general forward minimality (`DyadicTests.Universal H`) exists outside the `Raised` family, we checked `A_12` and `A_13` (`N = 4096, 8192`) in C/Python:
- **Exact `crit`-matched `RowActs` rows (`crit(x) = v₀`, `act(v₀) = w₀`, `act(w₀) = p`, `v₀ + 1 < w₀`)**: in `A_13` (`p ≤ 12`), every realizable `(v₀, w₀, p)` group has at most one realizing row (`groups = 20`, `multi_groups = 0`, `hits = 0`), and length-5/6/7 `crit`-matched rows in `A_12` likewise have `0` non-minimal least rows. This aligns with the `4*d` barrier (`Holds.four` `[Lean]` / `slice_tight_below_four` `[lane]`): small Laver tables do not yet have multiple `crit`-matched witnesses with distinct interior actions.
- **Role of the `crit(x) = v₀` pin**: dropping `crit(x) = v₀` immediately yields non-minimal least rows in small tables — e.g. in `A_9` (`p = 8`), among rows with `act(0) = 0, act(1) = 2, act(3) = 8`, the least row is `x = 18` (`act(2) = 5`) while `y = 34` gives `act(2) = 4`; and in `A_11` (`p = 10`), among rows with `act(1) = 5, act(2) = 6, act(5) = 10` (both having `crit = 0`, `act(0) = 4`), the least row is `x = 271` (`act(4) = 9`) while `y = 527` gives `act(4) = 8`. Because `RowActs` enforces `crit(w) = row[0]`, neither is a valid `Step` counterexample.
- **Critical-point raising fails for `Triple`**: in `A_5..A_12`, `Triple c R p` does not imply existence of `h` with `c < crit(h) < R` and `h(R) = p` (fails at `p = 8, R = 4, c = 0`, where `x = 15` is the only realizing row with `act(4) = 8` and `crit < 4`). Thus `Triple (2^(q+d+i)) z p` cannot be naively upgraded to `Triple r z p` by critical-point raising alone.

## Scope and Limitations (Plain Statement)

- This work **does not** decide `Window q d n (d-1)` or general forward minimality (F) in either direction.
- Except for `base_mono`, `contest_anti`, `window_anti`, `slice_retract_early`, and `beats_of_early_good_slice` (pure arithmetic on `Slice`/`Low`/`Base`), all theorems are **conditional on `Leveled`** and **restricted to the `Raised` family** (`Range q d n`).
- The computational diagnostics are bounded to `A_12`/`A_13` (`[computation]`) and serve only to explain why small-table counterexamples to `crit`-matched `RowActs` do not appear and why critical-point raising cannot bridge `bad_low_of_triple` to `good_low_of_triple`.

## Build and Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardContest.lean
```
Exit status: `0` (zero warnings, zero errors). Verbatim output:
```text
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.base_mono' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.window_anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_to_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_tight_below_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.window_four_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_cross_of_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_triple_of_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.window_restricted_below_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_retract_early' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.beats_of_early_good_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.good_low_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.bad_low_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardContest.good_low_unbounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
