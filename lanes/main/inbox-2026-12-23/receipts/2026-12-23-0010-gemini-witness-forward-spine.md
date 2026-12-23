# Raised Dyadic Spine Pinning, Exact 8d Threshold Dichotomy, and Window Peak Reduction

- **Date**: 2026-12-23
- **Roadmap target**: `WITNESSES` (Active 3, open half `F` on `Raised`)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-0010-gemini-witness-forward-spine.md`
- **Lean file**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardSpine.lean` (`LogicUnity.CrossRepo.GeminiWitnessForwardSpine`, imports only `LogicUnity.CrossRepo.RealizeCompletionRaisedWindow`)
- **Build check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardSpine.lean` — `EXIT=0`, zero errors, zero warnings, zero `sorry`, zero `native_decide`.

---

## Summary of Results (All Graded)

Every theorem below is **Lean-checked** in `LogicUnity.CrossRepo.GeminiWitnessForwardSpine`.

### 1. Exact `8 * d` Threshold Dichotomy (`section EightThreshold`)

In `RealizeCompletionRaisedNecessary.lean`, `Cross.at_cut` and `Range.no_fork` cover the strict regime `n < 8 * d`, showing that any non-tight `Holds H q d n f` produces `Fork q d n` (i.e. `Triple (2^(q+d)) (2^(q+2*d)) (2^(q+n))`). At the boundary `n = 8 * d`, `Triple.sharp_price` permits equality `y = 2^(q + 8*d)` at the midpoint `x = 2^(q + 4*d)`.

- `cross_at_cut_le` (**Lean-checked**): Generalizes `Cross.at_cut` from `y < 2^(p + 2^(j+2))` to `y ≤ 2^(p + 2^(j+2))`:
  $$\operatorname{Triple}(2^a, 2^{a+d}, y) \;\lor\; \bigl(y = 2^{p+2^{j+2}} \land \operatorname{Triple}(2^a, 2^{p+2^{j+1}}, y)\bigr).$$
- `frame_four_mul_dvd` (**Lean-checked**): For any `Frame q d` with `4 * d ≤ q`, we have `4 * d ∣ q`. (Note: `Frame.wide` only requires `d + d ≤ q`, so `4 * d ≤ q` is genuinely needed and is automatic in `Range q d n` whenever `4 * d ≤ n`, via `h.top : n ≤ q`.)
- `fork_at_eight` (**Lean-checked**): For `h : Range q d (8 * d)`, `w : Holds H q d (8 * d) f`, and `v : ¬ Tight H q d f`,
  $$\operatorname{Fork}\ q\ d\ (8d) \;\lor\; \operatorname{Triple}\bigl(2^{q+d}, 2^{q+4d}, 2^{q+8d}\bigr).$$
- `no_fork_at_eight` (**Lean-checked**): Extends `Range.no_fork` to the exact boundary `n = 8 * d`: if neither `Fork q d (8*d)` nor `Triple (2^(q+d)) (2^(q+4*d)) (2^(q+8*d))` holds, then `Every H q d (8*d)`.

### 2. Midpoint Ceiling and Exact Dyadic Spine Pinning Below `8 * d` (`section DyadicSpine`)

Using the geometric triples `Triple (2^q) (2^(q + 2^m)) (2^(q + 2^(m+1)))` carried by `carry_triple` and bounded by `Triple.sharp_price`, an early break on a `Raised` action below `2^(q + 8*d)` cannot drift freely—it is pinned along the entire dyadic spine up to `d / 2`:

- `act_midpoint_at_eight_dichotomy` (**Lean-checked**): For `r : Frame q d` with `4 * d ≤ q`, `act f (2^q) = 2^(q+d)`, and `act f (2^(q+d)) ≤ 2^(q + 8*d)`, either
  $$\operatorname{act}\ f\ (2^{q + d/2}) \le 2^{q + 2d}$$
  or else both `act f (2^(q+d)) = 2^(q + 8*d)` and `act f (2^(q + d/2)) = 2^(q + 4*d)`.
- `act_midpoint_le_below_eight` (**Lean-checked**): In particular, whenever `act f (2^(q+d)) < 2^(q + 8*d)` (with `4 * d ≤ q`),
  $$\operatorname{act}\ f\ (2^{q + d/2}) \le 2^{q + 2d}.$$
- `act_dyadic_step` (**Lean-checked**): For `d = 2^k` and `1 ≤ m < k`, if `act f (2^(q + 2^m)) > 2^(q + d + 2^m)`, then `act f (2^(q + 2^(m+1))) ≥ 2^(q + d + 2^(m+2))`, with equality forcing `act f (2^(q + 2^m)) = 2^(q + d + 2^(m+1))`.
- `act_dyadic_spine_lower` (**Lean-checked**): Iterating `act_dyadic_step` upward from a strict break at `2^s` (`1 ≤ s`) yields `2^(q + d + 2^(m+1)) ≤ act f (2^(q + 2^m))` for all `s < m ≤ k`.
- `act_dyadic_spine_exact` (**Lean-checked**): When `d = 2^k ≥ 8`, `1 ≤ s`, `s + 1 < k` (i.e., `2^s ≤ d / 4`), `act f (2^(q + 2^s)) > 2^(q + d + 2^s)`, and `act f (2^(q + d/2)) ≤ 2^(q + 2*d)`, backward rigidity from the midpoint ceiling pins
  $$\operatorname{act}\ f\ (2^{q + 2^m}) = 2^{q + d + 2^{m+1}} \qquad (\forall\, s \le m \le k - 1).$$
- `slice_dyadic_spine_exact` (**Lean-checked**): Lifts `act_dyadic_spine_exact` (via a private `slice_act_bridge`) to any bad `Slice q d z x` with `4 * d ≤ q`, `2^(q + 2*d) ≤ z < 2^(q + 8*d)`, and `¬ Base q d i x` for `i ≤ 2^s ≤ d / 4`.
- `slice_dyadic_spine_zero_bit` (**Lean-checked**): Translates `slice_dyadic_spine_exact` through `RealizeTapePointwise.unchanged` and `AppMovingObserver.evalL_residue` into a pure arithmetic constraint on the Laver-table numeral `x`:
  $$\operatorname{PositiveResidue}\!\bigl(2^{2^{q + d + 2^{m+1}} + 1},\; x\bigr) \le 2^{2^{q + d + 2^{m+1}}} \qquad (\forall\, s \le m \le k - 1).$$

### 3. Purely Combinatorial `Window` Peak-Height Reduction (`section WindowPeak`)

In `RealizeCompletionRaisedWindow.lean`, `Window q d n i` asks that every bad `Low q d z x` in `(2^(q+n-1), 2^(q+n)]` be beaten under `Beats` by some good `Low q d t y` at height `z ≤ t ≤ 2^(q+n)`.

- `beats_irrefl`, `beats_asymm`, `beats_trans`, `beats_trichotomy` (**Lean-checked**): `Beats` is a strict linear order on height–numeral pairs `(z, x)`.
- `window_of_top_good` (**Lean-checked**): If a good `Low` exists at the top height `2^(q+n)`, then `Window q d n i` is equivalent to the single-height same-table condition at `2^(q+n)`: every bad `Low q d (2^(q+n)) x` has a smaller good `Low q d (2^(q+n)) y` (`y < x`).
- `window_iff_peak_good` (**Lean-checked**): If `tg ∈ (2^(q+n-1), 2^(q+n)]` is the highest level admitting a good `Low`, then `Window q d n i` holds iff (1) no `Low` exists at any strictly higher level `tg < z ≤ 2^(q+n)` and (2) every bad `Low` at `tg` is beaten by a smaller good `Low` at `tg`.
- `window_of_no_good_in_window` (**Lean-checked**): If no good `Low` exists anywhere in `(2^(q+n-1), 2^(q+n)]`, then `Window q d n i` holds iff no `Low` exists at all in `(2^(q+n-1), 2^(q+n)]`.

---

## Honest Scope & Limitations

- **Does not settle `WITNESSES (F)`**: None of these theorems proves `Every H q d n` or `Window q d n (d - 1)` for `4 * d ≤ n` unconditionally.
- **Conditional on `Leveled` and restricted to `Raised`** (Sections 1–2): All theorems in `EightThreshold` and `DyadicSpine` take `H : Leveled` and work inside `RealizeCompletion.Raised`.
- **Range / divisibility restrictions**:
  - `act_midpoint_at_eight_dichotomy`, `act_midpoint_le_below_eight`, `slice_dyadic_spine_exact`, and `slice_dyadic_spine_zero_bit` require `4 * d ≤ q` (which fails for `Frame (2 * d) d`, though it holds automatically whenever `n ≥ 4 * d` in `Range q d n`).
  - `slice_dyadic_spine_exact` and `slice_dyadic_spine_zero_bit` require `z < 2^(q + 8 * d)`, `d = 2^k ≥ 8`, and an early break `i ≤ 2^s ≤ d / 4`; they do not constrain breaks occurring only in `(d / 4, d - 1]` or heights `z ≥ 2^(q + 8 * d)`.
- **Pure combinatorics** (Section 3): `WindowPeak` is unconditional (does not use `Leveled`), but is purely structural—it simplifies what must be checked to establish `Window q d n i` without constructing good `Low` witnesses or ruling out bad ones.

---

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.cross_at_cut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.frame_four_mul_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.fork_at_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.no_fork_at_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_midpoint_at_eight_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_midpoint_le_below_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_dyadic_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_dyadic_spine_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_dyadic_spine_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.slice_dyadic_spine_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.slice_dyadic_spine_zero_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.window_of_top_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.window_iff_peak_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSpine.window_of_no_good_in_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
