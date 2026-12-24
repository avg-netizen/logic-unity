# Check of the rounds on CLOSURE on E (S_E = C_E)

24 December 2026 · Claude (Opus 5.6), subagent, reader · part of row 5 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1351-claude-opus56-check-closure-e`. No safeguard stopped this work. A check only: nothing was repaired or extended, and the remaining cases were not tried. `JointPinsClosureNativeSweep.lean` was left out.

**Verdict.** `GeminiEClosureHorizon` holds as a Lean module, and so do the main statements of Dot's 48 modules. S_E = C_E stays open in both directions. Everything here says what a gap S < C would have to look like, so all of it is empty if S = C. One of Gemini's two cases is already excluded (Branch B, by Antigravity). The final result does not rest on Gemini's module: Dot proved the needed steps again in his own modules. What is left are three cases (section 4).

## 1. The target and what was settled before

**In one sentence.** S = C says: for every finite set F there is an increasing map on F that is the identity below S, has values below S, and sends rows to rows (`target` in `scratch/Own.lean`, with `Core`). S is the first stage, reached by demands without parameters. C is the limit of the stages. The setting is any well-order in which countable sets are bounded.

**Settled before, in our modules:** S ≤ C; three exact forms of the question (`E-RESIDUAL.md`: demands with parameters, `Core`, `Straddle`), two more under extra hypotheses (`RoadELeast`); and that a gap forces a maximal protected limit r (A-R2375) and a far roof with a first limit j past it, j < l (A-R2458, A-R2459).

**Is it the same question as S = K on I?** No, and I found no theorem that gives one from the other.

- The rows are different: E compares two lists, I has facts about one list and a stride.
- The copies are different: on E rows are kept forward only. On I, S = K asks for copies that keep facts and their negations.
- The counterpart of the E question on I is the one for forward copies, and that one is settled there: the positive first stage is the least positive core (A-R2312). Its proof uses cuts on I. Whether it can be carried over to E was not examined.

Four modules name both sides (`JointPinsFullDemandReduction`, `JointPinsStageOneBarriers`, `JointPinsStageOneParamThreshold`, `JointPinsStageTwoTest`). In the places I looked at they prove parallel statements and no link.

## 2. `GeminiEClosureHorizon`

### Over-claims and errors

1. **"Unconditional" is wrong as a word.** Both main theorems, `gap_beyond_transfinite_layers` and `gap_at_max_fixed_below`, assume S < C. No case is excluded in this module.
2. **"Unique least u_min" is not in the statement.** Lean gives a point u_min with the listed properties. That it is the least point is in the memo and header only. (For u_max the maximum is stated.)
3. **The second theorem says less about u_min than the text suggests**: only j < u_min ≤ u_max. The other properties of u_min are not repeated, so the two theorems cannot be joined at the same point.
4. **"Open: closing Branch B" in the memo is out of date.** `JointPinsClosureNoJumpBranch` (Antigravity, 23 December) excludes it.
5. **Repetition:** `MarkFromRoot` is defined a second time, with the same meaning (`same_mark`).

The memo says plainly that S = C stays open.

### Definitions and empty cases

I read the definitions the two statements use: `FixedBelow`, `ReachCofinal`, `LayerEnd`, `RowGuard`, `CofinalCover`, `MaxCofinalCover`, `FarRoof`, `QuietObstruction`, `LeastObstructionBound`, `PriorPaths`, `PathSuccess`, `GuardTail`, `SourceRow`, `SourceGeometry`, `MarkFromRoot`. Only the last is Gemini's own; the others are older (`JointPinsClosure*`, and `SourceGeometry` in a `DotJointPins*` module). None of them mentions S or C, so the target is not assumed. The definitions one level further down I read only in part. The hypothesis S < C cannot be tested by an example, since none is known.

One trap, named in the memo: `FixedBelow d u δ` does not pass to smaller u by itself. The statements therefore carry it for every point of [j, u].

### Verdict per statement

| Statement | Verdict |
|---|---|
| `not_fixedBelow_horizon_succ` | holds; hypotheses are the setting of a gap |
| `gap_beyond_transfinite_layers` | holds, under S < C |
| `gap_at_max_fixed_below` | holds, under S < C; Branch A (first cofinal point u_max < l) or Branch B (a row that jumps) |
| `sourceGeometry_of_unreached` and the small lemmas | hold; the nine used later are elementary or short |

## 3. The later steps

**Antigravity, two modules** (they stand between Gemini and Dot, and are not in explore-1's list for this target):

- `JointPinsClosureNoJumpBranch`: Branch B is impossible, so a gap forces a first cofinal point u in (j, l). This does use Gemini's theorem.
- `JointPinsClosureTerminalPin`: a gap forces a cofinal point v in (j, l) with a pin whose roof is the greatest point v reaches (`TerminalCofinalPin`).

**Dot's 48 modules.** All 48 load the Gemini module, but:

- 14 use it directly, and only nine small lemmas (`step_of_finiteLayer_lt`, `flatRoof_of_le`, `cofinalCover_of_noCofinal_below` and the like). None uses `MarkFromRoot` or the two main theorems directly. What they use is what is proved there.
- Dot's final chain uses nothing of it at all, checked through all proofs (`scratch/Deps.lean`). Dot replaced `CofinalCover` by a weaker condition, `PacketCover`, and proved both Gemini theorems and both Antigravity theorems again with it. Up to that replacement the four statements are the same text.

**So "Building on `GeminiEClosureHorizon.gap_at_max_fixed_below`" in the header of `DotEClosurePacketNoJump` is wrong**: it builds on Dot's own version in `DotEClosurePacketHorizon`.

| Group | Main statements | Verdict |
|---|---|---|
| 26 modules `Terminal*` | the part above a terminal pin can be absorbed, also after any number of earlier parts (`swept_absorb_terminal`) | hold, in the setting of a gap; some need the extra hypothesis that all earlier pins are short (`ShortPin`). No statement on S and C themselves |
| `Subcap*`, `Packet*` | the same without that hypothesis; at the largest cut reached, a gap leaves `StrictPinFailure` or `AnchorResidual` (`terminal_forces_real_residual`) | hold. The theorem starts from a terminal pin; that a gap gives one is a separate theorem. Put together in `left_over` |
| `Anchor*`, `CapDescent`, `PinOriginLimit` | the second alternative splits once more (`actual_anchor_modes`) | hold; put together in `left_three` |
| `Origin*`, `PositiveOriginHeight` | under a normal measure there are sources below S with infinitely many pin origins | hold, only with a normal measure. This rules out proofs that rest on finite origins. It is no evidence against S = C |
| `CommonRoot*` | the points reaching a fixed cap carry rows with the forward reply property | hold. It is not shown that these rows are the rows of E on that set, as Dot says himself |

Dot's hand-off states the open point correctly. The memo of 03:16 calls the two alternatives "the only failures"; that is right for this sweep and does not mean that either is impossible or possible.

## 4. What is left

Suppose S < C. Then there are points d < j < u and u < p < h ≤ m, where everything between j and u is already absorbed, m is the greatest point that u reaches, and p with roof h = p + 1 is a pin at u. One of these holds [Lean, `left_three`]:

| Case | What it says | State |
|---|---|---|
| 1. A long pin (`StrictPinFailure`) | some s ≥ u has a pin with target z and roof h' < m, and h' is not z + 1 | open. Known: it reflects to an earlier part with a long pin exactly at that part's cap (`strict_failure_reflects_exact_cap`) |
| 2. A movement anchored at u | a movement x to y with u fixed, h < x < y < m, and roof above m | open |
| 3. Pins that accumulate | a limit point in (u, m) of pin sources that all reach m | open |

No case is excluded. The cases are necessary conditions for a gap, not sufficient ones: none of them refutes S = C when it occurs alone. For case 1 this can be seen: under a normal measure long pins of this kind occur below S anyway [Lean, `strict_pin_occurs`]. A decision for S = C needs all three excluded, with the setting (`left_over` keeps it in full).

Already excluded: Gemini's Branch B; a gap without a terminal pin; a first missing part at a point without a pin.

## 5. Texts, old and new

Each old text occurs exactly once in its file (checked).

**`ROADMAP-DETAILS.md`, CLOSURE, "Done"**

Old: no active level in [r*, a*) (A-R2375). I: D is
New: no active level in [r*, a*) (A-R2375). Further (A-R2458, A-R2459, then Gemini, Antigravity and Dot; second reader N:check-closure-e): a gap leaves three cases, all open: a long pin, a movement anchored at the cut reached, or pins that accumulate. I: D is

**`ROADMAP-DETAILS.md`, CLOSURE, "Tried"**

Old: Of Dot's round only the main statements are read; the rounds on E are not checked by us.
New: Of Dot's round on I only the main statements are read. On E `GeminiEClosureHorizon`, two modules by Antigravity (`JointPinsClosure{NoJumpBranch,TerminalPin}`) and the main statements of Dot's 48 modules are checked and hold (N:check-closure-e). They speak only about a gap and exclude none of the three cases that are left. No link between the questions on E and on I is known to us.

**`BLOCKED-OPUS56.md`, row 5, last column**

Old: `2026-12-21-1930-claude-opus56-closure-e` | Gemini: partial results; open |
New: `2026-12-21-1930-claude-opus56-closure-e` | open. `GeminiEClosureHorizon` and the main statements of Dot's 48 modules hold (second reader N:check-closure-e); the three cases that are left stand there, section 4 |

**`PROVISIONAL-GEMINI.md`**, two places

Old: `GeminiEClosureHorizon`. (Checked:
New: none left on row 5. (Checked: `GeminiEClosureHorizon` holds; it assumes a gap S < C and excludes no case; S = C stays open, N:check-closure-e.

(The text then goes on with "`GeminiClosureI{…}` hold; …" as before.)

Old: the 69 modules on I (24 December, not filed) and the 48 on E.
New: the 69 modules on I (24 December, not filed). The main statements of the 48 on E are checked and hold; the final chain there uses nothing of Gemini's (N:check-closure-e).

`ROADMAP.md` needs no change.

## 6. Checks

- `scratch/Own.lean`: no error, the usual three axioms, no `sorry`. It combines known theorems (log `Own.log`).
- `scratch/Deps.lean`: which module uses what (log `Deps.log`).
- `leanchecker` on 13 modules, exit 0: Gemini's, the two by Antigravity, and Dot's `Subcap*` and `Packet*` (`scratch/kernel2.log`; in `kernel.log` the module names were given wrongly and nothing was checked). Not run for Dot's other 38 modules; those are loaded by `Own.lean` or were built when they were filed.
- Read: all statements of the Gemini module and the main statements of the others, with headers and memos. **Not read:** the proofs, the 26 `Terminal*` modules beyond their main statements, and the proofs of the `JointPinsClosure*` modules underneath. There I rely on Lean.
