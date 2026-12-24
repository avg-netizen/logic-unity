# Second reading: a failure on CLOSURE on I with a last cut and S a positive core

24 December 2026 · Claude (Opus 5.6), subagent, reader · part of row 4 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1413-claude-opus56-read-closure-i`. No safeguard stopped this work. A reading of what is proved; nothing was tried on class I.

Read in full: `RoadClosureICore` (b2a1614), `RoadClosureIHead` (c1b51d7), both notes. Not mine: agent A wrote them; author and reader are the same model.

## Errors and over-claims

**No error in Lean, and S = K is not hidden in the right side.** Both notes say correctly that S = K stays open. In the texts:

1. **ROADMAP-DETAILS, on `eq_iff_core_heads_kept`: "some signed copy that moves only the points of F from S on … keeps all rows over F whose head is a positive core below S".** This can be read as: the whole map is a signed copy of F. That would be S = K itself. In Lean the map is a signed copy only of the points *from S on*; with the points below S held fixed, one asks further only for the rows with a positive core below S as head.
2. **OPEN-TARGETS, section 3, "certain copies can keep all facts whose first point is a positive core below S".** Too short: it does not say which copies, nor that false rows must stay false too.
3. **The right side is not a statement on core heads *only*.** It has two demands on one map g: g keeps all rows with every point from S on (part of `Late`), and it keeps the rows with a core head. The first alone can always be met (`late_exists`), and so can the second alone (by the identity, which is not late). The content is that one late g does both. The note of `closure-i-head` says this only at the end ("g has to serve all rows over F at once").
4. **Header of `RoadClosureICore`:** it lists `proper_core_forces_head_core` as used; it is not. `fact_head_reach` and `global_reach_iff` are used and not listed. The note says "three theorems of Dot and three of Gemini"; there are four of each (section 4).
5. **Header of `RoadClosureIHead`:** "for every finite F from a on some late signed copy g keeps the rows" leaves out "for every t < S". The theorem and the note have it.
6. **"A positive core below `stageJump`"** in `gained_row` says no more than "a positive core below S": every positive core below S is below `stageJump` (`below_jump`). Not wrong, but it looks like a further restriction.

## 1. Do the names say what the definitions say?

Ω is a well-order in which countable sets are bounded. A row is a pair (xs, l); `Fact xs l` says that it is true.

| Name | Definition | |
|---|---|---|
| `Copy a F h` (signed) | h is increasing on F, fixes the points of F below a, and every row over F is true exactly if its image is | as in the notes |
| `PosCopy a F h` (positive) | the same, but only true rows must stay true | yes |
| `Covers a b`, `PosCovers a b` | every finite F has such a copy with all values below b | yes |
| `PosCoreI a` | `PosCovers a a` | yes |
| S, K | least b with `Covers 0 b`; least d with `Covers d d`. S = K iff `Covers S S` | yes |
| `Cut x` | a true row of length ≥ l+2 with some point below x has all points but the last below x | yes |
| `LastCut a S` | a is a cut, a < S, and every cut below S is ≤ a. Then a is a positive core | yes |
| `posNext z`, `stageJump` | least b with `PosCovers z b`; least z with S ≤ `posNext z`. `stageJump` = S iff `posNext z` < S for all z < S (class I) | yes |
| `GainedRow F xs l` | a false row over F, strictly increasing, length ≥ l+2, with a point ≥ S; for every t < S **some** positive copy that fixes the points below S, with values below S and the high points above t, makes it true; and the clause on the head | yes; "some copy for every t", not "every late copy" |
| `Late F t g` | g is a signed copy of the points of F from S on, with values between t and S. Nothing is said on points below S | the name says only "late"; "signed on the high points" must be added |
| `low g` | identity below S, g from S on | yes |
| `ChangedRow F g xs l p` | a row over F, strictly increasing, length ≥ l+2, head p < S, a point ≥ S, whose truth value is not the same after `low g`. The direction is open | yes |

## 2. `gained_row`, `last_cut_row`, `core_head_row`

- **Late copies exist for every F and every t < S** (`late_exists`; no hypothesis on S, from our `signed_stage_cofinal`). So "every late copy" in `changed_head` and `core_head_changes` is not empty.
- **`gained_row`**: S a positive core, and F with no signed copy below S that fixes its points below S. Such an F exists exactly if S < K (`gap_iff`). No last cut is needed.
- **`last_cut_row`**: `LastCut a S`, S a positive core, S < K. **`last_cut_row_of_stageJump_eq`, `core_head_row`**: class I and S < K; the last cut is a conclusion there (Gemini).
- All three are empty if S = K. They describe a possible failure and give none. It is not known whether class I with a last cut occurs.
- `core_head_row` gives one row for all t. "Always in the same direction" is right: the row is fixed, so its truth value in place is fixed too.
- The gained row (positive copies) and the changed row (signed copies of the high points) are two different rows; the notes say so. For the gained row a head at S or later remains possible.

## 3. `eq_iff_core_heads_kept`

**In other words** [Lean, `scratch/Own.lean`, `mine`, derived from it]. Suppose that for every z < S there is one b < S below which all finite sets have positive copies that fix the points below z (class I). Let a be the last cut below S. Then these are equivalent:

> (1) Every finite F has a map into the points below S that is increasing on F, fixes its points below S, and keeps the truth value of every row over F. (This is S = K, `target`.)
>
> (2) For every finite F with all points ≥ a and every t < S there is one map m that fixes the points of F below S, puts the others between t and S in the same order, and keeps the truth value of (i) every row with all points from S on, and (ii) every row whose first point is a positive core below S.

- **From (1) to (2)** neither class I nor a last cut is used (`right_free`): apply (1) to F and t together.
- **From (2) to (1)** class I is used, F by F (`left_one`). The rows that (2) does not mention are those with points on both sides of S and a head that is no positive core. For large t their truth value does not change (`noncore_keeps`): with two points ≥ S they are false before and after; with one, the value is constant above `posNext (posNext p)`, and this lies below S *because* `stageJump` = S. Outside class I that is the gap: heads with `posNext (posNext p)` = S.
- **The last cut a** only restricts the sets F to test, and so the heads to [a, S); it comes from `least_step` and `step_arrays`. If all finite F are tested, the equivalence holds in class I without a last cut (`no_cut`). If cuts are cofinal below S, class I already gives S = K (Gemini, N:check-closure-i).
- **Is S = K hidden in a notion on the right?** No. `Late` can always be met; positive cores, `low` and `Fact` do not mention K. If F has no positive core below S, (2) holds for F without any hypothesis (`no_core`). But (2) is not easier to prove by its form alone: it is equivalent to (1), and nothing here shows it for a set F that has core heads. The last cut a is itself a positive core, so such sets exist whenever there is a last cut.

What is gained is the place of the failure: rows with a head in [a, S) that is a positive core and with a point from S on.

## 4. What is used from Dot and Gemini

Read off from the proofs by a program (`used` in `Own.lean`), direct uses only:

| Theorem | Module | Status |
|---|---|---|
| `bound_strictly_before_core`, `global_reach_iff`, `core_of_reach_core` | Dot, `DotIClosureRelativeReachBase` | no second reader before; statement and proof read here |
| `terminal_above_core` | Dot, `DotIClosureRelativeReachForest` | the same |
| `fact_head_reach` | Dot, `DotIClosureSignedSpliceDownReach` | the same; one step from our `reach_member` |
| `stageJump`, `stageJump_eq_stageOneI_iff`, `posCoreI_lt_stageJump`, `posCoreI_stageOneI_iff_forall_posNext_le`, `closedHead_of_noncore_posNext_two_lt`, `classI_leastFailParam_purely_negative` | Gemini, `GeminiClosureIPosCoreLastCut` | statements read in N:check-closure-i; it is the same module and the same `stageJump` |

The Dot theorems hold for every p that is no positive core, without further hypotheses but `Reg Ω`. The theorem on class III by Dot (69 modules in the inbox) is not used. `eq_iff_core_heads_kept` uses no Gemini theorem on the last failing parameter; `core_head_row` does.

## 5. Texts, old and new

**`ROADMAP-DETAILS.md`, CLOSURE, "Tried"** (each old passage occurs once)

- Old: "(`last_cut_row`, `RoadClosureICore` [Lean], N:closure-i-core, no second reader yet; a necessary condition only)"
- New: "(`last_cut_row`, `RoadClosureICore` [Lean], N:closure-i-core, second reader N:read-closure-i; a necessary condition only)"

- Old: "In class I with last cut a, S = K holds if and only if for every finite set F from a on and every t < S some signed copy that moves only the points of F from S on, to places between t and S, keeps all rows over F whose head is a positive core below S (`eq_iff_core_heads_kept`, `RoadClosureIHead` [Lean], N:closure-i-head, no second reader yet)."
- New: "In class I (every z < S has its next positive stage below S) with last cut a, S = K holds if and only if for every finite set F from a on and every t < S one map does two things: it is a signed copy of the points of F from S on, to places between t and S; and, with the points below S held fixed, it keeps the truth value of all rows over F whose head is a positive core below S (`eq_iff_core_heads_kept`, `RoadClosureIHead` [Lean], N:closure-i-head, second reader N:read-closure-i). The first alone is always possible (`late_exists`). This says where a failure must show; it does not make the case smaller."

**`OPEN-TARGETS.md`, section 3, part 3** (my draft, changed there)

- Old: "(`last_cut_row`, our own, no second reader yet). In that subcase an exact form: S = K if and only if certain copies can keep all facts whose first point is a positive core below S (`eq_iff_core_heads_kept`, our own, no second reader yet)"
- New: "(`last_cut_row`, our own, checked N:read-closure-i). In that subcase an exact form: S = K if and only if, for every finite F from the last cut on, the points of F from S on can be moved arbitrarily late below S by a copy that also keeps, with the points below S held fixed, every fact and every negation of a fact over F whose first point is a positive core below S (`eq_iff_core_heads_kept`, our own, checked N:read-closure-i)"

**Headers of the two modules**: points 4 and 5 above. The modules are not mine and were not changed; the headers can wait for the next change there.

## Files and checks

`scratch/Own.lean`: exit 0, usual three axioms, no `sorry`; it only recombines the theorems read. `scratch/kernel.log`: `leanchecker` on the two modules and the three modules of Dot, exit 0. Not read: the proofs of `signed_stage_cofinal`, `LastCut.least_step`, `LastCut.step_arrays` (ours), the lemmas of `ImageCoreBlocks` (`change`, `terminal`, `below_all`), and the lemmas under Gemini's `classI_leastFailParam_purely_negative`; there I rely on Lean.
