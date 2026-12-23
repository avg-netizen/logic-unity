# pairs-module: how the two points of an R₂-pair can move

23 December 2026, Claude lane (Opus 5.6). Continues `../audit-31/NOTE.md`. Grades: [Lean] is in a library module, [hand] is argued here only.

| Module (`lean/LogicUnity/CrossRepo/RoadCrossRoot…`) | Content |
|---|---|
| `MainTrackPair` | `lower_moves`, `upper_follows`, `go_room`, `one_mark`, `one_mark_moves`, `Chain.towered_pairs` |
| `MainTrackPairBlock` | `Chain.move_below`: `move_iff` with a wall that reaches only to the end of the block |
| `MainTrackPairStay` | `Chain.rising_action`, `Chain.one_mark_least` |
| `MainStageThreePat` | `copies_iff`, `names_all`, `first_fin`, `recover_patterns` (from audit 31) |

## 1. Weak points, first

- **`one_mark` depends on the choice of the marks, `lower_moves` does not.** Without `Least` one can move the marks inside the blocks, and then a pair lies behind two different marks although nothing else has changed (`one_mark_least`). So "the two points move by different marks" is a statement about names for places, and `lower_moves` is the statement about the action.
- **The action of section 3 is not computed.** `foot` and `rung n` are defined as least ordinals with a property. No diagrams, no rule on finite diagrams and no values are given, and there is no version over all orders.
- **`MainTrackPairBlock` repeats about 230 lines of `MainTrackTwo`** (`copy_up`, `moves_one`, `moves_two`) with a weaker hypothesis, since `MainTrackTwo` was not in my claim. If someone edits `MainTrackTwo`, `move_iff` can be made a corollary of `move_below` and the copies removed.
- `same_block` of audit 31 is now `towered_pairs`; the old name was in use in two other files.

## 2. What is not possible [Lean]

- **`lower_moves`.** Let f be a strictly increasing map of a set of ordinals below C into itself that keeps R₂. If x ≤₂ y and f moves x, then y < f(x). So y moves too (`upper_follows`), and the pair leaves the interval [x, y] completely. No law of Track A is used. Proof: otherwise f(x) ≤ y ≤ f(y), so f(x) ≤₁ y and x ≤₂ f(x); then x, f(x), f(f(x)), … is an infinite chain in the relation R₂ below C.
- **`one_mark`** no longer has the hypothesis `Clean`: arrows with `Least` are given by `go` without it (`go_room`); `Clean` serves only for the condition on the gaps. With `Least`, if x lies behind mark i and before the next one, and x ≤₂ y, then so does y, and each word moves both by the same mark (`one_mark_moves`).
- **`Least` cannot be dropped** (`one_mark_least`): `offset` is `towered 1 H` with the marks put at the place of the upper point of a pair in each block. `Frame` and `Clean` hold, the arrows preserve and reflect R₁ and R₂, and there is x ≤₂ (mark 1) with (mark 0) < x < (mark 1).

## 3. What is possible: the lower point stays, the upper one moves [Lean]

**`rising_action`.** There is an action on all names of patterns with `Frame`, `Least` and `Clean`, whose arrows preserve and reflect R₁ and R₂, and a name x that no arrow moves and that is ≤₂ every mark. The omission of 0 moves every mark.

- `foot` is the least x such that the ordinals ≥₂ x are cofinal in some a with x < a < C. Such x exist: in a chain x <₂ a <₂ b the first one is one, by copying x, a below a.
- `rung 0 < rung 1 < …` are the first ordinals ≥₂ `foot`, above it. They are the marks.
- No point above `foot` is ≤₁ a point from the next rung on, and no rung is ≤₁ any larger point (`no_cross`): otherwise a copy of the rung would be an ordinal ≥₂ `foot` before it. No point below `foot` is ≤₂ a point of [`foot`, `roof`), since `foot` is least (`low_no_two`). So the only R₂-pairs that enter a block from below are (`foot`, rung).
- Inside a block both relations are those of the distances to the rung (`rung_move`). The rungs are no walls, since `foot` is ≤₂ the later ones; but no R₂-pair ends inside a block and starts at or below its rung, and this is enough (`move_below`).
- The gaps between the rungs do not decrease (`gap_grow`). If gap j were smaller than an earlier gap i, then moving up from block i to block j would show `foot` ≤₂ (rung i) + (gap j), a point before rung i+1.

## 4. The answer in one table

For a pair x < y, x ≤₂ y, and an arrow that is strictly increasing and keeps R₂, on ordinals below C:

| x | y | Possible? |
|---|---|---|
| stays | stays | yes |
| moves | moves | yes, with y < f(x): `towered_action`; by the same mark, if the arrows are least: `one_mark_moves` |
| stays | moves | yes: `rising_action` |
| moves | stays | no: `upper_follows` |

## 5. What remains

- `one_mark` asks that the names are all ordinals below C. For smaller sets of names only `lower_moves` is proved.
- Whether `Clean` follows from `Frame` and `Least`. It is no longer needed for the pairs.
- A rule on finite diagrams for `towered` or `rising`, and versions over all linear orders.
- One action that has pairs of both kinds, moved together and moved only above, was not looked for.

## 6. Docstrings (text only)

Changed: `rule_action`, `chained_action`, `chainOrd_related` with the header of `TrackChainFamily`, the header of `MeasExpClo` (`in_closed`, `rigid`). The header of `TrackExtClass` already said that `Clean` is an extra law (corrected in a2f0d00); it now also says what `Clean` is used for.

## 7. Text for ROADMAP.md (not edited)

Row TRACK A, in place of "The two points of a pair cannot move by different marks ... (`lower_moves`) [Lean]":

> If a strictly increasing map that keeps R₂ moves the lower point of an R₂-pair, it moves it beyond the upper one, so the upper one moves too (`lower_moves`); if the arrows are least, both move by the same mark (`one_mark`), and without that law this can fail by the choice of the marks (`one_mark_least`). The lower point can stay while the upper one moves: there is an action with all laws except that every name becomes a mark, whose marks are the first ordinals ≥₂ one fixed ordinal (`rising_action`) [Lean, not audited]

## 8. Build

Official builds: exit 0, 11065 jobs for `MainTrackPairStay` with `MainStageThreePat` (`scratch/build-summary-{1,2,3}.log`). Axioms: `scratch/AxPair.log`, `scratch/AxStay.log` (88 declarations in the four modules, the usual three axioms). No `sorry`, no `native_decide`. Commit of part 1: 42790a0.
