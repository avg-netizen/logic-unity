# clean-up-4: root files, module list, outdated comments, one build, OPEN-TARGETS as a whole

24 December 2026, Claude (Opus 5.6), subagent. No statement and no proof was changed. No safeguard stop. State built and listed: commit **0c51e90** (it contains f84506e).

## 1. Missing or weak, first

1. **Modules committed after 0c51e90 are not in it**, so far `RoadCrossRootStandIns` (f19d1e4) and `RoadCrossRootNamesOrdE` (eaa36f9). To add them run, each with `write`: `check-gemini-3/scratch/roots.py`, `clean-up-3/scratch/rest.py`, `clean-up-4/scratch/modules.py`.
2. **`RoadFiniteProofOrder`** stays out: it does not compile (known).
3. **`JointPinsClosureNativeSweep.lean`** lies untracked in `lean/`, not mine; left alone, not listed, not built.
4. **`GeminiRecoverUnrelatedMovers`, `…2`:** statements, definitions and hypotheses read, the proofs left to Lean.
5. **OPEN-TARGETS.md** is not shorter after the proposed texts (about 100 words longer): the texts for sections 1 and 3 save words, those for 5 and 8 add some. Row 11/30 (section 6) and the wall results in section 4 were not worked on; in section 4 only the order of two sentences changes.
6. No kernel replay: apart from comments and imports nothing changed. The search for "open" in comments was by a list of phrases, over the committed `Road*` modules only, not over `Gemini*`, `Dot*` or older files.

## 2. `GeminiRecoverUnrelatedMovers`, `…2` (row 12)

**They hold as stated and carry the case n ≤ 5 of `GeminiRecoverTwoPoints`.**

- `atlas_eq_of_le_four`: `Atlas z n = Atlas z' n` for n ≤ 4. `atlas_five_eq`: the same for n = 5. z and z' are any two movers (`Self`), at any two limit ranks o, o', also in different universes. No further hypothesis; nothing relates z and z'.
- `Atlas z n` is defined again in both modules, with the same text as in `DotRecoverFullOrbitAtlas`: for each point x below o, which of the 2^n outputs z_(a+1)(x) are below γ_n, and how these compare; the atlas is the set of all these tables. `atlas_eq_through_five` in `GeminiRecoverAtlasBridge` puts the two together for Dot's `Atlas`, and Lean accepts the definitions as equal.
- The proof goes through an explicit list for each n (`atlas_eq_canonical0` to `5`); the lists have 2, 3, 4, 7, 8, 16 members (`canonicalAtlas…_card`).
- Axioms: propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
- **Too strong in the header of the first:** "Resolves item #12". Row 12 is the whole question for unrelated movers; this is n ≤ 4 for one point.

## 3. Root files and MODULES.md

By git, 62 modules were added in `lean/` since 5ae536c up to 0c51e90: 46 `Road*` modules and 16 by Gemini. F's commit fba4a50 had already put eleven Gemini modules into the root files.

- **`RoadRootRest`:** `RoadClosureICofinal` is in (it was left out on purpose before); new by name are `GeminiClosureILastCutHeads`, `GeminiRecoverTwoPoints`, `GeminiWitnessForwardFirstCase`, `GeminiWitnessForwardSplitBoundComplete`.
- **`RoadRootCrossRoot`:** `RoadCrossRootCallsOnlyTapes` and `RoadCrossRootLimitEntriesCalls` are new end modules. The other four root files were up to date.
- **MODULES.md, section 5:** 886 modules `Road*` in all, 47 lines more than before; new section 5.10 with one line for each of the 16 Gemini modules, the row and the note that checked it. Lines by `scratch/modules.py`, those of 5.10 by hand.
- Every module of `scratch/own.txt` (1732) is reached from the six root files.

## 4. Comments (`scratch/comments.py`; text without comments equal to HEAD in all eight files)

| Module | Said | Now |
|---|---|---|
| `RoadClosureICofinal`, header | only certain heads are to be tested | adds: besides the rows with all points from S on (N:read-cofinal) |
| same, `late_same` | for a last cut nothing like this is proved | names what is proved there (`posCore_lastCut_changed_row`) |
| `RoadCrossRootThirdCallRows`, `third_of_narrow` | hypothesis on the class | hypothesis on `Q` (N:read-third-call) |
| `RoadRankAboveStarts` | whether `above` has a rank stays open; no theorem for `link` | both have one (`above_ranked`, `link_ranked`) |
| `RoadRankFiveRows` | "if it has a rank", two tapes | both have one (`unit_ranked`, `above_ranked`) |
| `RoadOneMeasureShort` | stationary elements not proved | later under a long measure below θ (`clubs_in`) |
| `RoadOneMeasureShortClub` | that the critical points guide, and that E is in L[V'], not proved | `crit_tail`, `crit_set`, `short_normal` |
| `RoadOneMeasureInside`, `…NormalShortRest` | short level in L[V'] not proved; nothing on where the iterate goes | `short_sets`, `short_other` |

Checked and left, still open: the definitions marked OPEN in `RoadCrossRootMainOpen` and `RoadCrossRootWqoOpen`, and "not decided here" in the headers of the wall modules, of `…LimitEntriesCalls` and of `…MainCoitBnd*`.

## 5. Build and names [computation], at 0c51e90

- **Official build** of the six root files: 16370 jobs, EXIT 0; 26 modules built anew, the rest was up to date (`scratch/build-summary.txt`). No line "declaration uses" (sorry).
- **All in one import** (`scratch/All.lean`): compiles. 1732 modules, 18624 imported with mathlib; all constants followed down to the axioms: propext, Classical.choice, Quot.sound.
- **Names** (`scratch/Scan.lean`): 963425 constants, 0 clashes; `OrdJ` and `OrdE` stand side by side. Written by hand, the same four theorems as before occur twice with equal statements (`kap_lim`, `slot4`, `one_le_of`, `pair_mono`).

## 6. OPEN-TARGETS.md as a whole

It is still readable from outside in its frame (question, settled, left). The cells for width 5, for the last cut on I and for "all valid tapes" had grown into paragraphs. Found:

- **Date line wrong:** "state of 14:17", with about 30 commits since.
- **Two contradictions.** "All second readers were Claude", but section 8 names a reading by Gemini. "Unchecked: `GeminiRecoverUnrelatedMovers`" in section 7, while the table above builds on it.
- **Names:** the page says that the full Lean names are in `Names.log`; that is true for the version of 14:17 only.
- **Section 1:** S, P, "starters" and the "chain D_k" were not explained.
- **Section 4:** what would prove S_E = C_E stood at the end of the paragraph on walls.
- **Section 5:** `OrdB` was used one row before it was explained, and `OrdE` only inside the last row. They now have rows of their own. "Limit tape", "entry" and "calls" in the new sentence on one step were not explained.
- **Section 8:** the results of today on short levels were missing.

The new row for `OrdE` uses `ordE_iff` (eaa36f9, statement read here). If the lane `names-orde` changes the same passage first, key `5` no longer fits.

Texts, old and new: `texts.py` (keys `head`, `1`, `3`, `4`, `5`, `7`, `8`; `12` is for PROVISIONAL and BLOCKED, row 12 and 24). Checked: every old text occurs exactly once. `texts.py --apply` writes all, `texts.py KEY --apply` one part. If the text of `head` is applied later, set its time to that moment.
