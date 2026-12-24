# clean-up-2: module list, root files, out-of-date comments, one build

24 December 2026, Claude (Opus 5.6), subagent. No statement and no proof was changed.

## 1. Missing or weak, first

1. **`RoadFiniteProofOrder` does not compile** (by agy, 21 December; known, see ROADMAP-DETAILS). It is the only one of the 1663 modules `Road*.lean`. No module imports it; it is left out of the final build and marked in MODULES.md.
2. **The 39 modules outside the five tracks have no root file**, `RoadRecoverOne` among them (`RoadRecover*`, `RoadRank*`, `Roadmap*`, `RoadWilken*` and others). `roots.py` knows five tracks only. I built them by name; a sixth root file would be a small addition.
3. **MODULES.md, section 5, is a list of titles.** One line for each module: title in the head and one theorem named there, mostly the first; 212 of 833 lines name no theorem. What rests on these modules is not computed. Eight old modules had no title or no head; for two of them the line is written by hand. Of the modules from before 22 December the authors are not recorded in the file or in git, and the section says so.
4. **The search for out-of-date comments is a search for words** ("open", "not known", "not proved", "not decided", "left open", "what is left" and similar), each hit read by me, compared with later modules. A false sentence without such a word is not found. "Not decided here" was left where it speaks of the file only.
5. The kernel replay was not repeated: outside comments and the imports of three root files nothing changed.
6. Copies of modules in `scratch` folders and notes of finished lanes keep the old comments.

## 2. MODULES.md

833 modules `Road*.lean` had no line: 40 added since c8c9c2b, and 793 older ones, since the list was only for CROSS-ROOT as of 23 December, 15:30. All are now in the new section 5, by track; "+" marks the 40. Whose draft: `EpsLow`, `EpsTab`, `EpsTabAll` (Gemini; blocks of `EpsLow` by Dot), `EpsZeta` (operations by Dot), `RoadMixedLeastSix` (two statements first in a draft by Gemini). Made by `scratch/modules.py write`, which replaces section 5 only. Sections 1 to 4 are unchanged but for one sentence that points to section 5.

## 3. Root files

`roots.py write`: `RoadRootCrossRoot` (44 end modules, 708 of the track), `RoadRootMixed` (7, 53), `RoadRootWeakBase` (19, 297). `RoadRootTrackA` and `RoadRootOneMeasure` were up to date. Through `RoadRootCrossRoot` two modules with the prefix Gemini now come in: `GeminiCrossRootEpsBlocks`, `GeminiCrossRootNamesBridge`; the head says it.

## 4. Comments corrected (`scratch/comments.py`)

| Module | Said | Says now |
|---|---|---|
| `MainOpen` | OPEN: `CompareC`, `CompareA` | refuted; the bridges that start from them have a false hypothesis; other programs: `NamesC`, `NamesA`, open |
| `MainOpen` | OPEN: `FourRanked`, `BlocksAbove`, `LeastEps0`, `JointEps0` | proved, with theorem and reader |
| `MainOpen` | OPEN: `RestDecided` | still OPEN; Gemini's `decRestK` is named, `Computable` not proved |
| `WqoOpen` | OPEN: `SuccAll`, `BasesBelow`, `FixedBelow` | still OPEN; known below φ(ω,0) |
| `MainCompWide` | open whether all pairs are in the domain | they are not |
| `MainOrder` | no proof of `GapLaw` | proved: `gap_law_holds` |
| `OpsCountClosed` (2 places) | rule 5 open | answered in `OpsCountFive` |
| `MainBench` (5 cells of the table) | open: occurrence and list of minimal copies for one mover; computability for valid tapes; `MixedOcc` and the list for Mixed | `movers_occ_all`, `oneMover_front`, `valid_front`, `mixed_occ`, `mixed_front` |
| `EpsTabNames`, `EpsLowNames` | what is left for `NamesC` | adds that below ζ_ω there is a table now |
| `RoadMixedMinimaResidualColumns` (2) | whether `floorChart` is admitted is open | it is not: `floor_not_admitted` |
| `RoadMixedLeastSix` | no chart has a smaller sixth address | only if a least chart exists (N:read-4) |
| `RoadWeakBaseGtzAri` | no bound on the quantifiers | adds the equivalent sentence ∀x θ, `pat_pi1_prv` |
| `RoadWeakBaseRstCov` (2) | open in the models whether print(p) is a canonical code | proved: `cod_print` |
| `RoadWeakBaseSenClo` | minimal copies of patterns that are not closed, order of the names: not proved in the models | contained in `wholeSent` of `RoadWeakBaseClrSen` |

The first eight rows have the prefix `RoadCrossRoot`. **The three bridges** `compareC_implies_namesC`, `compareA_implies_namesA`, `compareA_implies_names_ordW` are used by no module and cited by none of ours; on the pages neither. They are cited in the notes check-gemini-1, check-compare-gap and explore-1 (all say that the hypothesis is refuted or reported as refuted) and in Gemini's receipt.

## 5. In files of Gemini and Dot (not edited)

- `GeminiCrossRootNamesBridge`, head and section 2: "direct bridges" from `CompareC` and `CompareA`. The theorems are right, the hypotheses false.
- `GeminiMixedMinimaResidual2`, head, `floorChart_admitted_iff`, `floorChart_least_iff`, and "the four open critical-value conditions (U1)–(U4) at `floorChart`": by `floor_not_admitted` both sides of these equivalences are false, so the four conditions are not open together: at least one fails.
- `GeminiCrossRootCompareGap` and `…2`: "resolves item 17" is too much (N:check-compare-gap); the second repeats the first.
- `GeminiCrossRootFreeBaseZeta`: right, but `GeminiCrossRootFreeBaseVeblen` goes further.
- Dot: nothing found on these statements.

## 6. Checks

- **Build:** all 1662 modules (without the one of 1.1) in one official build: exit 0, 15566 jobs. The 10 modules of Gemini that import a changed one: exit 0, 6998 jobs.
- **One import:** `scratch/All.lean` imports the 1662 modules in one file: exit 0. Axioms reached from their 109032 constants: `propext`, `Quot.sound`, `Classical.choice`.
- **Clashes:** `scratch/Scan.lean` over 17820 modules (with mathlib), 935755 constants: 0. Four theorems still exist twice with the same statement, the same four as in the first clean-up; Lean allows this.
- **Only comments:** for the 13 modules of section 4 the text without comments is the same as at HEAD (script in `comments.py`).

No stop by a safeguard.
