# What the proofs of the five plain theorems really use

25 December 2026, Claude Opus 5.6 (subagent, lane A), claim `slim-closure`. Theorems: `orderThree`, `strength`, `coreTwo`, `compensOne`, `romega`; `points_wf` in `RoadCoreTwoPlainCount` separately. Everything here is [computation] from the sources and compiled files. No import was changed and no smaller project was built, so the sizes in section 4 are not tested by a compile.

## 1. What is used

"Used" are the constants that occur, directly or through others, in the statement or proof. "Lines used" are the lines of the declarations of these constants, with their comments, without `variable`, `open` and file headers.

| Theorem | by imports: modules / lines | with used constants: modules / lines of these files | lines used |
|---|---|---|---|
| `orderThree` | 2,657 / 633,026 | 519 / 177,394 | 90,394 |
| `strength` | 2,670 / 636,288 | 418 / 121,983 | 56,029 |
| `coreTwo` | 2,700 / 647,364 | 69 / 26,042 | 12,106 |
| `compensOne` | 2,680 / 639,479 | 505 / 130,979 | 61,505 |
| `romega` | 2,673 / 637,041 | 52 / 18,442 | 5,419 |
| all five | 2,714 / 651,503 | 785 / 247,076 | 128,350 |

With `RoadCoreTwoPlainCount` it is 2,715 modules. All five by group (modules / lines used; the group is the repository or the beginning of the module's name):

| Group | by imports, modules / lines | used, modules / lines used |
|---|---|---|
| Road | 112 / 36,044 | 99 / 23,589 |
| Rn | 169 / 99,199 | 96 / 28,779 |
| Wilken | 264 / 65,394 | 20 / 2,231 |
| Walls | 24 / 24,132 | 19 / 5,414 |
| Dot | 511 / 87,867 | 152 / 21,379 |
| Lineages (in this repository) | 12 / 1,282 | 4 / 77 |
| others of this repository (Height, Cone, Relative, …) | 1,194 / 268,538 | 182 / 23,641 |
| alexander-open-problems-results | 132 / 25,299 | 125 / 16,107 |
| logic-lineages | 276 / 39,752 | 73 / 5,006 |
| logic-lineages-papers | 20 / 3,996 | 15 / 2,127 |

No module's name begins with Gemini; Gemini's work is under other names (section 5). `coreTwo` and `romega` use nothing from Dot, alexander or the papers.

**Three statements and `compensOne` cost almost everything.** Taken one by one (they overlap):

| Statement | modules | lines used |
|---|---|---|
| `wallLaw` (in `orderThree`) | 494 | 83,917 |
| `twoRows` (in `strength`) | 385 | 49,570 |
| `wallsEnumerated` (in `orderThree`) | 280 | 35,945 |
| `compensOne` | 505 | 61,505 |
| **the other 33 parts of the four other theorems, with `points_wf`** | **128** | **25,842** |

- `wallsEnumerated` is expensive because of its clause Γ₀ < Θ (`RoadWalls3Law.gamma_below`).
- 11 of the 15 parts of `orderThree` need 2,500 to 6,400 lines each, `gap` and `coreBound` about 9,500.
- The 128 modules are Road 78 / 20,179, Rn 16 / 3,472, Walls 8 / 867, logic-lineages 22 / 831, four others 493.
- The 125 alexander modules come in wherever the pattern comparison is needed as a computable function (`RnCarlson313.test_computable`, about 6,000 lines only for that) and through the comparison with Wilken's calculus.

## 2. Which imports pull in the rest

There is no single module near the bottom. Two causes:

**(a) Imports of which the module does not need the top.** Changing only the imports, best first; each row includes those before it (start: 2,714):

| Module | instead of | would do | closure after it |
|---|---|---|---|
| `HeightChainUpperExact` | `HeightChainUpperBHO` | `ConeWilkenUpperExact` | 2,498 |
| `RawRankBound` | `WideNativePortReduction` | `RawLiteralReach` | 2,314 |
| `Wilken2021W147AlphaPlusWindowClosure` | `Wilken2021W146CriticalStartTracking`, `Wilken2021MuLambda` | `Wilken2021W48IndexSegmentation`, `Wilken2021W43CanonicalLambda` | 2,237 |
| `CrossingPlacement` | `UniqueCrossing` | nothing (keep `IV6HereditaryMarkerTransport`) | 2,140 |
| `BOGainMultiplication` | `RawPayloadOverlap` | `RawIsolatedProduct` | 2,040 |
| `Proofs.N56.BoundedTests` (logic-lineages) | `Proofs.N56.JumpColumns` | `Proofs.N33.MaxDefs` | 2,003 |

Modules further up that now get something through such an import would have to import it themselves. With every import in the library cut in this way the closure is still **1,779 modules, 477,417 lines**.

**(b) Files that hold more than is needed.** Only 430 of the 785 modules are used to 90 % or more; the unused theorems in the others bring in the remaining 1,000 modules. For all five no small set of files settles this: 14 best splits after (a) lead only to 1,539. For `coreTwo` and `romega` a few do. After (a), keeping only the used declarations in these files, one after the other:

| File | closure for `coreTwo` and `romega` |
|---|---|
| (start) | 1,723 |
| `RoadStrengthPlainProof` | 888 |
| `RoadOrderThreePlainSets` | 702 |
| `RnEncoderRawBLP`, `RnCarlson313`, `RnGeneralCarlsonRecurrence`, `RnAdditiveComponents` | 417 |
| `LevelCore`, `RnRowKComponents`, `RnGeneralCoreHierarchy`, `RnAllRowCore313` | 199 |
| `RnFirstPairWitness`, `RnHardWall` | 132 (used: 94) |

## 3. Method and its limits

`scratch/graph.py` reads the imports from the sources, `scratch/deps.lean` reads the 2,715 compiled files one by one, `scratch/used.py`, `cuts.py`, `edges.py`, `parts.py`, `dom.py`, `stats.py` and `who.py` count.

- The compiled terms do not show what only the elaborator needs: notations, attributes, instances found and then unfolded, simp lemmas that hold by definition, names after `open`. In the 785 files: 29 with local or scoped notation, 44 with attribute or instance lines, 6 with `open private`, 2 with `run_cmd`. So the real numbers are somewhat larger; only a compile tells how much.
- 134 names (mostly equation lemmas) are made in two modules; one was chosen. This moves the counts by one or two modules.
- The order in section 2 is greedy, not proved to be the best.

## 4. Proposal (not carried out)

A new project with copied files; the library here stays as it is. Copying whole files is not worth it: 1,779 modules. So files are copied **cut down to the used declarations**, with names and namespaces kept, so that each theorem can be compared with the one here.

**Step 1, the small project.** `coreTwo`, `romega`, `strength` without `twoRows`, `orderThree` without `wallLaw` and `wallsEnumerated`, and `points_wf`.
- 128 files, about 26,000 lines and the headers; the files they are cut from have 55,359 lines.
- Compile: the 128 whole files took 7 minutes of process time in our records (107 of them have a record), so a few minutes with 4 workers; mathlib comes from its cache.
- No `open private`, no `run_cmd`; 7 files with notation, 9 with attributes or instances.
- The plain files keep their statements; `Results` of `orderThree` and `strength` would be shorter by the missing conjuncts, and the text must say so.

**Step 2, the rest.** `twoRows` and `compensOne`, then `wallsEnumerated` and `wallLaw`: 785 files and about 128,000 lines altogether. The whole files took 40 minutes of process time (747 with a record); the fresh build of 23 December ran 3.0 times faster than its process time with 4 workers, so about a quarter of an hour. Worth doing only if a reader asks for these statements in the same project; or shorter proofs first: Γ₀ < Θ, and the classical content of `test_computable` without computability.

**How.**
1. A script writes the files: for every used module the import lines from the used constants, then `open`, `namespace`, `section`, `variable`, notation and attribute lines, and the used declarations by their line ranges.
2. Compile, and put back by hand what only the elaborator needed.
3. Check the end: the statements literally the same as here, the axioms, a replay by the kernel.
4. One library, mathlib at the same commit from a clean checkout (the build here reports local changes in its packages; in mathlib they are file modes only), one page that says which file proves what.

I have no basis for the time of step 2 of this list. A trial with `romega` alone (52 files, 5,400 lines) would show it.

## 5. Whose work is in it

By the producer line of our notes, else the co-author line of the commit that added the file. For Dot's files that line names the agent who filed them, not the author. The four modules (step 1) and 197 modules (all) without a record are from 11 to 19 December.

| | step 1 (128) | all five (785) |
|---|---|---|
| Claude Opus 5.6: Road, Lineages | 79 | 102 |
| Claude Opus 5.5 | 7 | 36 |
| Claude Fable 5.2 (without Dot's files) | 5 | 50 |
| Gemini Web, by our notes | 10 | 35 |
| Dot, by the names | 1 | 152 |
| logic-lineages (Claude, GPT Sol, by its README) | 22 | 73 |
| alexander-open-problems-results ("AI systems at the repository owner's direction") | 0 | 125 |
| logic-lineages-papers | 0 | 15 |
| no record of the author | 4 | 197 |

- None of the four repositories has a licence file. A public project needs one, and the decision is the user's.
- The mathematics to be cited: Carlson (patterns of resemblance, 2001, 2009, 2016), Wilken (2006 to 2021), Buchholz (ordinal notations), for `orderThree` and `strength` also the notes named in the plain files.
- I did not search the 785 files for text taken from outside; a search for copyright and licence notices found none that names an outside source.
