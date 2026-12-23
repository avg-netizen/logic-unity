# The definitions under the main theorems

Subagent lane, 23 December 2026. Eight new modules `RoadCrossRootPlainMain*`; no existing module was changed. Grades: [Lean] proved, [computation] run, [reading] compared by eye.

## 1. Where the text and the library differ [reading]

No difference was found in section 1 of the exposition (tapes, copying, completing, rules, calls), nor in what the main question asks. In the appendices the text is less exact than the library in two places. In both the plain definitions follow the library.

- **B.4, the cuts that `mk` can use.** The text allows every start of a second word of a `cat` that lies under a closing row of a `cap`, if the outermost of these closing rows points to the start of the word. The library allows less (`Wd.dS`, `Wd.dep`): the way from the word to the cut may only pass through `cat` and `cap`, not through a word closed by `ovr`, `hi`, `inn`, `ptr` or `nst`; and in the word formed by an `mk` only the cut that this `mk` has used can be used again. The text refers to `Wd.dS` for the exact condition, so it is imprecise, not contradictory. Whether the wider reading would also give true amounts was not looked at.
- **Appendix D, the wider trees of `OrdW`.** The text says "with conditions on their ranks" and gives no conditions. They are now in `WTree.Rank`, in words in section 5 below.

## 2. What a reader had to trust [computation, `scratch/Deps.lean`]

The program starts from the statements (not the proofs) of the theorems in the eight modules and follows types and values of definitions of this project. Theorems inside values are not followed; generated constants are not counted.

| Statements in `RoadCrossRootMain…` | Theorems | Definitions | Depth |
|---|---|---|---|
| `Class` | 27 | 860 | 21 |
| `Joint` | 17 | 818 | 21 |
| `Names` | 9 | 517 | 23 |
| `More` | 32 | 1009 | 21 |
| `Order` | 15 | 1015 | 21 |
| `Open` | 41 | 1359 | 21 |
| `Comp` | 26 | 877 | 21 |
| `CompWide` | 23 | 1197 | 21 |
| all eight | 190 | 1845 | 21 |

"Depth" is the largest number of steps on a shortest chain from a statement to a definition. `scratch/deps-all.tsv` lists all 1845 with depth, module and agreement theorems. 73 of them stood on one side of an equation or equivalence in the namespace `Plain` before this work, and 90 do now (`deps-all-after.tsv`). This count is by the form of the theorems, so it includes some that give only part of a definition.

The new statements need much less, and by a program (`scratch/PlainDeps.lean`) everything they need is from mathlib or in the namespace `Plain`:

| Statement | Definitions | Depth | In the library |
|---|---|---|---|
| `PlainMain.MainQuestion` | 31 | 6 | 137, depth 14 |
| `PlainMain.MainResults` | 124 | 13 | |
| the class `OrdK` | 85 | 11 | 512, depth 20 |
| the class `OrdC` | 87 | 11 | 517, depth 20 |
| the class `OrdW` | 93 | 14 | 561, depth 28 |
| the class `OrdA` | 97 | 11 | 705, depth 24 |

The *files* with plain definitions do import the library: `RoadCrossRootPlain` imports `RawValidCallOrder`, and the others hold definitions and proofs of agreement together. `RoadCrossRootPlainMain` therefore does not import mathlib alone. What is checked is that no definition used in the statements is a library definition.

## 3. The statements [Lean]

`RoadCrossRootPlainMain.lean` has statements only; `RoadCrossRootPlainMainProof.lean` proves them.

- `MainQuestion`: open. `mainQuestion_iff`: equivalent to `Open.MainQuestion` of the library. Names are data here, a number and a list over ℕ ⊕ ℕ, with the encodings of mathlib; the library has an encoding of its own for moves.
- `ClassMap` (`classMap`): the five inclusions between `OrdP`, `OrdK`, `OrdC`, `OrdW`, `OrdA`, and three tapes that exclude all others.
- `ClassRanked` (`classRanked`): every tape of `OrdA` is valid and has a rank below H.
- `RanksAll` (`ranksAll`): the ranks of `OrdK`, of `OrdC` and of `OrdA` are exactly the ordinals below H.
- `NamesAll` (`namesAll`): exactly the ordinals below H have names.
- `NamesKnown` (`namesKnown`): one partial recursive function returns a name of the rank for every tape of `OrdK`, and never a wrong name on any tape.
- `TestsKnown` (`testsKnown`): for each of the five classes a partial recursive test that halts on every valid tape with a rank and is right whenever it halts. Each says yes at some valid tape and no at another, so none of these statements is empty.
- `CompareKnown` (`compareKnown`): a partial recursive comparison, always right, with its exact domain `Compared`: both tapes in `OrdW`, or both named, or one in `OrdP`, the other named, and a named tape of `OrdP` between them. `compared_known`: so it answers for two tapes of `OrdK` and for two of `OrdW`.
- `mainResults`: all of these together.

The definitions behind them, in `RoadCrossRootPlainMainTrees.lean`: the constant C as the rank of the tape with 8 rows; G[p,q] and F_n; the values of expressions; trees, jumps and words with rows, amounts and ranks as ordinals, without descriptions or budgets; `RecBlock`; the wider trees and `WideBlock`. Agreement:

- `C_eq`, `veb_fam` (F_n[p,q]), `value_iff`, `sum_iff` (`…Base`);
- `counts_iff`, `closes_iff` (`…TreesProof`: what a part with another jump counts, and the rank of a composite);
- **`recBlock_iff`**: `RecBlock U ↔ TreeBase U`; `tree_rank`: the rank of a tree is the only rank of the tape "stem and rows" (`…TreesTo`, `…TreesFrom`);
- **`wideBlock_iff`**: `WideBlock U ↔ WideT U`; `wide_rank` (`…WideProof`);
- `ordP_eq`, `ordK_eq`, `ordC_eq`, `ordW_eq`, `ordA_eq` (`…Proof`).

With `recBlock_iff` the plain classes no longer rest on the library's `TreeBase`.

## 4. An independent program [computation]

`scratch/tapes.py` is written from the text of section 1. `scratch/TapesLib.lean` asks the library (`patternSyntax`, `Raw.case`, `rawStep`) about the same tapes. Compared were validity on all tapes, and on the valid ones the rule and the calls 0 and 1 (also call 2 under rule 4, up to 60 rows). **No difference** on 514 699 different tapes:

- all valid tapes with 2, 3, 4, 5 and 6 rows: 1, 7, 112, 4032 and 318 528;
- 141 268 valid tapes with 7 to 150 rows: random ones, random ones not under rule 2, and tapes met on random runs of calls;
- 50 751 tapes that are not valid, each one random change away from a valid one (for these only validity was compared).

495 876 calls were equal row by row, the longest with 517 rows. As a control, six wrong versions of the program, each with one small change, were run on a sample of 13 860 of these tapes; each differed at between 419 and 6619 of them.

Limit: the program and the plain definitions in Lean were not written by strangers. Its author had read the Lean files before.

To repeat: `python3 tapes_gen.py DIR`, then `lean --run TapesLib.lean DIR` with the search path of `chk.sh`, then `cmp DIR/py.txt DIR/lib.txt` (about 3 minutes, 0.5 GB in DIR).

## 5. Suggested changes to `EXPOSITION.md`

- B.4, last paragraph, after "has to point to the start of a": "The way from a to the cut may pass only through `cat` and `cap`, not through a word closed by another constructor. In a word formed by `mk` only the cut that this `mk` used can be used again." **Remark (audit 18):** this wording is not exact. A cut used by an `mk` can also be used again in a word formed from that word by `cat` with a word to the right, or by `cap`; it cannot if that word stands to the right in a `cat` (`audit-18/scratch/VacPlain.lean`). Proposed: "A new cut can be reached only through `cat` and `cap`. A cut that an `mk` has used can be used again in the word formed by this `mk`, and in words formed from it by adding a word to the right (`cat`) or a closing row (`cap`)."
- Appendix D, "More on `OrdW`", for the conditions: "A wider tree is a block of `OrdP`, or is formed from wider trees by the operations for x·y, x^y and x^x, or is a base with a word, or a base with the three rows of the last line of B.3. The rank of a base has to be an epsilon number, those of positions and coefficients epsilon numbers from C on. A block placed after a word must not have the rank 1, and its rank is below ε₀ or at least C. The words are made with `one`, `cat`, `cap`, `ovr` and `mk`, with the cuts of B.4. The jump of a closing row is the largest one in the word, in the order of B.6. The last part carries the largest jump of the whole word, and the amount c for it is at least ω. Then the rank is G(o + c) as in B.6; there is no condition on the numbers n. As in B.6 there is a variant in which a block contained in the word, of rank at least that of the base, is used in place of the base. (`Plain.WTree.Rank`, `Plain.wideBlock_iff`)"
- Section 5 or 7: a reference to `RoadCrossRootPlainMain` as the short list of what is proved and what is open.

For `ROADMAP.md`: "The main question and the main results are stated in `RoadCrossRootPlainMain` from mathlib and plain definitions only, and proved in `…PlainMainProof`."

## 6. Not covered

- The library's names theorem holds for the larger class `NamedC tabS`. Its definition contains the table of a program, so only `OrdK` is stated here.
- The results in the other `RoadCrossRootMain…` modules have no plain statement yet: canonical and shortest tapes, programs for sums, products and powers, limits, the coverings `covL` and `liftC`, the numbers of rows, and the other open statements in `Open`.
- The existence statements do not say which program it is. That is in the proofs.
- Nothing new is claimed on the open comparison for all pairs of `OrdC` or `OrdA`.
