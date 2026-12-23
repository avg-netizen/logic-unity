# START-HERE.md followed by someone new, and a build from nothing

23 December 2026, Claude (Opus 5.6). The files of part 1 were read in the order of the page, without earlier knowledge; to find where an unexplained word comes from I then also looked into sections 2 and 3, appendix B.2 and `RoadCrossRootPlainMainTrees`. The notes were written down after that. No new result about ranks is in here.

## 1. The reader

### Where the Lean statement and the words differ

1. **`SeqOne` says less than its comment** (`RoadCrossRootPlainArith`, line 65). The comment: "for every x < H and every n there is exactly one entry … It is below x, if x > 0."
   The statement is `∃! y, Entry x n y ∧ (0 < x → y < x)`: exactly one entry *among those below x*. A second entry y ≥ x is not excluded by it.
   The statement of the words is true, with the proof that is already there: `scratch/SeqOneWords.lean` has
   `∀ x < H, ∀ n, (∃! y, Entry x n y) ∧ ∀ y, Entry x n y → 0 < x → y < x` [`seqOneWords`], and that it implies `SeqOne` [`stronger`].
   For limits x, `SeqKnown` already excludes such an entry (strictly increasing with supremum x); for successors I saw nothing in the plain statements that does.
   While this run was going, another lane found the same and added `PlainRoot.SeqOneStrict` (commit 4407b3a); the exposition names it. Nothing is left to do except the comment at `SeqOne`.
2. The header of `RoadCrossRootPlainMain` (line 9) says "the six rules"; there are five, in the text and in `PlainRank`.
3. `CompareKnown` begins with `∃ f, NamesWell f ∧ ∃ g …`: for *some* naming function f there is a comparison. "With a function f that names the ranks as above, there is …" can be read as *for every* such f.
4. `Check.lean` prints `outside Plain: []`, but leaves private definitions out of this list without saying so. I listed them: they are only the local abbreviations `O` for `Ordinal.{0}`. So nothing is hidden, but the page did not say it.

Everything else that I compared (the files 2 to 4, `RoadCrossRootPlainArith`, `RoadCrossRootPlainMore`, always with the classes taken as given) says what its comment says.

### What I could not understand from what I had read so far

- Section 1, copying: "the places l+2 and l+1 from the end". Is the last entry place 0 or place 1? Only the Lean comment at `fromEnd` says it: place 1.
- Section 1, rule 5: "complete every row of the copy". All rows of the new tape, or only the copied ones? All (`completeAll`). It matters: under `(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,3,4,5)(4,5,6)` the old row 4 is completed too.
- Section 1, "stable … whatever rows are appended to it": completing a row looks only at earlier rows, so I looked for a reason that is not there. Appendix A says that the words can be left out, and that only rows of odd length greater than 3 are meant.
- Section 1, "isolated": "at least l+5 with step l ≥ 3" means at least l+5 entries.
- Section 1, ω-pointer: "this tape of n rows" is B followed by D, not D.
- `RoadCrossRootPlainNames` (third in the order): "the tape of C", "ε-jump", "jump", "moves". C and the jumps are explained in section 2 and appendix B.2, which the page did not name.
- Section 4 (fourth in the order): it begins "defined like the joint class", which is section 3. Also unexplained at this point: block, assembled block, attained and well-formed description, normal term, F_(n+1), appendix B.2.
- `C` in Lean is a supremum (`sSup {x | PlainRank eight x}`); the comment "a set with one element" is a theorem that is not named there (`eight_rank`, in `RoadCrossRootPlainMainBase`). If the set were empty, C would be 0. For H the same worry is answered by `H_lub`, and by `NamesAll`.
- `RoadCrossRootPlainMore` uses `C`, `veb`, `fam`, `stem`, `place`, `next`, `jump`, `RecBlock`; the page did not say that they are in `RoadCrossRootPlainBlocks` and `RoadCrossRootPlainMainTrees`.
- Section 5: the constant 2604 in k^(k/2604), and "normal measure", come without a word of explanation.
- The tape tool says "in the cone of a chain root" where the exposition says "reached from the chain".

### The commands

All commands of the page ran and printed what was announced: the build `EXIT 0` (6635 jobs, all up to date, 4 s), the check with 31, 124, 158 and 151 definitions, the tape with rank 1. Two remarks:
the build log has 32239 lines, and only its end is of interest; and `tape.sh --calls` on a tape outside all classes looks for the ranks of the calls without end, unless one adds `--limit SECONDS` (I stopped it after 2 minutes).

### By hand

Worked out on paper before the tool was asked; S = `(0,1,2)(0,1,2,3)(0,1,2,3,4)`.

- `S (1,3,4,5)`: step 1, a = 3, b = 4. Row 3 would be copied; its entry 2 is not below 1 and does not occur in the last row. So it cannot be copied: rule 2, the next tape is S, rank 1. Tool and definitions: the same.
- `S (0,1,2,4,5)(2,3,5,6)`: step 1, a = 3, b = 5, so rows 3 and 4 are copied, moved up by 2, and 2 becomes 3: `(0,1,3,5,6)(0,1,3,6,7)`. Completing inserts 2 in both. Next tape:
  `S (0,1,2,4,5)(0,1,2,3,5,6)/3(0,1,2,3,5,6,7)(0,1,2,3,7,8)/3(0,1,2,3,7,8,9)`, by rule 5. Tool and definitions: the same (`#eval` gave `true`).

### In my own words

- *The question.* Rewriting a tape by five rules is a recursion that can branch over all natural numbers, and gives an ordinal if it is well founded. Is there one algorithm that reads a valid tape and, whenever its rank exists and is below H, stops with a name of
  this rank: a number n and a list of moves that lead from the tape T_n to a tape with the same rank? On other tapes it may run forever or answer anything.
- *What is proved.* Every ordinal below H has a name, and names can be compared, added, and so on by programs. For a list of classes of tapes, membership can be found out if the tape has a rank; for `OrdK`, whose ranks are all ordinals below H, a program finds the
  name. So every *ordinal* below H is reached, but not every *tape*. Tapes with four rows are known for which nothing here gives an answer.
- *What I would have to trust.* Lean and mathlib's definitions; about 30 definitions for the question, which I read and believe; about 125 to 160 for each of the three lists of results, of which I read only a part (not the classes); and that the files Lean checked are these files. This last point is what part 2 is about.
- *Where I am not sure.* Not about the question. About what is proved: I could not say from the page how far the comparison goes in `OrdC` and `OrdA`, and I take the five classes on faith, since I did not read their definitions; so for me "for several classes" has little content beyond `OrdK`'s ranks.
  About trust: I am sure of the list, but not that the definitions of the classes agree with the words of section 4.

My estimate, not a measurement: an hour is enough for a person for the steps 1 to 4, if the classes are taken as given, and not for 5 and 6.

## 2. The build from nothing

**Nothing is missing from the committed state, and every file compiled.** A new clone, no compiled file of the working copy, mathlib and its companions copied as compiled.

| | first run | second run |
|---|---|---|
| commit | `ba82efa` | `649b803`, on top of the first run |
| targets | the proofs of `PlainMain`, `PlainMore`, `PlainArith` | also those of `PlainRoot`, `PlainRun`, `PlainRunNames`, `PlainRunJoint`, `PlainBase` |
| files compiled | 3604: 3199 `LogicUnity`, 132 `Alexander313`, 253 `Proofs` and `OriginalProblems`, 20 `R1Calculator` | 20 more, all `LogicUnity` |
| time | 71 min 16 s (12:37 to 13:48), at most 4 processes, other agents working | 90 s |
| result | `EXIT 0`, 6635 jobs, no error, no `sorry` | `EXIT 0`, 6655 jobs |
| memory, one process | 4.6 GB (`RoadCrossRootOpsCountMap`; next `RoadCrossRootUniqOut`, 3.8 GB) | 0.8 GB |
| memory, all processes | 5.9 GB | 1.5 GB |

Memory is anonymous memory, sampled every 2 s, so short peaks can be missed. The first run has 844967 lines of source.

- *Check of axioms and definitions* against the fresh build: `definitions-3/scratch/Check.lean` after the first run (31, 124, 158, 151 definitions), `definitions-5/scratch/Check.lean` after the second (also 64, 50, 51, 105, 94);
  each theorem depends on propext, Classical.choice and Quot.sound, and each list is `outside Plain: []`. In the whole build log no other axiom is printed.
- *Files the committed state lacks:* none. No file under the three modules is untracked or changed in the working copy (checked at the start), and the clone compiled. At this time the working copy has uncommitted changes in other files, none of them under these modules.
- *Compared with the working copy:* of the 3604 compiled files 3344 are the same byte for byte, 260 differ. 14 of these have the same inputs and the same size, so Lean does not always write the same bytes; the others all lie above a file that differs.
- *The neighbour `../inverse`:* its three folders were copied without compiled files, at the commits e407174 (logic-lineages), a4df2fc (logic-lineages-papers), b691bdd (alexander-open-problems-results); there the working files equal the commits except for file modes.
  Lake compiled 273 files in this copy. In the original no source or compiled file changed. One slip: my `git status` there at 12:32 rewrote the cache file `.git/index` of logic-lineages and alexander-open-problems-results (no content). `lake` in the working copy does the same to mathlib.
- *Not done:* mathlib was not compiled again; no other machine; the commands of the page were run in pieces (copying and the start of the build in a second folder, stopped after some files so as not to pass four processes; the full build with the same command in the first).
- *Left on disk:* `/home/other/.cache/logic-unity-fresh/`, 26 GB (logs `build1.log`, `build2.log`, `check1.log`, `check2.log`; `page-test/` is the second folder). It can be deleted.

## 3. The page

`START-HERE.md`: words that the third and fourth file use before they are explained; the two hints of section 1; an exercise by hand with its command; the check in one line instead of the long search path; a time limit for `tape.sh --calls`; the private definitions;
the build from nothing, and what another machine needs; the fourth statement file, and one sentence on the four after it. The page has grown from 70 to about 98 lines.

**For `EXPOSITION.md`** (not edited; line numbers of commit 649b803):

1. Line 33: say that the last entry is at place 1 from the end.
2. Line 55 (rule 5): "complete every row of the copy" should be "every row of the resulting tape, also the old ones".
3. Line 74: leave out "whatever rows are appended to it", or say that it changes nothing (appendix A), and say "rows of odd length greater than 3".
4. Line 75: "at least l+5 entries with step l ≥ 3".
5. Line 78: "to this tape of n rows" should be "to B followed by D, which has n rows".
6. Start of section 4: two sentences for a reader who comes from section 1: what a block, a jump, C and F_n are, and where they are defined (section 2, appendices B.1 and B.2).
7. Line 265: a few words on "normal measure", as in the comment of `PlainRoot.IfMeasure`.
8. Line 233: say that 2604 is only what the proof gives, if that is so.
9. Table in section 4, `OrdC`: "compared, but not proved for all pairs" could name the pairs for which it is proved, as `Compared` does.

**For whoever next changes the Lean files** (comments only): "the six rules" in the header of `RoadCrossRootPlainMain`; the comment at `PlainArith.SeqOne`; at `Plain.C`, the name of the theorem that the set has one element. The tape tool could say "reached from the chain" for "in the cone of a chain root".
