# Start here: one hour with the tapes

For a mathematician who knows ordinals and a little computability, and nothing of this project. State of 23 December 2026.

**The question.** A *tape* is a finite list of rows of numbers. A valid tape can have an ordinal as its *rank*, defined by a transfinite recursion with five rules. Is there a program that finds the rank, where there is one, from the tape? This is open.
What is proved: programs for several classes of tapes, and finite names, with a program that compares them, for all ordinals below an ordinal H. The ranks in the largest classes are exactly the ordinals below H.

## What to read, in this order

The Lean files are in `lean/LogicUnity/CrossRepo/`. In files that also contain proofs, read the definitions (`def`, `inductive`, `structure`, `abbrev`) with the comments above them, and skip the theorems.

1. [`EXPOSITION.md`](EXPOSITION.md), introduction and section 1: tapes, validity, the rules, small examples. Two hints: "place k from the end" counts the last entry as place 1, and rule 5 completes all rows of the new tape, not only the copied ones.
   To see whether the rules are clear, find by hand the tape that follows `(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,4,5)(2,3,5,6)`; it has 8 rows, and the last command of this page prints it.
2. `RoadCrossRootPlain.lean`: the same as definitions in Lean, line by line. The last ones are `PlainRank P x` ("P has the rank x") and `call`.
3. `RoadCrossRootPlainNames.lean`, up to `H`: the tapes T_n, the moves, the ordinal H. Words used there: C is the rank of the tape `eight`, a countable ordinal with ε_C = C. A *jump* is a group of rows; put after rows whose tape has
   an epsilon number as rank, it leads to the next value of a certain function, the ε-jump to the next epsilon number (appendix B.2 of the exposition).
4. `RoadCrossRootPlainMain.lean`: `MainQuestion` (open) and `MainResults` (proved). The question needs nothing beyond the files 2 and 3. The classes of tapes in the results need more: read section 4 of the exposition first (it uses words of
   sections 2 and 3; for now: a *block* is the list of the rows after the first three, and the *joint class* is contained in all five classes below) and take the classes `OrdP`, `OrdW`, `OrdK`, `OrdC`, `OrdA` as given. Their definitions are in `RoadCrossRootPlain{Ops,Blocks,Trees,Read,Classes,MainTrees}.lean`; they are long, and an hour is not enough for them.
5. `RoadCrossRootPlainArith.lean`, parts 1 to 4: computing with names, sequences x[n] for the ordinals below H, Hardy functions. Beyond the files 2 and 3 this needs little: `IsName` from file 4, `InChain`
   (reached by calls from some T_n; `RoadCrossRootPlainClasses.lean`), `LeastFor` (`RoadCrossRootPlainMore.lean`), and `OrdW` for the operations on tapes (`TapesClosed`). Section 5 of the exposition says it in words.
6. `RoadCrossRootPlainMore.lean`, as far as it interests you: orders read from the rows, shortest tapes, a covering. The ordinal C and the functions F_n[p,q] in it are defined in `RoadCrossRootPlainMainTrees.lean`,
   the operations on rows in `RoadCrossRootPlainBlocks.lean`.
7. `RoadCrossRootPlainRoot.lean`, if you like: two lists of calls from one tape, a comparison of the ordinals they lead to that looks only at numbers of rows, when it is right, and a tape with six rows where it is wrong. Beyond the files 2 and 3 it needs
   `Stable` (`RoadCrossRootPlainOps.lean`) and, for one statement, `InChain`. Two statements at its end, `IfMeasure` and `IfRanked`, have hypotheses for which no example is known.
   Four more files of the same kind exist and are not needed for a first hour: `RoadCrossRootPlain{Run,RunNames,RunJoint,Base}.lean` (how long a tape runs; numbers of names; the joint class; names at other bases).
8. Section 7 of the exposition: what is not known.

## What has to be trusted

- **Lean 4** (its kernel) and the definitions of **mathlib** that the statements use, mainly `Ordinal` with its powers and epsilon numbers, `Computable` and `Partrec`.
- **The definitions in the namespace `Plain`**, that is, that they say what you think they say. `MainQuestion` depends on 31 of them, `MainResults` on 124, `MoreResults` on 158, `ArithResults` on 151, `RootResults` on 64, the four further collections on 50 to 105, with overlap. No other definition of
  the project occurs in these statements. The check below prints this; the short program that counts is part of what is trusted for it. (It leaves private definitions out of its list; these are only the abbreviation `O` for `Ordinal.{0}`.)
- **Not** the proofs, nor the rest of the library.
- For `EXPOSITION.md`: a Lean name in brackets marks what is proved, *[computation]* what rests on a program without a proof. The sentences themselves are not checked by Lean. Appendix A has a table from the results to the plain statements.

## How to check it yourself

The commands are for a shell at the root of this repository, on the machine of the project. They need the version of Lean in `lean/lean-toolchain`, and the neighbouring folder `../inverse`, which `lean/lakefile.toml` refers to
and which is not part of this repository. On 23 December 2026 they were run by a reader who did not know the project, and everything was also built from nothing in a new copy (below).

Build the eight files with the proofs, and all they depend on (the last line should be `EXIT 0`):

```
M=$(printf 'LogicUnity.CrossRepo.RoadCrossRootPlain%sProof ' Main More Arith Root Run RunNames RunJoint Base)
lanes/main/agents-2026-12-23/tools/build.sh /tmp/build.log "$M"
```

This script is `lake build` in the folder `lean`, with a lock and a limit on memory; its paths are those of this machine.

Then the axioms, and the definitions behind the statements:

```
(cd lean && lake env lean ../lanes/main/agents-2026-12-23/definitions-5/scratch/Check.lean)
```

Expected: eight theorems `mainResults`, `moreResults`, `arithResults`, … have the types `MainResults`, `MoreResults`, `ArithResults`, …; each depends on the axioms propext, Classical.choice and Quot.sound, and no others (a gap in a proof would show as `sorryAx`);
and for each statement `outside Plain: []`.

To try a tape (its answers come from proved functions, the reading and printing of text is not proved):

```
lanes/main/agents-2026-12-23/tape-tool/tape.sh '(0,1,2)(0,1,2,3)(0,1,2,3,4)'
```

It prints that the tape is valid and has rank 1. The rule that applies and the next tape, here for the exercise above:

```
lanes/main/agents-2026-12-23/tape-tool/tape.sh --limit 20 --calls 1 '(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,4,5)(2,3,5,6)'
```

The limit is in seconds; without it the tool may look for a rank without end.

**From nothing.** The first build above uses files that were compiled earlier. This one compiles the committed state again, in a new folder; only mathlib and its companions are copied as compiled:

```
new=$HOME/.cache/logic-unity-new
mkdir -p "$new/inverse" && git clone . "$new/logic-unity"
rsync -aR --exclude .lake ../inverse/./logic-lineages/lean ../inverse/./logic-lineages-papers/04-pure-r1-calculator/lean ../inverse/./alexander-open-problems-results/alexander-dissertation-lean "$new/inverse/"
mkdir -p "$new/logic-unity/lean/.lake" && cp -rL --preserve=timestamps lean/.lake/packages "$new/logic-unity/lean/.lake/"
cd "$new/logic-unity/lean"
LEAN_NUM_THREADS=4 lake build $(printf 'LogicUnity.CrossRepo.RoadCrossRootPlain%sProof ' Main More Arith Root Run RunNames RunJoint Base)
lake env lean ../lanes/main/agents-2026-12-23/definitions-5/scratch/Check.lean
```

It compiled 3624 files (3219 of this project, 405 of the neighbour) without an error, in 73 minutes with four processes; the largest took 4.6 GB of memory. The new folder has 18 GB, 7 of them mathlib and its companions.
Lake's lines "repository … has local changes" for mathlib and its companions can be ignored: here only file modes differ.

*Another machine* (not tried) needs `elan` or the right version of Lean, this repository, and next to it the three folders of `../inverse` named above, at the commits `e407174` (logic-lineages), `a4df2fc` (logic-lineages-papers) and
`b691bdd` (alexander-open-problems-results). Instead of the line with `cp`, `lake exe cache get` in `lean` should fetch the compiled mathlib over the network. The scripts `build.sh` and `tape.sh` are not needed for this; `build.sh` has the paths of this machine.

## What is open

- **The main question:** a program for all valid tapes with a rank below H, `MainQuestion`.
- Has every valid tape a rank? Yes, if there is a normal measure; otherwise not known.
- Is there a program that compares the ranks of all pairs of tapes of the two largest classes, `OrdC` and `OrdA`? The two programs given here do not answer for all pairs (`GeminiCrossRootCompareGap.not_compareC`, `not_compareA`, by Gemini, second reader N:check-compare-gap).
- Some valid tapes with four rows are known to be outside all these classes, for example `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3`. This one has rank 0 (that it has a rank: `RawShortRanked.short_prefix_ranked`; the value: `GeminiCrossRootFourRanked.out4_rank_zero`, by Gemini, second reader N:check-gemini-1).

The list with exact statements is section 7 of the exposition. For the theorems of the library by subject, go on with [`README.md`](README.md).
