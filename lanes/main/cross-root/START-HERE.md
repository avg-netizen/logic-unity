# Start here: one hour with the tapes

For a mathematician who knows ordinals and a little computability, and nothing of this project. State of 23 December 2026.

**The question.** A *tape* is a finite list of rows of numbers. A valid tape can have an ordinal as its *rank*, defined by a transfinite recursion with five rules. Is there a program that finds the rank from the tape? This is open.
What is proved: programs for several classes of tapes, and finite names, with a program that compares them, for all ordinals below an ordinal H. The ranks in the largest classes are exactly the ordinals below H.

## What to read, in this order

The Lean files are in `lean/LogicUnity/CrossRepo/`. In files that also contain proofs, read only the lines with `def`, `inductive`, `structure`, `abbrev` and the comments above them.

1. [`EXPOSITION.md`](EXPOSITION.md), introduction and section 1: tapes, validity, the rules, small examples.
2. `RoadCrossRootPlain.lean`: the same as definitions in Lean, line by line. The last ones are `PlainRank P x` ("P has the rank x") and `call`.
3. `RoadCrossRootPlainNames.lean`, up to `H`: the tapes T_n, the moves, the ordinal H.
4. `RoadCrossRootPlainMain.lean`: `MainQuestion` (open) and `MainResults` (proved). The question needs nothing beyond the files 2 and 3. The classes of tapes in the results need more: read section 4 of the exposition first and take the
   classes `OrdP`, `OrdW`, `OrdK`, `OrdC`, `OrdA` as given. Their definitions are in `RoadCrossRootPlain{Ops,Blocks,Trees,Read,Classes,MainTrees}.lean`; they are long, and an hour is not enough for them.
5. `RoadCrossRootPlainArith.lean`, parts 1 to 4: computing with names, sequences x[n] for the ordinals below H, Hardy functions. Beyond the files 2 and 3 this needs little: `IsName` from file 4, `InChain`
   (reached by calls from some T_n; `RoadCrossRootPlainClasses.lean`), `LeastFor` (`RoadCrossRootPlainMore.lean`), and `OrdW` for the operations on tapes (`TapesClosed`). Section 5 of the exposition says it in words.
6. `RoadCrossRootPlainMore.lean`, as far as it interests you: orders read from the rows, shortest tapes, a covering.
7. Section 7 of the exposition: what is not known.

## What has to be trusted

- **Lean 4** (its kernel) and the definitions of **mathlib** that the statements use, mainly `Ordinal` with its powers and epsilon numbers, `Computable` and `Partrec`.
- **The definitions in the namespace `Plain`**, that is, that they say what you think they say. `MainQuestion` depends on 31 of them, `MainResults` on 124, `MoreResults` on 158, `ArithResults` on 151, with overlap. No other definition of
  the project occurs in these statements. The check below prints this; the short program that counts is part of what is trusted for it.
- **Not** the proofs, nor the rest of the library.
- For `EXPOSITION.md`: a Lean name in brackets marks what is proved, *[computation]* what rests on a program without a proof. The sentences themselves are not checked by Lean. Appendix A has a table from the results to the plain statements.

## How to check it yourself

The commands are for a shell at the root of this repository. They were run on 23 December 2026 on the machine of the project, where everything was already compiled; a build from nothing has not been tried for this page, nor another machine.
The build needs the version of Lean in `lean/lean-toolchain`, and the neighbouring folder `../inverse`, which `lean/lakefile.toml` refers to and which is not part of this repository.

Build the three files with the proofs, and all they depend on (the last line should be `EXIT 0`):

```
lanes/main/agents-2026-12-23/tools/build.sh /tmp/build.log "LogicUnity.CrossRepo.RoadCrossRootPlainMainProof LogicUnity.CrossRepo.RoadCrossRootPlainMoreProof LogicUnity.CrossRepo.RoadCrossRootPlainArithProof"
```

This script is `lake build` in the folder `lean`, with a lock and a limit on memory; its paths are those of this machine.

Then the axioms, and the definitions behind the statements:

```
cd lean
export LEAN_PATH=$(ls -d "$PWD"/.lake/build/lib/lean "$PWD"/.lake/packages/*/.lake/build/lib/lean "$PWD"/../../inverse/logic-lineages/lean/.lake/build/lib/lean "$PWD"/../../inverse/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean | tr '\n' ':')
lean ../lanes/main/agents-2026-12-23/definitions-3/scratch/Check.lean
cd ..
```

Expected: `mainResults`, `moreResults` and `arithResults` have the types `MainResults`, `MoreResults` and `ArithResults`; each depends on the axioms propext, Classical.choice and Quot.sound, and no others (a gap in a proof would show as `sorryAx`);
and for each statement `outside Plain: []`.

To try a tape (its answers come from proved functions, the reading and printing of text is not proved):

```
lanes/main/agents-2026-12-23/tape-tool/tape.sh '(0,1,2)(0,1,2,3)(0,1,2,3,4)'
```

It prints that the tape is valid and has rank 1.

## What is open

- **The main question:** a program for all valid tapes with a rank below H, `MainQuestion`.
- Has every valid tape a rank? Yes, if there is a normal measure; otherwise not known.
- Does the comparison of ranks answer for all pairs of tapes of the two largest classes, `OrdC` and `OrdA`?
- Some valid tapes with four rows are known to be outside all these classes, for example `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3`. Has this one a rank, and which?

The list with exact statements is section 7 of the exposition. For the theorems of the library by subject, go on with [`README.md`](README.md).
