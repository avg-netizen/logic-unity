# definitions-3: computing with names in plain statements, and a page for readers

## 1. Corrections to apply later (audit 18)

Not applied here, because the lane `recheck` is reading the compiled files. Both are docstrings; no definition or statement changes.

- `RoadCrossRootPlainMain.lean`, line 9: "the six rules and the calls" should read "the five rules and the calls".
- `RoadCrossRootPlainMainTrees.lean`, lines 153-155, docstring of `Word.cutData`: the last sentence "(After an `mk` only the same cut can be used again.)" should read "(A cut that an `mk` has used can
  be used again in the word formed by this `mk`, and in words formed from it by `cat` with a word to the right or by `cap`; not if that word stands to the right in a `cat`.)"

The same correction is made in `EXPOSITION.md`, B.4. Checked by reading: `Word.cutData` and `Word.newStarts` have the clauses of `Wd.dS` and `Wd.dep`; the examples of audit 18 are in `audit-18/scratch/VacPlain.lean`.

## 2. What was made

- `RoadCrossRootPlainArith.lean`: statements only. They depend on 151 definitions of the namespace `Plain` and on no other definition of the project *[computation, `scratch/Deps.lean`]*.
- Proofs: `…PlainArithNames`, `…Seq`, `…Term`, `…Cover`, all together `arithResults : ArithResults` in `…PlainArithProof` [Lean; axioms propext, Classical.choice, Quot.sound].
- `lanes/main/cross-root/START-HERE.md`: a page for a first hour. All its commands were run as printed, from a shell with an empty environment, except that the build log went to another folder.

## 3. The statements [Lean]

| Statement | Content |
|---|---|
| `NamesDecided`, `NamesCompared`, `NamesCanonical` | total computable functions: is it a name; order of two names; one name for each ordinal |
| `ArithKnown` | total computable functions on names for x + y, x·n, x·ω, x − y, ω^(log x), and zero / successor / limit |
| `HeightClosed` | the ordinals below H are closed under sum, product, power |
| `TapesClosed` | partial recursive sum, product, power on tapes of `OrdW`; they halt on all pairs of `OrdW`, and on no others |
| `SeqOne`, `SeqKnown`, `Bachmann` | x[n] is defined by the ordinal alone, for every x < H; strictly increasing with supremum x; computable on names; Bachmann's property |
| `SeqFormulas` | ω^(e+1), ω^ω, ε₀, ε_x for limits x < ω^ω, ε_(ω^ω), and ω^e·q + y |
| `SeqRows`, `HardyRows` | the bounds 2^(n+1)+2 and 2^(n+1)+1 on the number of rows, each the largest possible |
| `HardyKnown` | h_x is a function for x < H, strictly increasing, computed by a program from a name |
| `CoveringDecided` | a partial recursive test for `Covered`; it halts on all pairs of `OrdW`, and on no others |
| `NarrowKnown` | `covW`: contained in the covering, not equal to it (ε₀, C), reflexive, transitive, both ways exactly for equal ranks, a well-quasi-order |
| `RanksOfClass` | the ranks of the recursive class are the ε_c with c as in `Sums.Index` and `Attained` |

New beside the translation are only small things: product and power on the terms of `OrdW` as functions that are proved computable (`mulT`, `opowT`; the same recursions as in `BasesArith`), computability of the embedding `Tm.ll`, and total
functions in place of searches with a budget. No new rank of a tape was found.

## 4. Points to know

- The programs are searches without a bound. An input that is no name gets some answer, about which nothing is said.
- For product and power there is no program on names, only on tapes of `OrdW`.
- `SeqFormulas` was at first weaker than its comment, because Lean read the exponent e as a natural number; it now has the type of ordinals. The other statements were read again for this mistake.
- `Attained` leaves out the condition on the numbers n of the library's `Printable`; it follows from `Sums.Index` (`pure_iff`).

## 5. Not covered

`covP`; the fast-growing and slow-growing functions; runs of a tape; the numbers c(x,k) of names; the split into parts and the natural sum; the part of section 5 on one root; section 6; the joint class as a whole.
START-HERE.md does not try a build from nothing, or on another machine: the build needs `../inverse`, which is not in this repository.
