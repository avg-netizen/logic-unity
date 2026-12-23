# The test for `OrdA` and the comparisons are computable

Continues `computable/NOTE.md` (commit 8846d94) and settles its two missing points. New modules: `RoadCrossRootMainCompWide` (the theorems to read), over `RoadCrossRootMainCompWide{Type,Plain,Prog}`. Namespace `RoadCrossRoot.Comp`. `Computable`, `Partrec`, `ComputablePred` are those of mathlib. The theorems on ranks are the old ones of `WqoYall`, `WqoXcls`, `OpsMeet`; new is only that the programs are computable.

## Result [Lean]

| Statement | Theorem |
|---|---|
| The leaf tests of `OrdA`, `OrdW`, `OrdP` are `Computable` | `leafA_computable`, `leafW_computable`, `leafP_computable` |
| One partial recursive test for `OrdA`: it halts on every valid tape with a rank, and an answer is right on every tape | `ordA_test` |
| The search `run (askB Wide.leafA)` is such a test; it says yes at `Wide.newA` (24 rows, in neither of `OrdC`, `OrdW`) and no at `Count.loose` (5 rows) | `ordA_answers` |
| The same for `OrdW` and `OrdP` | `ordW_test`, `ordP_test` |
| Total computable tests, on every list of rows, for wide blocks and for the blocks of `OrdC` and `OrdA`; the exponent of a wide block | `wide_computable`, `leafC_computable`, `blkC_computable`, `blkA_computable`, `exponent_computable` |
| `cmpC A`, `cmpJ A` are `Computable` in budget and both tapes, for every computable table `A` | `cmpC_computable`, `cmpJ_computable` |
| **One partial recursive comparison of ranks**: it halts on `(P,Q)` exactly if `Comparable P Q`; for every answer `o` both tapes have ranks `x`, `y`, and `o` is their order | `compare_ranks` |
| Known pairs in the domain: two tapes of `OrdW`; two of `NamedC tabS`, so two of `OrdK`; a tape of `OrdP` and one of `NamedC tabS` with a rank of `OrdZ` between them | `compare_pairs` |
| Every two ordinals below H are the ranks of a pair in the domain | `compare_full` |

`Comparable P Q`: both in `OrdW`, or both with names (`HasN tabS`), or `MidT` one way or the other (one tape is in `OrdP`, the other has a name, and a tape with both has its rank between them). It is `cmpJ_iff` and `cmpC_iff` together, shortened because `HasT` is `OrdP` (`hasT_iff_ordP`) and `OrdP` is contained in `OrdW`.

## Limits

- `Computable`, not `Primrec`; no bound on time or budget.
- The comparison is not shown to answer on all pairs of `OrdC` or `OrdA`. That is `Open.CompareC` and `Open.CompareA`, both open as before; nothing here bears on them.
- `Comparable` is described by classes and names. It is not claimed to be decidable.
- The test for `OrdA` halts on valid tapes with a rank. On other valid tapes it may run forever (`Open.SearchEnds`). At `Count.loose` it says no; whether this tape has a rank is not said. **Corrected (note `reached-class`)**: there are valid tapes with a rank outside `OrdA`, `Count.farQ` with 13 rows (`farQ_spec`) and one with 7 rows (`sevenT_spec`), so the answer no occurs on ranked tapes too. The first version of this note said that I knew none; `Count.call_out` was already there. For `OrdW` and `OrdP` both answers occur there: `Wide.newA` is ranked and outside both (`OrdP` is contained in `OrdW`).
- The encodings of `Ordering`, `Wide.At`, `Wide.Tm`, `Wide.It`, `Co`, `St` are made here or in `MainComp*`. Only `compare_ranks`, `cmpC_computable`, `cmpJ_computable` (`Ordering`, three values) and `exponent_computable` (`Wide.Tm`) mention one of them in the statement.

## Programs without a direct proof, and their equal forms

No program had to be changed in its values. Three things cannot be followed as they are defined:

- **Tables of delayed values** (`Thunk`) in the reader `rdF`. For words the table is equal to the plain recursion `wdF` (`wdT_eq`). For blocks `rdF_plain : rdF U = rdP U`, where `rdP` is the reader `blF` without the table. The tables in the fast forms of `leafK` and `leafCB` drop out by the known equations `leafKR_eq`, `leafBF_eq`, `valWF_eq`.
- **Terms whose letters carry proofs**: `Te Ix` and `Te NA`. The programs are written again with values in `Wide.Tm`: `expM` for `expP`, `valG` for both `valP` and `valW`, with the leaves `lfP`, `lfW`. The equations `expM_eq`, `valP_eq`, `valW_eq` say that they are the images under `Wide.ofT` and `Wide.back`. The proofs use that a normal term is determined by its value (`Tm.inj`), so the operations need no induction. No types `Te Ix`, `Te NA` have to be encoded.
- `rdW` takes a proof out of its own answer; the image under `back` does not need it.

The results are `leafA_plain`, `leafWB_plain`, `cmpC_plain`, `cmpJ_plain`.

## Repeat

`scratch/wtype.py` writes `Type`; `scratch/wblock.py` writes the block `w1.lean`; `drive.sh ROOTS…` and `auto.sh Auto1` run the harness of `computable` (one statement for each definition below the roots: 119 statements, 0 failures); `emit.py` writes `Prog`. Build: `scratch/build-summary.log`. Axioms of 25 theorems, `scratch/AxWide.lean`: propext, Classical.choice, Quot.sound only.

## Sentences for shared files (not edited here)

- `README.md` / `EXPOSITION.md`, where the computable programs are listed: "One partial recursive function tests membership in `OrdA`; it halts on every valid tape with a rank, and its answer is never wrong (`Comp.ordA_test`). Another compares two ranks: it halts on all pairs of tapes of `OrdW` and on all pairs of tapes with names, so on all pairs of `OrdK`, and every answer is right (`Comp.compare_ranks`, `Comp.compare_pairs`)."
- `RoadCrossRootMainMore` or `RoadCrossRootMainOrder`: `Comp.ordA_test`, `Comp.compare_ranks`.
- `ROADMAP.md`, CROSS-ROOT row, where it lists the partial recursive tests for `OrdK` and `OrdC` (`ordK_test`, `ordC_test`): add `OrdA` (`ordA_test`), and "ranks are compared by one partial recursive function whose exact domain is described (`compare_ranks`)". `computable/NOTE.md`, "Not done": the first two items are done here.
