# Second reading: a program names the ranks on `OrdK`

24 December 2026 · Claude (Opus 5.6), subagent, reader · claim `2026-12-24-1407-claude-opus56-read-names`. No safeguard stopped this work.

Read: `names_named`, `names_ordK`, `names_right` (`RoadCrossRootMainComp`), `named_known` (`…MainOpen`), `nameCl`, `NamedC`, `tabS` (`…OpsNames`), `ordK_ranks` (`…OpsCone`), and the definitions under them.
**Not mine:** these were written by three other Claude sessions (commits 8846d94, ca5bf5c, cb5b239). To know: I later built the larger tables `tabU`, `tabV`, `tabW` on these definitions, and the draft of OPEN-TARGETS is mine. The readers and the authors are the same model.

## Errors and what is missing

**No error in Lean.** In the texts:

1. **`cross-root/README.md`: "Not done: the test for `OrdA`" is out of date.** It is done: `ordA_test` in `RoadCrossRootMainCompWide`.
2. **`EXPOSITION.md`, section 7: "For the named tapes" is not explained there or elsewhere on the page.** It means the class `NamedC tabS`. A reader may take it for "all tapes whose rank has a name", and that is the open question itself.
3. **`EXPOSITION.md`, appendix A: `NamesKnown` is given with `names_ordK`.** `NamesKnown` says more: the program never gives a wrong name, on any tape. In the library that part is `names_right`.
4. **`names_named` alone says nothing about tapes outside the class.** `names_right` does. Only the README lists it, by name and without its meaning, although it is the more useful statement.

START-HERE, ROADMAP, ROADMAP-DETAILS and STATE say what is proved.

## 1. The definitions

- **Name** (`CutAddr`): a number n and a list of steps, each `call i` or `cut k`. It names the rank of the tape to which the steps lead from T_n (`denotesE`). The program gets the tape as a list of rows with their steps, and nothing else; it returns such a pair.
- **`Names K`**: there is one partial function f with `Partrec f` such that for every tape P in K that is valid and has a rank x < H, f halts on P with a name of x.
- **"Computable"**: `Partrec` of mathlib, for the usual coding of lists, pairs and numbers. The function with a budget, `nameCl tabS`, is `Computable`; the program tries the budgets 0, 1, 2, … and returns the first answer. No bound on the budget or on the time is proved, and no claim of primitive recursion.
- **`JointInput K`**: the smallest class that contains the recognized tapes, the tapes reached by calls from the chain, the pure tapes, the tapes over assembled blocks and the valid tapes in K, and is closed under isolated sums, ω-pointers, and going back over a call by rule 2, 3 or 5.
- **`OrdK`** is `JointInput WideK`. `WideK`: trees, clear tapes, and the terms that `gapT` reads (the "further blocks" of the exposition).
- **`NamedC tabS`** is `JointInput (WideN tabS)`. `WideN` adds products, powers and self-powers of blocks, where the ranks of the parts lie in the closure of the table `tabS` under + and ω^x.
- **Hypotheses.** On the class all three are met by themselves: every tape in it is valid and has a rank below H (`no_hyp`). So the theorem holds there without a condition.

**Outside the class.** `names_named` is silent. `nameCl_sound` and `names_right` say: whenever the program halts, on any tape, the tape is valid and the name is right. So:

| Tape | The program |
|---|---|
| in `NamedC tabS` | halts, with a right name |
| not valid, or without a rank, or with a rank from H on | runs for ever (`silent`) |
| valid, rank below H, outside the class | runs for ever, or halts with a right name. For one tape with 19 rows in `OrdC` it runs for ever (`silent_in`, from Gemini's `badC_not_hasN`, second reader N:check-compare-gap); the rank of this tape is also the rank of a tape in `OrdK` |

The program halts exactly on `HasN tabS`; this is a definition in other words, not a description of the tapes. I found no theorem on whether `HasN tabS` is larger than `NamedC tabS`, and did not look for a proof.

## 2. The inclusion, and `ordK_ranks`

- `OrdK.named`: `OrdK` lies in `NamedC A` for every table A, since `WideK` is one half of `WideN`. The inclusion is proper: `newT` is in `NamedC tabS` and not in `OrdK` (`newT_spec`).
- `ordK_ranks`: x is the rank of a tape in `OrdK` if and only if x < H. No hypothesis.
- The direction "every x < H" rests on `named_iff` alone: x has a name, and the tape at its end is reached by calls from the chain (a cut can be replaced by calls). Such tapes are in `OrdK` by definition. So the tapes reached from the chain have all these ranks already (`from_chain`); trees and further blocks add tapes, not ranks. It is an existence statement: the ordinal is not an input of a program.
- The program is therefore not a way to all tapes: every ordinal below H is a rank in `OrdK`, but a tape outside may have such a rank and get no answer.

## 3. The theorem in other words [Lean, `scratch/Own.lean`]

`mine`, derived from `nameCl_computable`, `named_known`, `nameCl_sound`, `named_iff`:

> The program is partial recursive. It halts on every tape in `NamedC tabS`. If it halts on any tape P with the answer i, then P is valid, and the steps of i lead from some T_n to a tape Q that has the same rank as P, and this rank is below H.

`back` derives `names_named` from it again. Axioms of all of these: `propext`, `Classical.choice`, `Quot.sound`.

**Evaluated** [computation, `scratch/Ev2.lean`, `Ev3.lean`; S is the stem]. The budgets were tried from 0 up to the limit given; "rank" is what `tape-tool/tape.sh` prints or the table in section 1 of the exposition gives, both for the input and for the tape named.

| Tape | First budget | Name | Tape named | Rank of both |
|---|---|---|---|---|
| `(0,1,2)(0,1,2,3)(2,3,4)` | 18 | T_0, cut 2 | `(0,1,2)(0,1,2,3)` | 0 |
| `S (0,1,2,4,5)(3,5,6)` | 3 | T_0, cut 4, call 1 | `S (0,1,2,4,5)(0,1,2,5,6)(0,1,2,6,7)` | 4 |
| `S (2,3,4,5)` | 3 | T_0, cut 5 | `S (0,1,2,3,4,5)/3 (3,4,5,6)` | ω^ω |
| `S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3` | 1 | T_0, cut 6 | `S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)` | ε₀ |

No answer below the limit: `S (0,1,2,4,5)(2,3,4,5,6)` (rank ε₀, in `OrdZ`; budgets 0 to 5), so a larger budget is needed there; the invalid tape `(0,1,2)(0,1,2,3)(0,1,2,3,5)` (budgets 0 to 3; by `silent` there is never one); and `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3`, outside `OrdA` (budgets 0 to 3; what happens later is not known to me).

## 4. The pages, old and new

Each old passage occurs once in its file.

**`cross-root/EXPOSITION.md`, section 7**
- Old: "For the named tapes, among them all tapes of `OrdK`, there is such a program [`names_named`, `names_ordK`]."
- New: "There is such a program for all tapes of `OrdK`, and for a larger class `NamedC tabS` that also has certain products and powers [`names_named`, `names_ordK`, second reader N:read-names]. On any tape at all, if this program halts, the name is right [`names_right`]; on some tapes of `OrdC` it does not halt."

**`cross-root/EXPOSITION.md`, appendix A, table**
- Old: "| A program names the ranks of `OrdK` (4) | `NamesKnown` | [`names_ordK`] |"
- New: "| A program names the ranks of `OrdK`, and is never wrong on any tape (4) | `NamesKnown` | [`names_ordK`, `names_right`] |"

**`cross-root/EXPOSITION.md`, section 4**: "In `OrdK` and `OrdC` the ranks are exactly the ordinals below H [`ordK_ranks`, `ordC_ranks`]." is right. No change; `ordK_ranks` now has a second reader.

**`cross-root/README.md`**
- Old: "Not done: the test for `OrdA` | |"
- New: "The tests for `OrdW` and `OrdA`: `MainCompWide` (`ordW_test`, `ordA_test`) | |"

**`ROADMAP.md`, row CROSS-ROOT**
- Old: "Solved on the class `NamedC tabS`, which contains `OrdK` (`names_named`) [Lean]."
- New: "Solved on the class `NamedC tabS`, which contains `OrdK` (`names_named`) [Lean, second reader N:read-names]."

**`ROADMAP-DETAILS.md`, CROSS-ROOT**
- Old: "Solved for the tapes of the class `NamedC tabS`, which contains `OrdK` (`names_named`, `names_ordK`)."
- New: "Solved for the tapes of the class `NamedC tabS`, which contains `OrdK` (`names_named`, `names_ordK`, second reader N:read-names); this program gives no wrong name on any tape (`names_right`)."

**`cross-root/START-HERE.md`**: its two sentences ("Is there a program that finds the rank …? This is open." and "finite names, with a program that compares them, for all ordinals below an ordinal H") are right. No change.

**`OPEN-TARGETS.md`** (my draft, changed there): section 5, the row on `NamedC tabS` and the sentence on `ordK_ranks` now name this reading; section 4, half a sentence on N:closure-e-transfer.

## Limits

Read line by line: `Names`, `NamesBy`, `JointInput`, `WideK`, `OrdK`, `WideN`, `NamedC`, `nameJ`, `nameCl`, `denotesE`, `cstep`, and the proofs of `named_known`, `clauseC_sound`, `clauseC_settles`, `nameCl_sound`, `nameCl_halts`, `OrdC.low`, `ordK_ranks`. Not read: the proofs of `nameJ_halts` and `low_leaves`; the proof of `named_iff`; the readers for trees, clear tapes and further blocks; the three parts of the table `tabS`; and the generated files `MainComp{Tab,Syn,Read,Name,Search}`, which prove `Computable`. For these I rely on Lean: the statements used are about the same `nameCl tabS` and the same class. That "valid" and "rank" are the notions of the exposition was not part of this reading.

## Files and checks

`scratch/Own.lean` (exit 0), `Ev2.lean`, `Ev3.lean` (exit 0), `Ev1.lean` (first try, exit 0). `scratch/kernel.log`: `leanchecker` on `RoadCrossRootMainComp`, `…OpsNames`, `…OpsCone`, `…MainOpen`, exit 0, at most 4.9 GB. No module was changed.
