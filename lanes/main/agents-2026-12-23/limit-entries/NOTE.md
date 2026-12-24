# Entries of limit tapes: one ε-jump as an operation

24 December 2026, agent A (Opus 5.6). Claim `*limit-entries*`, part of blocked row 1. I was not stopped by a safeguard. The work ends here at the coordinator's request, because another part of row 1 was stopped.

## What is missing

* **Not proved: that a call leads out of `OrdE`.** There is a candidate (section 4). Programs say it is outside; the Lean file for it is a draft (`scratch/DraftOut.lean`): each of its four builds was stopped at the memory limit of 6 GB, so none of it counts.
* **Not treated:** calls of tapes that end with a product or a power, and calls of leaves other than the examples here. So there is no theorem "all calls of `OrdE` stay inside except these".
* **Names only on a part.** Of the wide blocks only `coreU` has a name by this program. `NamesC`, `NamesA`, `MainQuestion` stay open.
* New are tapes, not ranks. My class `OrdJ` is smaller than C's `OrdE`. `twiceT` and `lapT` need closing rows that `OrdJ` does not have; that they are outside it was not checked.
* No second reader yet.

S is the stem. *One ε-jump* after a block U is `Product.advance U`: two more rows, the self-power and its closing row.

## 1. What `farQ` looks like [Lean: `RoadCrossRootLimitEntries`]

`farQ` = S, `coreU`, and two ε-jumps. `coreU` is a wide block of rank C, so it is in the class. What the class lacks is the ε-jump after such a block. `farP` is `coreU` with one ε-jump and a closing row; its call m has 2^(m+1) ε-jumps (`farP_shape`). `eightT` is `cubeU` with one ε-jump.

## 2. One operation, with the rank

* For every nonempty block U, not only wide ones: call m of the tape "U, ε-jump, closing row" is U with 2^(m+1) ε-jumps (`close_calls`).
* One ε-jump leads from rank x to the first epsilon number above x (`jump_least`); every nonempty block has rank at least ω (`omega_le`). So the rank of each entry is known (`entry_block`, `entry_eps`). This is more general than `farQ_block`.
* It covers closing rows after one ε-jump. For other words the operation is C's (`Law.close`).

## 3. The class `OrdJ`: test and names

* `OrdJ` is `OrdB` with one ε-jump added. **The test still ends on every valid tape with a rank, and its answers are right** (`inJ_halts`, `inJ_yes`, `inJ_no`; as one partial recursive function: `ordJ_test`). The proof is the one for `OrdB`: a jump stands after a proper beginning of the tape.
* `farQ`, `farQ.take 11`, `eightT` are inside and not in `OrdB` (`far_in`). The four tapes of `out4` stay outside (`four_outJ`).
* **Names** [`RoadCrossRootLimitEntriesNames`]: let x be the rank of U. The program looks for a table entry of rank v with v ≤ x < next epsilon number above v; then both have the same next epsilon number, and the entry with one ε-jump has a name already (`end_eq`, `cl_end`). The condition at a jump is the old one: x is in the closure of the table.
* With the table from C on (`tabU`) and `coreU` as one more leaf, one partial recursive function names all calls of `farP`, `farQ`, `farQ.take 11` and `eightT`, and is never wrong (`far_named`, `namesH_right`). For other wide leaves: any computable program for their names can be put in (`namesH_of`).

## 4. Which calls stay inside [Lean: `RoadCrossRootLimitEntriesCalls`]

* `OrdJ` lies in `OrdE` (`OrdJ.toE`).
* If a block of `OrdE` ends with a self-power, a closing row after a word, or a second closing row, all calls of its tape are in `OrdE` (`last_calls`). A block that is inside by a step back over rule 5: the same, by definition (`back_call`).
* **Candidate for the next way out**: `insU`, a wide block with a longer step (`ins 0` over two blocks of rank C); its tape has 24 rows and is in `OrdW`. Its call 0, `insV`, has 25 rows, is valid and has a rank below H (`insT_spec`) [Lean]. Only the last row is replaced: the call takes place inside the inner block of rank C.
* That `insV` is outside [computation only]: the test for `OrdJ` answers no at budget 10; C's sorting program does not find it in `OrdE`; C's proved test for `OrdE` gave no answer up to budget 13; a search of mine with the steps of that test ends with no (`Cert.lean`: 8 blocks, 489 words). It is the first example among about ten tapes tried, not shown to be the smallest.

## 5. Whose results are used

Ours, with C's `RoadCrossRootOutsideFour`. The names module imports `RoadCrossRootEpsTabNames` for `tabU`; that file imports Gemini's `GeminiCrossRootNamesBridge`, whose theorems I do not use directly. The two Gemini files named by the coordinator (`EpsLevel`, `RowOrderMonotone`) were neither needed nor read.

## Checks

The three modules: official builds exit 0, `leanchecker` exit 0 on each, printed axioms propext, Classical.choice, Quot.sound. `scratch/` holds evaluations, which prove nothing.

## Texts, old and new

**`OPEN-TARGETS.md`, section 5, row `OrdE`**
Old: `it is known if the last epsilon number up to the given ordinal is below φ(ω,0) or at least C (`next_known`).`
New: `it is known if the last epsilon number up to the given ordinal is below φ(ω,0) or at least C (`next_known`). So `farQ` and all calls of `farP` have names by one program (`far_named`, `namesH_right`).`

**`cross-root/STATE.md`, line on tapes outside `OrdA`**
Old: `and calls lead out of `OrdA` (`call_out`, `farQ_spec`) [Lean].`
New: `and calls lead out of `OrdA` (`call_out`, `farQ_spec`); all calls of a block of `OrdE` that ends with a self-power or a closing row stay in `OrdE` (`last_calls`, no second reader yet), and whether some other call leads out of `OrdE` is open; a candidate with 24 rows: `insT_spec` [Lean].`

**`BLOCKED-OPUS56.md`, row `limit-entries`**
Old: `| 1 | A | ended by us at 16:16, since the trial `one-copy` was stopped and belongs to the same row; no stop of its own; what was finished by then stands in its note |` (stands in several rows; the one meant is the row with `limit-entries`)
New: the same, and at the end `; finished: the operation is one ε-jump; class `OrdJ` with a test (`ordJ_test`) and names that include `farQ` (`far_named`); open: whether a call leads out of `OrdE` |`
