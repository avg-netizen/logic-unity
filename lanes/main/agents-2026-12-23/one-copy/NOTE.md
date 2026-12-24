# CROSS-ROOT: the effect of one copy at a limit tape: stopped by a safeguard

24 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-one-copy`.

## Missing

* **The work was stopped by a safeguard** during point 3, after the tables below, when the results of N:names-orde and N:stand-ins had been read and the next test was being planned. It was not tried again.
* **Point 4 is not done**: no Lean file. The conjecture of section 3 is tested, not proved, and there is no program for the supremum on names.
* A test on limit tapes with 8 rows had begun and was ended; it was not evaluated. Its answers are the lines after line 3057 of `scratch/ranks.txt` (the last line may be cut).
* That the intermediate tapes (3, 5, 6, … copies) have ranks that do not decrease was not proved, and not tested by itself.
* About half of the tapes in the families have no rank in the table, because the tape tool places them in no class. Nothing is said about them.

Everything here is **computation**: ranks of limit tapes by the tape tool (`../tape-tool`), the way to the first limit tape by `scratch/rules.py`, which is not proved. S is (0,1,2)(0,1,2,3)(0,1,2,3,4)/2, of rank 1.

## 1. Does the rank of V D depend only on the rank of V? No

Tested: 5724 tapes over S with 4 to 7 rows, 3058 with a rank; D is the last one or two rows, V what stands before. D is "the same" if its own addresses are moved with it and its other entries are equal.

| | V | rank of V | D | rank of V D |
|---|---|---|---|---|
| smallest, 5 rows each | S (3,4,5) | 2 | (4,5,6) | 4 |
| | S (0,1,2,4,5) | 2 | (4,5,6) | 3 |
| with infinite rank, D a closing row | S (0,1,2,3,4,5)/3 | ω | (0,1,2,4,5,6)/3 | ω^ω |
| | S (0,1,2,4,5) (0,1,2,4,5,6)/3 | ω | (0,1,2,4,6,7)/3 | ω² |

**The ranks of all beginnings of V do not suffice either.** Both V have the ranks 1, 2, 3, ω for the beginnings from S on; D is (0,1,2,5,7,8)/3:

* S (0,1,2,4,5)(0,1,2,5,6)(0,1,2,4,6,7)/3, then D: rank ω^ω;
* S (0,1,2,4,5)(0,1,2,5,6)(0,1,2,5,6,7)/3, then D: rank ω².

## 2. When it did not fail

If the entries of D outside its own addresses are at most 3, so that D does not point at a row after S, there was no failure in the 159 cases with at least two V. All failures have a D with an entry ≥ 4 below its own addresses.

## 3. Along the copies of one limit tape

P = U D + row, x_k the rank of U followed by k copies of D. Tested: 694 limit tapes over S with a rank and at most 8 rows; for 598 of them x_0, x_1, x_2 are known.

* Within one tape there was no j, k with x_j = x_k and x_(j+1) ≠ x_(k+1) (k ≤ 3).
* For 190 of the 598 tapes all known x_k are equal. A valid limit tape can have rank 1, for example S (0,4,5)(0,5,6)(0,1,2,4,6,7)/3. So the entries need not increase strictly.

| known from P | lists that occur for two or more tapes | of these with different ranks of P |
|---|---|---|
| x_0 | 11 | 9 |
| x_0, x_1 | 55 | 10 |
| x_1 | 21 | 16 |
| **x_1, x_2** | 49 | **0** |
| x_0, x_1, x_2 | 59 | 0 |

**Conjecture, on the tapes of the table only:** the rank of P is a function of x_1 and x_2 alone. Entry 0 of P has two copies, so x_2 is the rank of entry 0. The test is weak: 49 lists, tapes with at most 8 rows. I do not claim it for larger tapes. If it holds with a program that finds the value from names of x_1 and x_2, that would give the step at the limit for these tapes; this is not proved.

## 4. Files

`scratch/`: `Dump.lean` (valid tapes), `norm.py`, `universe.py`, `ranks.py` (asks the tool), `table.py`, `pairs.py` and `classes2.py` (section 1 and 2), `seqs.py` and `seqs2.py` (section 3), `ranks.txt`. The counts above come from the first 3057 lines of `ranks.txt`.
