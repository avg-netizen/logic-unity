# CROSS-ROOT: beginnings that keep a tape outside the classes (23 December 2026)

Module `RoadCrossRootOpsCountStay` (new; nothing else changed), namespace `Calc.Gen.Count`. [Lean] unless marked. Membership only: **nothing is said on ranks of outside tapes, and CROSS-ROOT stays open.**

## 1. The answer
**No tape whose first four rows are one of the four of `out4` is in `OrdA`**, nor in `OrdZ`, `OrdP`, `OrdK`, `OrdC`, `OrdW`. No hypothesis on the longer tape. There is no counterexample.
- `four_stay : H ∈ out4 → H <+: P → ¬ OrdA P`. Written out: `begin_134`, `begin_0134`, `begin_234`, `begin_1234`, for every list of rows after the four.
- `outFour P := decide (P.take 4 ∈ out4)`, **`outFour_out : outFour P = true → ¬ OrdA P`**: one look at four rows.

## 2. The general theorem
**`stays_out : stays k n H = true → H <+: P → ¬ OrdA P`**, for every `H`; `stays_take` for the first `m` rows of `P`. `stays k n H` is a program on `H` alone. It asks:
1. `H` is valid, has at least three rows, and the search to depth `k` ends with "not in `OrdA`";
2. `H` is stable: no completion changes one of its rows;
3. `H` is not the stem followed by linked rows only;
4. at each cut where `H` reads as an isolated sum `inflate U D`: `U` is outside, or `base ++ D` passes the test (`n` bounds this recursion).

What each clause of `OrdA` does with a beginning, which is the induction:
- Leaves (`leaf_kind`): each is clear, or in a chain cone, or `stem ++ U` with linked `U`. Beginnings of the first two kinds are in `OrdA` again, since the tape reaches them by calls (`OrdA.begin`); for the third kind see 3.
- Unary calls (`kept`): they keep the first rows `H` of a longer tape, by 2. If the tape is `H` itself, it is not in the class by 1.
- Sums: the cut lies behind `H` (then the left part begins with `H`), or in it, see 4. If the left part is the base, the right part is the tape itself. ω-pointers: the body begins with `H`, or the tape is `H`.
- **The invariant** is therefore "begins with `H`", for all `H` that pass the test at once. No limit call is followed, so the open question on limit clauses (entry 14 of the blocked list) is not touched.

The test is sufficient. It is not claimed that it is necessary.

## 3. What is different at five rows
**`loose_spec`**: `loose`, third to fifth row `(0,2,3,4) (0,1,2,3,4,5)/3 (0,1,3,5,6)/2`, is valid and outside `OrdA`, and conditions 1, 3, 4 hold, but it is not stable. With the row `(1,2,3,5,6,7)/3` added the tape is in `OrdZ`.
In one sentence: its last row is not completed, and a call of a longer tape completes it, so the target no longer begins with `loose`.

[computation] The 69 covered tapes with six rows over an outside beginning have only three beginnings (19, 20 and 30 tapes), all three not stable: `loose`, the same with `(0,1,4,5,6)/2` as fifth row, and `(0,2,3,4) (0,1,3,4,5)/2 (2,3,5,6)`, where the fourth row is the one not completed.

## 4. What this settles in the census [the theorem, applied by a computation]
- Of the 405 outside tapes with five rows 312 pass the test (search depth 12). 79 are not stable; for the other 14 the search did not finish at that depth. Every stable one with a finished search passes.
- So 12 tapes with five rows and 4876 with six that were "not known" are outside `OrdA`. New counts, covered / outside / not known: 2996 / 417 / 619 of 4032, and 198732 / 49575 / 70221 of 318528. No covered tape of the census begins with a tape that passes, as it must be.

## Not covered
- Beginnings that are not stable (some have covered longer tapes, for most none was found), and beginnings `stem ++ U` with linked `U`: there block leaves can begin so, and the argument needs their beginnings in the class, which is not known.
- The eight open tapes with four rows and their extensions: not looked at.

Checks: `scratch/build-summary.log` (53 constants, at most `propext`, `Classical.choice`, `Quot.sound`). `scratch/Pass.lean` runs the test on `out5.in`, answers in `pass5.txt`.

**Added later (note `outside-2`):** the unstable beginnings are treated there: after a call a longer tape begins with `H` or with its completed form, and a test on both keeps it outside. It settles 915 more tapes with six rows; the counts of section 4 are the state before it.
