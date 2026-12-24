# audit-combined-16: second reading of any-base

24 December 2026, Claude (Opus 5.6), subagent. Read: `any-base/PROOF.md` (all, section 4 line by line), its base `unique-reading/PROOF.md`, sections 5 and 13 of `finite-paper/PROOF.md`, and `RoadWeakBaseBas{Row,Read,Ord}` (628 lines). Commit 51e349f. The reader is a session of the same model as the author.

## Result

**No error.** Section 4 (B.1 to B.3) is right, so the condition "no row (0,·,·,3,…)" is not needed on paper [hand, second reader]. The Lean statements say what the note says about them.

## Remarks, none changes a result

1. **B.1 over RCA₀.** The induction on p′ is written for "for all k there are l and p″ with …". In this form it is an induction for a Π⁰₂ statement, which RCA₀ does not give. The proof itself shows the repair: l ≤ k + (number of raises on the way), and p″ is the first operand of a move on the way or a move with a shortened word. So both are computed from p′ and the place n, and the induction is for a Δ⁰₁ statement. One sentence should be added; whoever puts B.1 into Lean needs it. B.2 and B.3 are inductions for Π⁰₁ statements as they stand.
2. **`Stp` asks for more places than `Segment`.** The conditions on the number of rows and on the first row are asked for all j in Lean, `Segment T` gives them only for j ≥ 5. This costs nothing: two steps that agree at the places j ≥ 4 print the same rows for every source and level [Lean, control file, `rows_agree`]. The note does not say this.
3. **`Tp` and `tLt` are classes** given by "there is a source"; "well-order" is "linear, and with KT(Σ) no sequence of the model descends". The note says so. By `tLt_prt` the order does not depend on the source chosen [control file, second example].

## What was checked

**Section 4.** B.1: a bad row (0,·,·,3,…) after row 0 can come only from the first |T| rows of a step T_k(slot) and is not its first row, because that one begins with 3; the prefixes w↾r are legal words, the empty one too. B.2: row s begins with 3; the beginning before s is shorter than s; the three cases against U.6 (i); the block w′ starts at row s and is a copied part, so |A| > s + |T|. B.3: the common tapes to which U.5 and U.6 are applied are shorter than N; in U.5 the copied part gives a row (0,·,·,3,…) at the place |A| without U.2; the places used are slots ≥ 9. The numbers of rows in section 3 (|T_l| = |T| + 6l, a move has at least |T_k| + 19 rows) and the bound for the parser are right.

**From `Segment T` to `Stp`.** `Segment T` (`BOPathIndexRules`, line 35) has two fields: for j > 4, T(j) = (3,4,j,j+1;1) followed by some rows; and T(j) with the entries ≥ c raised by d is T(j+d), for 4 < c ≤ j. With c = j = 5: T(j) is T(5) with entries ≥ 5 raised by j − 5. So the number of rows is constant and ≥ 1, the first row begins with 3, and T is `Stp.of B` at all places ≥ 5, B the code of T(5) (remark 2 for the others). The third condition of `Stp` does not follow from `Segment` and has to be read off T(5). For the families in section 7 of the paper it holds: the parts rel(V) send 3 to j, and the added rows (0,1,2,a,…) have a ≥ j. This step is still by hand.

**Lean statements.** `Stp`, `Gd`, `Tp`, `tLt`, `unique_reading`, `prt_iff`, `tp_lin`, `tp_wo`, `change`, `carry`, `order_any`. Axioms: propext, Classical.choice, Quot.sound (`scratch/Chk.lean`). `order_any` has no condition on the step, but then says nothing about which legal sources have a tape.

**Computation** (`scratch/bchk.py`, output `bchk.log`), new against the tests of the author: it tests the *statements* B.1 and B.2 (ii), not only their consequence. Six steps with bad rows (E's `bad0`; one that repeats itself after a bad row; one that imitates the four added rows; one with the rows of the seed after a bad row; one whose first row is (3;1); one with first entries 0 and the row (0,0,0,3)); tapes up to 500 rows. No failure; tapes up to 130 rows have exactly one reading. A test, no proof.

## Suggested texts

**ROADMAP.md**, old (once):
> `Bas.tp_wo`, `Bas.change`; no second reader, N:any-base]

new:
> `Bas.tp_wo`, `Bas.change`; second reader without an error, N:any-base, N:audit-combined-16]

**ROADMAP-DETAILS.md**, old (once each) and new:
> and the orders over any two such T are isomorphic [hand, no second reader].

> and the orders over any two such T are isomorphic [hand; second reader without an error, N:audit-combined-16].

> [Lean, `RoadWeakBaseBas*`, no second reader]

> [Lean, `RoadWeakBaseBas*`, statements read by a second reader]

**lanes/main/mixed/EXPOSITION.md**: in the paragraph "Every base", "no second reader" may go, and the † at `Bas.tp_lin`, `Bas.tp_wo`, `Bas.change`.
