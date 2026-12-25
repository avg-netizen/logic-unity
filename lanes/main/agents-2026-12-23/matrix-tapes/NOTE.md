# Bashicu matrices and valid tapes; the outside iBLP operation

25 December 2026 · Claude (Opus 5.6), lane C · order `matrix-tapes`. Programs and short hand arguments; nothing in Lean, no second reader. No safeguard stopped this work.

**Result.**
- **Two rows: a map f was found that passes all tests of order, but there is no proof.** Expansions go to calls only with other rows standing in between; column by column, without them, it is impossible (section 3).
- **No new lower bound for R comes from two rows.** Their type is at most C = rank(p_BO) already [N:patterns-matrices section 4 by hand; A-R1819 in Lean], and H > C is known.
- **Three rows: nothing.** No tape for (0,0,0)(1,1,1) was found.
- **iBLP: Qi's copying is a truncation of the outside copying.** That bounds tapes from above, the wrong side for this order. I stopped there (section 5).

## 1. Missing, and weak points

1. No proof that f is increasing or that "represents" (section 3) passes from every tape to its calls. In the chains 43 of 2572 steps were not found within 20 s; I do not know whether these are limits of the search or real failures.
2. The definition of "represents" was widened twice while testing (rows made by a completion may stand for the tail of a node; an opener may stand for the column it hangs on). The control in section 3 was run after that.
3. Images of matrices whose second row reaches 2 lie above C, so f is far from exact. That these tapes have ranks is known to me only under a normal measure; `tape.sh` puts them in none of its classes.
4. The search for three rows was short (1.5 s a row) and weak evidence.

## 2. What A-R796 and A-R804 tried

Neither tried a map from matrices to tapes. A-R796 is a review of a literature memo; it corrects the reading of Hunter's paper and parks "read Hunter's proof against our copy rules". A-R804 does that: tapes below `Floor.F` get ordinals with stability relations α <ₘ β for m ≤ 2, as in Hunter's well-ordering proof, so that every call gets smaller ordinals. That is a rank proof from above, for tapes. All cases were right except one: a cap whose copied interval has a second entry under the same link. A rule that depends only on width and step worked below the floor and failed first on copied eight-entry rows below the two-pair tape. The route was parked when A-R800 proved the rank of p_BO in another way.

## 3. Two rows

Matrices are standard, BM4 as in N:patterns-matrices; images begin with the stem S.

**One row is exact.** Column i with parent j goes to the row (0,1,2,j′,k,k+1)/3, where j′ is the row of j (3 for a root). Then the image of A[2^m − 1] is call m of the image of A, letter by letter [403 calls, all sequences with at most 7 columns, m ≤ 2].

**Where copies hang [hand; also all 1374 last rows with i ≤ 9].** Let t be the last row, l its step, and [a, b) the copied rows. An old name x < a in t goes to the entry l places later. If t has 2l or 2l+1 entries, this is ≥ b; if it has 2l+2, the first entry goes to a and the others to ≥ b. So a copy hangs at a or behind the copied rows, **never strictly inside**. In (0,0)(1,1)(2,1)[1] = (0,0)(1,1)(2,0)(3,1) the copy of columns 0, 1 hangs at column 1, inside them. So already here one call cannot give the expansion with each column as a block of rows; this is the smallest such matrix.

**Candidates that fail.** "≥" is certain: the tapes agree after rules 2 and 5, or the right one is reached by calls from the left one.

| candidate for a column with label (second entry) 1 | smallest A < B in the wrong order |
|---|---|
| always a new opener and a pointer to it | (0,0)(1,1)(1,1) < (0,0)(1,1)(2,1), same tape |
| below another label 1: a root of its level | (0,0)(1,1)(2,0) < (0,0)(1,1)(2,1) |
| below another label 1: a node pointing to the parent | (0,0)(1,1)(2,0) < (0,0)(1,1)(2,1), same rank |
| the same with label-0 columns pointing to the first row of the parent | (0,0)(1,1)(2,1)(3,0) < (0,0)(1,1)(2,1)(3,1), same rank |
| a new level for each depth | (0,0)(1,1)(2,1) < (0,0)(1,1)(2,2), same tape |
| node and root; the level is shared only with the parent itself | (0,0)(1,1)(2,2)(1,1) < (0,0)(1,1)(2,2)(3,1), same tape |

**The map f that is left** (`rep.py`, `build`). D is the row-0 parent, R the row-1 parent, k the next row number.
- Label 0: the row (0,1,2,j,k,k+1)/3, j the first row of D (3 for a root).
- Label v > 0, no column of label v on the row-0 path from D up to R: an opener (x,y,k,k+1) and a root (x,y,k,k+1,k+2), where y is the first row of R and x its pointer (if R opened a level: y its root row, x its opener).
- Otherwise: a node (x,y,z,j,k,k+1)/3 and a root (x,y,z,k+1,k+2) in the level (x,y,z) of the nearest such column. j is the root row of D if D opened a level, else the first row of D.

Examples: (0,0)(1,1) ↦ S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7), and for (0,0)(1,1)(2,1) add (3,4,5,6,7,8)/3 (3,4,5,8,9).

**Tests.** T *represents* A if the columns of A are found in order among the rows of T, with pointers to rows of the parent, the last column at the last row, other rows allowed between.

| test | result |
|---|---|
| order, all 1540 pairs with at most 4 columns | no certain counterexample; this does not show that the order is right |
| below f(A) a tape represents A[n]; at most 4 columns, n = 1, 2 | 94 of 96 found, all with second row ≤ 1; not found (0,0)(1,1)(2,2)(2,2) and (0,0)(1,1)(2,2)(3,2), each for n = 2 |
| 5 columns, second row ≤ 1, n = 1 | 106 of 109 |
| chains A, A[n₁], A[n₁][n₂], …, each below the tape found before | 2529 of 2572 steps |
| control: a tape below f(A) that represents some B ≥ A; 14 matrices, 5 to 21,038 tapes each | none |

If each tape that represents A had below it, for every n, one that represents A[n], then by induction rank(T) ≥ the place of A for every ranked T that represents A. This is the statement to prove; it needs no comparison of tapes.

**Size.** The tape S (0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3 of rank C is reached from f((0,0)(1,1)(2,2)), and f((0,0)(1,1)(2,1)) is reached from it. So f passes C already at (0,0)(1,1)(2,2).

## 4. Three rows

The order asked for a proof with two rows first, which is missing, so this is only a probe. A tape for (0,0,0)(1,1,1) needs below it images of (0,0)(1,1)…(k,k) for all k. I tried one more row after f((0,0)(1,1)) (76 rows) and after f((0,0)(1,1)(2,2)) (247 rows): none led below itself to a k above 2. The only row that raised k at all is (0,1,2,4,5,6,7,8)/4 after the first one: from k = 1 to 2.

## 5. The outside iBLP operation

Definitions: Qi's text (`sources/qi-repo-definitions-of-iblp.txt`) and `IBLP030.lean`, section Raw (hzyhhzy, laver-table-results, N:outside-z2 section 5b), read and written anew in `iblp.py`. On 60 random paths below D my program gives the same diagrams as their Lean code, points, steps and marks. Read a tape row s/l as the diagram row with step l and the points of s without the last one.

- **D = I[0][3][0] is the valid tape** S (2,3,4,5)(2,3,4,5,6)(4,5,6,7).
- **Copying is truncated.** Both rename in the same way; iBLP copies all rows from a to the end, Qi only the rows a, …, b−1. All 3030 rows appended to form tapes with 3 to 5 rows: in all 1982 cases where both copies exist, Qi's is the beginning of the other; they are equal exactly for step 1 (806). In 74 cases only Qi's exists. (Qi says the same in `qi-repo-blp-notes.md`.)
- **Completion** of rows of odd length agrees (864 of 864). iBLP also completes short rows, Qi does not; and it has marks.
- **Calls are followed.** Starting from D, each Qi call was matched by calls of the diagram cut to the same length, points and steps equal, until iBLP completes a short row: first seen after 63 calls from D, 33 from Qi's p_start, 4 from p_init; never from p_BO or the tape of rank C in these runs. All differences found on these runs were of this kind. From arbitrary tapes with 5 rows there are others: the iBLP copy may not exist (section 5, second item).

**What this would give, and why I stopped.** If the short rows can be handled, every call below D goes to the beginning of a smaller diagram, and `iblp030` would give ranks for all tapes below this one without a large cardinal, and a bound for them. That is the upper side and next to the shelved block (ranks in ZFC, weaker hypotheses). For the lower side it gives nothing: Qi's operation copies less. The order type "Z₃" was not used.

## 6. Next

1. The induction statement of section 3 for matrices with second row ≤ 1, by hand. There no completion occurs, and the rows have only four shapes. It gives no new bound for R; its use would be as the pattern for three rows.
2. For the user: whether the comparison with `iblp030` may be followed on the upper side (section 5).

Programs: `scratch/README.txt`.
