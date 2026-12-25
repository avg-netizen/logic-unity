# walls3-matrices: the three-row matrices do not describe pure R₃ below its core

**Result.** The hypothesis is false, from two rows on. For N = 2 and N = 3 there is a pattern of order N whose value is
not that of any standard matrix with N rows [Lean]. WALLS3 (`HardWallConverseN 3`) stays open; the matrices neither
prove nor refute it. Stages 3 and 4 of the order have no basis in this form.

Notation: e(A) = largest value of a least covering of A; A[n] = expansion; σ(A) = supₙ e(A[n]); core = `coreBoundN N`.

## 1. The counterexample [Lean]

`RoadPatMatGap.lean`; axioms propext, Classical.choice, Quot.sound; proved for rows 1, …, N with every N ≥ 2.

- A = (0,0)(1,1)(1,0), standard: x ≤₂ y, x ≤₁ z. A[n] is n+1 times the block (0,0)(1,1).
- Q = (0,0)(1,0)(2,1)(1,0), not standard: a ≤₁ b ≤₂ c, a ≤₁ d.
- `gap_low`: every A[n] has a smaller value than Q. For a ≤₁ d copies the pair b, c below a as often as one likes.
- `gap_high`: Q has a smaller value than A. x ≤₂ y gives x′ < x with x′ ≤₁ x; then x ≤₁ z gives a pair x″ ≤₂ y″ between x′ and x.
  So x′, x″, y″, x cover Q, and x < y < z.
- `gap_val`: each standard matrix is below some A[n], or equal to A, or above A; so none has the value of Q
  (`gap_two`, `gap_three`; that A is standard is proved for N = 2, 3).

The Lean theorem speaks of `val` = e + 1 (an isolated point on top). For e itself the same proof works, since it gives
e(Q) + 1 ≤ y < z = e(A) [hand].

For three rows, (0,0,0)(1,0,0)(2,1,1)(1,0,0) lies in the same way between the A[n] and A = (0,0,0)(1,1,1)(1,0,0) [hand]:
so there are such values with ≤₃ too.

## 2. What was wrong before

`../patterns-matrices/NOTE.md`, section 6, reduced the upper bound to: *R has a value ≤ σ(A) in a covering with largest value e(A).*

1. In this form it fails already for one row, A = (0)(1)(2) [hand]: the e(A[n]) are hard walls, and the first column,
   being ≤₁ R, must lie above them all; so R lies above σ(A).
2. The form that the proof there needs is H′: *no hard wall in [σ(A), e(A)), for each standard A whose last column has a parent.*
   H′ is true for N = 1 as far as tested (625 patterns), and false for N = 2, 3 by section 1: values are hard walls.
3. So "the values are those of the standard matrices" is false for N = 2, 3. That `canonicalAnswer N` is at least their type
   (`type_std_le`) is not touched. Whether the two order types are equal is open. That κ₂ is exactly the ordinal of
   KPℓ₀, if the outside size for two rows holds, does not use the hypothesis.

## 3. The wall: what H′ would have given, and what is left [hand]

- **H′ for N implies `HardWallConverseN N`.** Let H < core be a hard wall and no value of a standard matrix. The chains are
  cofinal, so there is a least standard A with e(A) > H. If its last column has no parent, e(A) = e(A[0]) + 1 ≤ H, impossible.
  Else e(A[n]) < H for all n, so σ(A) ≤ H < e(A), against H′.
- H′ is not necessary: `HardWallConverseN 2` holds (in Lean), and H′ fails for N = 2.
- "Each code value is the value of a standard matrix" alone would not have been enough: it says nothing about hard walls that are no values.
- **What remains true:** each counterexample H to `HardWallConverseN 3` lies in exactly one gap [σ(A), e(A)), A standard with
  three rows, last column with a parent. The gaps contain code values too, so this places H and excludes nothing.

What the matrices add to the points where WALLS3 stopped:
- **A-R1448, A-R1470** (values = positive minima, hard walls = signed minima): the matrices give a cofinal set of positive minima with a computable order, not all of them.
- **A-R1586** (tables with 3 and 4 points excluded): nothing; the tables are signed, the matrices positive.
- **A-R1602** (`hardWallConverseN_iff_coverRowOneN`): there the limit δ of values may be any limit of code values. The σ(A) are only some of these, by section 1.
- **A-R1611** (shapes (A), (B)) and **A-R1615** (predecessors ≥ δ·ω): nothing found.

## 4. Test by program [computation]

`scratch/nf.cpp N K L`, log `scratch/nf.log`. It takes all patterns of order N with at most K points and draws "e(Q) ≤ e(P)" by
sound rules only: leave out a point; drop relations; copy points of [a, b) below a for a ≤ₙ b, with their relations to b of the rows < n;
copy them below b, with relations to b of the rows ≤ n−2. Mutual ≤ gives equal values.

**It can** prove that two values are equal, or ordered by ≤. **It cannot** compute a least covering for N ≥ 2, prove that two values differ, or
say anything about hard walls that are no values. "Not settled" may only mean that K is too small.

| N, K | patterns with ≤ L points | equal to a standard matrix | not settled |
|---|---|---|---|
| 1, 8 | 196 (L = 6) | 196 | 0 |
| 2, 7 | 102 (L = 4) | 100 | 2 |
| 2, 7 | 596 with 5 points | 565 | 31 |
| 3, 5 | 35 (L = 3) | 35 | 0 |
| 3, 5 | 330 with 4 points | 313 | 17 |

No class contains two standard matrices, as `val_lt` demands. The two cases with N = 2 and 4 points are Q and (0,0)(1,0)(2,1)(1,1). Q
is a real exception (section 1); for the others this is not decided.

The parts asked for: "every pattern lies below some matrix" is true (chains) [hand]; "e(A[n]) is cofinal below e(A)" is true for the
values of standard matrices and false for all code values (section 1).

## 5. What could be tried instead [conj]

The order that the rules generate on **all** patterns could take the place of the matrices. It is total on the patterns with at most 3 points
for N = 2 (14 classes) and N = 3 (25 classes); with 4 points, 5 of 1,653 pairs (N = 2, K = 6) and 231 of 16,471 (N = 3, K = 5) are not compared,
possibly because K is small. If it is total for N = 3, the order of the values of order-3 patterns is decidable (row II-3).
It would not by itself give `HardWallConverseN 3`, for the reason in section 3.
