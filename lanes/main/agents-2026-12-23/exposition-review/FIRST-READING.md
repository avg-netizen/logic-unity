# First reading of EXPOSITION.md

Read from start to end before any other file of the project. Line numbers are those of the version first read (commit before this review).

## Examples worked by hand from section 1

1. `S = (0,1,2)(0,1,2,3)(0,1,2,3,4)`. Last row: step 2, a = 1, b = 2. Copy of row 1 with 1→3, 2→4, 0→2: `(2,3,4)`. So it can be copied; rule 3 applies: 0 + 1 = 1. Agrees.
2. `S (0,1,2,4,5)`. a = 1, b = 2, copy `(2,4,5)`, possible; rule 3: 1 + 1 = 2. Agrees.
3. `S (0,1,2,4,5)(3,5,6)`. Step 1, a = 3, b = 5. Rows 3, 4 with entries ≥ 3 moved up by 2: `(0,1,2,5,6)(0,1,2,6,7)`. Rule 3 twice: 4. Agrees, IF completion does nothing here. The text does not let me check that.
4. `S (0,1,2,3,4,5)/3`. Rule 4, a = 3. The numbers of rows after row 2 are 2, 4, 8, …; ranks 2^m; supremum ω. Agrees (completion is not mentioned in rule 4; I assumed none).
5. `S (0,1,2,3,4,5)/3 (0,1,2,5,6)`: rule 3, ω + 1. Agrees.
6. `S (0,1,2,3,4,5)/3 (0,1,2,4,5,6)/3`: rule 4, a = 4. m = 1: `(4,5,6)` copies row 4 to `(0,1,2,3,5,6)/3`; that tape has rank sup ω·2^m = ω². In the same way ω^(2^m), supremum ω^ω. Agrees.
7. The first 5 rows of the ε₀ tape, `S (0,1,2,3,4,5)/3 (3,4,5,6)`: a = 4, b = 5, 3→4, 4→5, 5→6: becomes `(0,1,2,4,5,6)/3`, so ω^ω. With the sixth row, m = 1 gives `(3,4,6,7)`, then `(0,1,2,4,6,7)/3 (4,6,7,8)`, then `(0,1,2,6,7,8)/3` in the last place. Plausible as a tower.
8. `(0,1,2)(0,1,2,3)(2,3,4)`, rank 0: NOT verified. `(2,3,4)` → `(0,1,3,4)` → `(1,3,4)(1,3,4,5)` → `(1,3,4)(3,4,5)` → `(1,3,4)(1,4,5)` → … it grows, and I do not see the end by hand. One line of explanation is missing.
9. `S (2,3,4,5)` → `(0,1,3,4,5)`, a row of odd length: completion is needed, and it is not defined. NOT possible to follow. The same for `S (0,1,2,4,5)(2,3,4,5,6)` → `(0,1,4,5,6)`.
10. Sum with U = S, D = (0,1,2,3,4): `S (0,1,2,4,5)`, 1 + 1 = 2. ω-pointer with D = (0,1,2,3,4): `S (0,1,2,3,4,5)/3`, 1·ω. Agrees.

## Not understood, or used before it is explained

- l. 23 "an entry between them": between which two? (Meant: first entry of t ≤ x < a.) Which step does a copied row get?
- l. 33 completion: only a reference. The definition of rank is therefore not complete in the text, although everything rests on it.
- l. 31 is completion part of the copying in rule 4? Must all the ranks of the supremum exist?
- l. 35 "calls": are the tapes for all m calls of P? How are they numbered (section 4 uses "call 0")?
- l. 49 "small condition on length and step": which? Undefined condition in a theorem.
- l. 52 "with the entries of D from 3 on moved up accordingly": by how much?
- l. 59–62 "a few basic kinds", "short pattern", "closing rows of several kinds". The word *row* gets a second meaning (a tree constructor) and *step* gets a second meaning (first: a number of a row; now: a pattern of rows). Confusing, and in "Unique reading" *step* is used in the second sense without notice.
- l. 64 "certain conditions on sizes".
- l. 66 the definition of C is hardly understandable; good that only two facts are used.
- l. 70 "Cantor sum with exponents f or v + f … and an expression in the first exponent": must be read three times.
- l. 72–73 "the Veblen function over F_n with coefficient q at position p" is never defined. For me the largest gap in section 2. Which ordinal is S_1(C, C, w)?
- l. 88 "attained … in the second form certain expressions with an empty sum are excluded": which?
- l. 91 "canonical tape": what it is, is not said, only its properties.
- l. 95 the example says "the one with 6 rows above", fine; canonical tape 13 rows, not shown.
- l. 113 "the work inside the reading of a leaf", "stored tape and block": cannot be judged by a reader.
- l. 116–121 "amount", "canonical form at j", "markers", "steps are read with any pair of exact tests": not understood at all.
- l. 126 "in a sense like that of Kruskal's theorem".
- l. 128 "There is no bound for the two places": none exists, or none is given?
- l. 140 "assembled": put together by which operations?
- l. 142 a class closed under this rule: is it the least such class? (Yes by the first line; but the conditions of rank are not repeated.)
- l. 152 "term": the terms are only described three paragraphs later.
- l. 173 "a group of rows that belongs to the function F_n": not explained. "passes to one of its calls": numbering.
- l. 176 "some further blocks made from described ones".
- l. 191–202 section 5 is very dense: "a condition on their form", "continued in a fixed way", "valid tapes of a simple kind", "the step of a rule whose table covers the rank". I understood the first paragraph and the first bullet only.
- l. 206 "is reached from no T_n": T_n of which base?
- l. 215 `RestK`: "certain tapes".
