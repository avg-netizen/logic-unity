# The closure for order, sums and products, fixed before the calculus

Claude lane (Opus 5.6), 23 December 2026. Written and committed before any pattern or Lean text of this target. What is said here about patterns is an expectation, not a result.

## The structure

Points of the iterates of (order, +, ·) on a regular uncountable θ along a well-order I. Relations: x < y; x + y = z; x·y = z; p is indecomposable for sums; p is indecomposable for products; p is a closed letter; x^m = y for a letter x and a mark m. A **letter** is a point indecomposable for sums and for products, that is ω^(ω^f). A **mark** is ω^(ω^j) with j < ω. A letter is **closed** if the letters below it are closed under powers by marks: ω and the seeds.

## The closure

A set S of points is closed if

1. 0 and 1 are in S;
2. **sums**: if p in S is a + b with b indecomposable for sums and a least with a + b = p, then a and b are in S;
3. **products**: if p in S is indecomposable for sums and p = q·l with a letter l and q least with q·l = p, then q and l are in S;
4. **powers**: if a letter p in S is x^m with a mark m and x least with x^m = p, then x and m are in S.

Nothing refers to a name or a pattern. Rule 2 is the rule of `closed-sets`; 3 and 4 are the same rule for the other two operations. The pairs in 2, 3, 4 should be unique, and each rule leads to smaller points or stops, so every finite set should lie in a least closed set, and it should be finite.

## ω, ω^ω and ω^(ω^ω)

- A mark is itself a letter, and ω^(ω^(j+1)) = (ω^(ω^j))^ω. So rule 4 takes marks apart as well: with ω^(ω^j) all smaller marks are in S, down to ω. This is a difference to `closed-sets`, where the index of a mark is not taken apart.
- So **ω is in S as soon as S has a letter that is not closed**. It is not asked for as a constant, and {0, 1, κ} is closed.
- **ω^ω and ω^(ω^ω) are not asked for.** {0, 1, ω, κ, κ^ω} is closed. In `prd` they were put into the patterns only to force the first point to be ω. In a closed set ω can be recognised without them: it is the least letter if there is a letter that is not closed. To ask for them would be a condition made for the calculus and not for the structure.
- The pattern `omP` of `omega_needed` is not the pattern of a closed set: its first letter m is not closed in the copy with m = ω^ω and has no parts there, and d has none either. So it is no counterexample here.

## Expected, to be proved or refuted

- Copies of the pattern of S are the sets obtained by moving the closed letters of S in increasing order, with ω fixed if some letter of S is not closed. Then least copies exist for a simple reason and `collapse` is not needed.
- This would also be the main weakness: if ω is fixed, the copies are images of one copy under renamings of seeds, so the patterns see little more than names. The other copies come only from sets without powers, where ω may be exchanged for a seed.
