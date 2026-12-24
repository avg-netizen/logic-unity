# Free letters: the closure and the questions, fixed before the calculus

Claude lane (Opus 5.6), 23 December 2026. Written after the lemma on ordinals `greedy` (scratch) and before patterns, level and the theorem on maps. What is said here about these is an expectation, not a result.

Points and relations as in `closed-products`, without "x is a closed letter": x < y; x + y = z; x·y = z; indecomposable for sums; indecomposable for products; x^m = y for a letter x and a mark m. A letter is ω^(ω^f); the marks are the letters with f < ω; x^m = y says f(y) = f(x) + ω^(f(m)).

## The closure

With the closure `Cl` of `closed-products` the copies of a closed set are no longer closed: κ^ω has the same facts in {0, 1, ω, κ^ω} as κ in {0, 1, ω, κ}. So the representation theorem cannot hold with `Cl`. The rule for powers has to go, because without "closed" the facts do not say whether a letter is a power of something. A set S is closed (`Cf`) if

1. 0, 1, ω are in S;
2. sums: the last summand and the least first part, as before;
3. products: the last letter and the least first part, as before.

Letters are not taken apart. Every set closed for `Cl` becomes closed for `Cf` when ω is added.

ω is asked for, and "x = ω" is a relation, because of least copies: without it three letters without facts between them (ω, κ, κ') should have no least copy: with exponents f the choices (0, 2, 4) and (1, 2, 3) are allowed, (0, 2, 3) is not, since 3 = 2 + ω^0. This is a choice made for least copies; ω is fixed by all maps in question anyway.

## Expected, to be proved or refuted

- Maps that carry copies to copies: exactly those given by a strictly increasing h: X → Y and any function u from X to exponents below ω^ω: seed i goes to the letter (h i, u i), and points without seeds are fixed.
- With `Cf`: the copies are exactly the finite closed sets; least copies always exist, chosen from left to right.
- The least copies then contain no seeds, so every pattern occurs in every world, also in the one without seeds. This would be the main weakness: the patterns do not see the measure.
