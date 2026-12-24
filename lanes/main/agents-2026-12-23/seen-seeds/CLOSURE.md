# Seeds that the patterns see: the relation and the closure, fixed before the patterns

Claude lane (Opus 5.6), 23 December 2026. Written before patterns, least copies and level. What is said here about these is an expectation, not a result.

## The relation

Taken: **"the letters x and y have the same seed"**, one new relation (number 7) added to the seven relations of `frl`. "x has a seed" is not added: ω is a point of every closed set and has no seed, so "x has a seed" says that x is a letter and has not the same seed as ω.

Why this one: "x has a seed" alone can only tell whether X is empty; seeds would not be counted, because all letters with a seed could go to one seed.

**On points, not through names.** For letters x, y:

> x ~ y iff there is a mark m with x ≤ y^m and y ≤ x^m.

With x = ω^(ω^f) and m = ω^(ω^j) this says g ≤ f + ω^j and f ≤ g + ω^j for the exponents, so f and g lie in the same interval of length ω^ω; these intervals belong to the seeds, and the first one to the letters without seeds. That this is "same seed" in the sense of names is to be proved. Power by a mark itself (`PwT`) is still defined on names, as in `product-level`; the new relation is no worse and no better in this respect. The filter is not used.

So the relation is definable from the others in the full set N(X), by an existential statement that speaks of points m, x^m, y^m outside the given finite set. It is not a new piece of structure on N(X), only new information in the patterns.

## The closure

`Cf` of `free-letters`, unchanged: 0, 1, ω in S; last parts for sums and for products; no rule for powers. No rule for ~ either: m, x^m, y^m are not asked for, and no first letter of a class is asked for.

## Expected, to be proved or refuted

- The maps that carry copies to copies are still exactly `Move`.
- Least copies exist for all closed sets: choice from left to right inside each class, and the first letter of the n-th class with a seed is the n-th seed.
- A pattern occurs iff X has at least as many elements as the pattern has classes with a seed.
- If least copies fail or occurrence is not of this form, that is the result; no further relation is added.
