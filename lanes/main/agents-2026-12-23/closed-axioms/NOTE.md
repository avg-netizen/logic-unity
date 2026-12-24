# Closed axioms: a list of conditions for the patterns of closed sets

23 December 2026, Claude lane (Opus 5.6). This first part, section A, was written and committed before any proof and before any test. Everything below it was added later.

## A. The list

A finite structure has n places 0, 1, …, n-1. The relations are those of `fin`, on places:

- a < b, the order of the places;
- S(a,b,c), "a + b = c"; C(p), "closed"; O(p), "p = 1"; I(p), "indecomposable";
- T(x,m,y), "x·m = y for the mark m"; M(p), "mark"; X(a,b), "a and b are consecutive in the sequence 1, ω, ω^ω, …".

z is the first place and o the second. Two abbreviations, both by formulas in the structure:

- N(a,b,c), "(a,b) is the last cut of c": S(a,b,c) and I(b), and S(a',b,c) for no a' < a.
- P(x,m,y), "(x,m) is the last factoring of y": I(y) and T(x,m,y), and T(x',m,y) for no x' < x.

**Format** (about the code of the pattern, not about points)

- F1. Every fact is listed once, in the fixed order, with a sign. Unused arguments of a relation do not matter.
- F2. The places are listed in increasing order: the fact "a < b" is true iff a is before b.

**Zero and one**

1. There are at least two places. O(p) iff p = o. I(o), not I(z), C(z), C(o).

**Every point is built from its parts**

2. Every p ≠ z has a last cut: N(a,b,p) for some a, b. There is only one.
3. N(a,b,p) implies a < p and b ≤ p.
4. C(p) implies p = z or I(p).
5. If I(p): p has a last factoring iff not C(p). There is at most one. P(x,m,p) implies x < p and m ≤ p.

**The order is the one computed from the parts**

6. Let N(a,b,p) and N(c,d,q). If a < c: p < q iff p ≤ c. If a = c: p < q iff b < d.
7. Let P(x,m,p) and P(y,k,q). If x < y: p < q iff p ≤ y. If x = y: p < q iff m < k.
8. Let P(x,m,p), and C(q) with q ≠ z: p < q iff x < q.

**The sums are the right ones, present or absent**

9. S(a,z,c) iff c = a. If I(b): S(z,b,c) iff c = b.
10. Let I(b) and N(a',e,a). If e < b: S(a,b,c) iff S(a',b,c). If b ≤ e: S(a,b,c) iff N(a,b,c).
11. Let N(b',f,b) with b' ≠ z: S(a,b,c) iff there is c' with N(c',f,c) and S(a,b',c').

**The products are the right ones**

12. T(x,m,y) implies M(m). If M(m): T(z,m,y) iff y = z.
13. Let M(m), N(a,b,x) with a ≠ z: T(x,m,y) iff T(a,m,y).
14. Let M(m), I(x), C(x): T(x,m,y) iff P(x,m,y).
15. Let M(m), P(x',k,x). If k < m: T(x,m,y) iff T(x',m,y). If m ≤ k: T(x,m,y) iff P(x,m,y).

**Marks**

16. M(m) implies P(o,m,m).
17. X(a,b) implies: a = o or M(a); M(b); a < b; and no c with M(c) lies between a and b.

Nothing is said about when X must hold: for two neighbouring marks of the pattern both signs are allowed. `open_next` says that the sign has to be given, and F1 does that.

**What is expected**, not yet proved: a structure satisfies the list iff it is the pattern of a finite closed set (`CP true`). The list is finite, and each condition is a first-order statement about the places, with z and o definable. So question 4 of the task would get the answer that a finite list is possible. The conditions 9 to 11 and 12 to 15 are recursions: they lead a sum or product back to one with a smaller part.

**The weaker class** for the comparison: F1, the increasing order, and only "every point is built from its parts": 0 and 1 are there; each p ≠ 0 is a + b with a, b in the structure and I(b); each p with I(p) is closed or x·m. This is `CP true` without its last clause.
