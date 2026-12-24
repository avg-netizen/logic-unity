# lower-eps: from "no sequence of canonical codes descends" to "no sequence of notations below ε₀ descends" [hand]

Everything is in an arbitrary model M of RCA₀. "Notation" may be nonstandard.

## 1. The notations
`om e n r` is ω^e·(n+1) + r. `NF x` (RoadWeakBaseFinNota): x = 0, or x = om e n r with NF e, NF r and the first exponent of r below e. The order is `cN a b = .lt`: first e, then n, then r.
Both are Δ⁰₁ with recursion on numbers, so D = {x | NF x} and L = {(a,b) | cN a b = .lt} are sets of M. (D, L) is a linear order of M: (N1), already proved as the order of `NT`.

On ℕ: x is NF iff x is the code of a normal `ONote` of mathlib, and cN is its comparison. The ordinals denoted are exactly those below ε₀:
o < ε₀, o ≠ 0 has o = ω^e·k + r with e = log_ω o, 0 < k < ω, r < ω^e. If e = o then ω^o ≤ o, so ε₀ ≤ o, excluded. So e < o and r < o, and induction gives notations of e and r. Hence the order type on ℕ is ε₀.

## 2. The map
For a notation a let P(a) = ⟨0; seed, seed; C·ω^a⟩, that is `mv 0 0 0 (tm 1 a 0)`: the sum has ONE term, with the seed as its atom and a as its exponent. Let src(a) = real_0(P(a)).
(a) P(a) and P(b) have the same stage and the same two parts, so cE (P a) (P b) is the comparison of the two sums. These have one term with the same atom, so it is the comparison of the exponents: cE (P a) (P b) = cN a b. No induction, no normal form is used.
(b) For NF a, P(a) is printable at stage 0: the parts are seeds, the term has an atom, a sum of one term with a normal exponent is sorted. So src(a) is legal, and its value src(a)⟨0⟩ is P(a) (8b).
(c) Hence src(a) ≺ src(b) iff a < b, for notations a and b.
(d) src is a function of M (`rea` is one). With print: tape(a) = print(src(a)) is a canonical code and tape(a) ≺ tape(b) iff a < b.
The word of src(a) can have exponential length. This is no gap: RCA₀ has the induction for it, and `rea` is total in every model.

## 3. The theorem
A descending sequence of notations, a set of M, goes under src to a descending sequence of legal sources and under tape to one of canonical codes. So NoDescent(codes) ⇒ NoDescent(notations), in every model; by completeness RCA₀ derives the implication. □

## 4. Estimate before Lean
Map and order 60 lines, agreement on ℕ with the order type ε₀ 90, sentences 90. Together about 240 lines, 3 modules.
The plan before this paper (repeat each term n+1 times, induction on notations) is not needed.
