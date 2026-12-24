# The names N(X) as an order ω^Y

24 December 2026, Claude (Opus 5.6), subagent. In every model of RCA₀; X = (D, L) a linear order of the model. Order types of explicit orders only. In Lean: `RoadWeakBaseNty{Iso,Om,Sen}`.

**Notation.** ω^Y is the set of the nonincreasing lists over Y with the lexicographic order (`Pw`, `LexL`); an initial part of a list is smaller. A·B is the set of the pairs (b, a) with b in B, a in A, b counting more (`PrD`, `PrL`). 1 + X is 0 with the numbers x + 1, x in X (`OD`, `OL`). ω·m: pairs (u, s) of numbers, u < m, u first.

**1. For every X: N(X) = ω^(ω^ω·(1 + X)).** A name is a nonincreasing list of terms. A term is a pair (a, l): a = 0 (no seed) or a = x + 1 (seed x), and l the nonincreasing list of its marks, numbers; terms are compared by a, then by l. So the terms are the order ω^ω·(1 + X), and the names are ω to this power. Both sides are the same set of numbers with the same relation; no isomorphism is needed (`nm_eq`).

**2. Isomorphisms.** An increasing function of the model from X onto X′ is an isomorphism, and its inverse is a function of the model (`Iso.symm`). It gives ω^X ≅ ω^X′, entry by entry (`pw_iso`), and A·X ≅ A·X′ (`prd_iso`). So 1 + X ≅ X gives N(X) ≅ ω^(ω^ω·X) (`nm_shift`).

**3. 1 + X ≅ X for X = ω·m (m ≥ 1), ω², ω** (`one_om`, `one_sq`, `one_nat`): 0 ↦ (0, 0), (0, s) + 1 ↦ (0, s + 1), (u, s) + 1 ↦ (u, s) for u > 0.

**4. ω^ω·ω ≅ ω^(ω+1)** (`lam_iso`). ω + 1 is the set of all numbers with 0 as greatest element. The pair (s, q) goes to the list: s times 0, then the entries of q, each plus 1.
- *Onto:* in a nonincreasing list over ω + 1 the entries equal to the greatest element come first; s is their number (a least number for a bounded condition).
- *Increasing:* for s < s′ the lists agree up to the place s, where the first one ends or has an entry below the top, and the second has the top. For s = s′ compare q and q′.

With the first place u carried along: ω^ω·(ω·m) ≅ ω^(ω+1)·m (`lam_mul`).

**5. Result.** Write Λ = ω^(ω+1).

| X | N(X) ≅ | Lean |
|---|---|---|
| ω | ω^Λ | `nm_nat` |
| ω·m, m ≥ 1 in the model | ω^(Λ·m) | `nm_om` |
| ω² | ω^(Λ·ω), and Λ·ω = ω^(ω+2) for ordinals | `nm_sq` |

An isomorphism that is a function of the model carries "is a well-order" in both directions (`wo_iso`). With `retC_std`, `retC_iff`, `retC_all` this gives the table for the closed sets: `resC_std`, `resC_iff`, `resC_all`. The table without closed sets is the same with ω in the place of Λ (`res_iff'`, `wom_eq`, `woq_eq`: the same sets).

**6. What does not hold.** For finite X, 1 + X is not X: N(∅) = ω^(ω^ω), while ω^(ω^ω·0) has one element. For infinite well-orders X the isomorphism 1 + X ≅ X is not available as a function in every model of RCA₀: such functions for all X give ACA₀ [on ℕ `rng_shift`; in every model the statement on ω·ξ, `ca_iff_mul`; not proved here for 1 + X itself]. So "ω^(ω^ω·(1 + X))" is the general form and "ω^(ω^ω·X)" is not.
