# From the covering to the next epsilon number, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `next-epsilon` · component 8, free target 7, not a blocked row. No safeguard stopped this work.

**Answer.** Steps 1 and 2 of section 1 of N:kruskal-sizes are now in Lean. The separation (ACA₀ does not derive `ndSent` ⟹ `swSent`) is a Lean theorem with one hypothesis: *ACA₀ + "N₀ is a well-order" does not derive "N is a well-order"* (`sep_of`). The hypothesis follows from two quoted theorems, by Walsh and by Gödel.

## Missing, and weak points

1. **The hypothesis of `sep_of` is not in Lean.** It rests on Walsh, Theorem 3.1, and Gödel's second theorem. No derivability predicate for ACA₀ inside ACA₀ was set up.
2. **That Walsh's theorem applies to N and N₀ is by hand** (section 2). One of his conditions is not met word for word: he asks for bounded formulas and a proof of linearity in elementary arithmetic (EA). Lean gives a derivation in RCA₀. The way round it is a copy of the order.
3. Of Walsh's proof I read the lemma that carries it (4.2) and the lemmas it uses, as he states them. For cut elimination, for the heights of the derivations and for the term systems he cites Pohlers and Buchholz; I did not read these.
4. The arrows above `swSent` and the value of λ were left alone, as asked.
5. No second reader yet.

## 1. What is in Lean

`RoadWeakBaseNextEpsNot`, `…Map`, `…Sen`. The library had no system of ε-numbers over a given order: `epsSent` ends at ε₀, and the Veblen notations of `RoadWeakBaseLopNot` have no atoms. So N is new.

- **N**: 0; atoms ε_U for each canonical code U; the atom K; sums ω^x + r. Comparison `cW`: atoms as their codes, K on top; else leading exponents, then the rests, with ε = ω^ε + 0. Normal form `NFW`: exponents do not increase, and ω^ε + 0 is excluded.
- `nfw_lin`: N is a linear order, in every model of RCA₀; as a sentence `next_lin_prv`.
- **N₀** is the part of N below K. **`n0_iff`: a normal form is below K iff K does not occur in it.** So the cone below K and the system without K are the same.
- **`II_refl`**: if the term of a is embedded in the term of b, exchange allowed in h, then a ≤ b.

| Derived in RCA₀ | Name |
|---|---|
| swSent ⟹ no sequence in N descends | `sw_next_prv` |
| the same from foSent, covcSent, ntSent | `fo_next_prv`, `covc_next_prv`, `nt_next_prv` |
| no sequence in N₀ descends ⟹ ndSent, ⟹ gfSent | `nzer_nd_prv`, `nzer_gf_prv` |
| "no descent" ⟺ "well-order", for N and for N₀ | `next_wo_prv`, `nzer_wo_prv` |

- `next_of_arrow`: let T contain RCA₀ and derive one of swSent, foSent, covcSent, ntSent from one of gfSent, ndSent, codSent. Then T + "N₀ is a well-order" derives "N is a well-order".
- `sep_of`, `sep_of_rca`: with the hypothesis above, ACA₀ (and RCA₀) derives none of these twelve implications.
- `nextSent_nat`, `nzer_consistent`: the four sentences hold in ℕ; ACA₀ + "N₀ is a well-order" is consistent.

Axioms of all these: propext, Classical.choice, Quot.sound. Kernel replay of the three modules: exit 0 (`scratch/replay.log`).

## 2. What is still quoted

**Walsh** (*Reflection ranks via infinitary derivations*, arXiv 2107.03521), Theorem 3.1, in ACA₀: "ACA₀ + WO(ε_α) proves that for every γ < α, ACA₀ + WO(ε_γ) is Π¹₁-sound." Hence consistent, taking 0 = 1 for the formula.

| His setting | Here |
|---|---|
| Base theory ACA₀, in the language of second-order arithmetic; the formula and the well-order may be Π¹₁ | the same; `ACA` in Lean is RCA₀ with arithmetical comprehension |
| ε_α: nested Cantor normal forms from 0 and elements ε_a, a in the domain of the order; ε_a against ε_b as a against b | N, with the canonical codes and K as the order |
| α is a *point* of an order, and stands for the cone below it; ε_γ and ε_α lie in one system | order: codes, K, one more point K′ on top. α = K′, γ = K. The terms below ε_K′ are those without K′, so N; those below ε_K are N₀. For K this is `n0_iff`; for K′ it is the same proof, by hand |
| The order is given by Δ₀ formulas and an EA proof that it is linear | **not literally met**; see below |
| WO | in Lean: linear and no descending sequence; over RCA₀ the same as least elements of sets |

*The copy.* Let A be the order codes, K, K′. Membership and comparison are computed by programs, and RCA₀ proves that they are total and that A is linear. Let A* consist of the pairs (m, c), where c is the least code of a table that gives, for all i, j ≤ m, membership and the result of comparing i with j, each with the least witness of its computation, and where m is in A and the table is a linear order on the members up to m. Compare (m, c) and (m′, c′) by the table of the larger one of m, m′.
- All quantifiers are bounded by the pair, so the formulas are Δ₀.
- Least witnesses are unique, so two tables agree where both are defined. Three points of A* lie in one table, and that table is linear. So EA proves that A* is linear.
- RCA₀ proves that each m in A has its table (Σ₁ induction). So m ↦ (m, c) is an isomorphism, and it lifts to the terms. Hence RCA₀ proves that N and N₀ are well-orders iff their copies are.

*What his proof uses* (Lemma 4.2). A derivation of a Π¹₁ formula from ACA₀ + WO(ε_γ) is turned into an infinite derivation with heights a little above ε_γ. Cut elimination raises them by finitely many exponentials, so they stay below ε_(γ+1) ≤ ε_α. In N these are terms over K. Induction along them gives truth. I found nothing in it that needs more of the order than the above.

**Gödel's second theorem** for T := ACA₀ + WO(copy of N₀), that is ACA₀ with one more axiom. T is consistent (`nzer_consistent` and the isomorphism). If ACA₀ + "N₀ is a well-order" derived "N is a well-order", then T would derive WO(copy of N), and by Walsh its own consistency.

## 3. Section 1 of N:kruskal-sizes

The map and its law are right as they stood; Lean needed no change. Corrected in the note:
- α needs a point *above* K, since in Walsh's reading α stands for what is below it.
- His condition on the order (bounded formulas, EA) was not mentioned.
- "Statement read" is now "proof read, cited works not".

## 4. Texts

`texts.py` (`--show`) has the old and new texts, checked against HEAD; not applied. `EXPOSITION.md` (weak base): a new point in section 6, "Covering says more than the well-order", with the grade of each step. The point on independence after it says that the smaller case is not claimed to be weaker than KT(Σ); this is now known, given the two quotations, so it is shortened. For `ROADMAP.md` and `ROADMAP-DETAILS.md` only the grades change, and "No converse is known" is replaced.
