# II-4: classes of order-2 patterns that match our cases of Kruskal's theorem

24 December 2026 · Claude (Opus 5.6), subagent · claim `patterns-ii4` · asked for by the user. On paper and with a small program; nothing in Lean. No safeguard stopped this work.

**Answer: yes, for explicit classes; for the most natural class only bounds.** There are classes 𝒯(c,g,f) and 𝒯(c,g,h,f) of patterns of order 2 such that over RCA₀ "𝒯 is WQO under covering" is equivalent to `gfSent` and to `foSent` [hand]. Their ≤₂-height is 1, and each point has at most two ≤₂-successors.

## Missing, and weak points

1. No second reader; no Lean. The proof below is short.
2. The classes 𝒯 are made for the purpose: patterns built from three shapes. They are not closed downward under covering. For the natural class 𝒩₂ (below) the strength is not determined.
3. The linear order ≤ belongs to the patterns, and coverings keep it (Carlson 2016). For the version without ≤ (the double trees DTC of Carlson's "Analysis") the map does not work: the places of f are told apart by ≤ only.
4. Nothing is said about least copies in R₂. The values used below are my own and are not those in R₂.
5. That these classes are new, or not in the literature, was not checked.

## What was there (logic-lineages, read only)

- Pure patterns of order 2: finite, ≤ linear, ≤₂ ⊆ ≤₁ ⊆ ≤, each respecting the one before; covering: an injection that keeps ≤, ≤₁, ≤₂ and need not reflect them. [their audit R69 of Carlson 2016, pp. 38–39; I did not open the paper]
- All patterns of order 2 are WQO under covering, those of order 3 are not (Carlson 2016, Theorems 4.1 and 5.1); in Lean there: `Proofs.N55` [their HANDOFF.md].
- For double trees without ≤: WQO of all of them is equivalent over ACA₀ to uniform Π¹₁-reflection for Π¹₁-CA₀ (Carlson, "Analysis", Theorem 5.1) [their audit R69]. So the full order 2 is far above our cases.
- ≤₂-height 1, without and with ≤: equivalent to Π⁰₂-reflection for ID₁ (R157, R158) [their proofs by hand, unreviewed].
- Classes below: A2 (the second-level points pairwise ≤₁-incomparable) at ε₀^ω, and its parts with at most d non-trivial components at ε₀^d (R197, R198) [by hand, unreviewed].
- A search of their II-4 proofs and notes for Γ₀, φ(1,…), the small Veblen ordinal found nothing. Our cases lie in this gap, between ε₀^ω and ID₁.
- In our repo, A-R1004 and its audit exclude certain maps from Qi's patterns to R₂. They do not concern maps from terms to patterns.

## The map from terms to patterns

Each term becomes a block; its first point α has α ≤₁ every point of the block. P(c) is one point.

| term | block, in the order ≤ | α <₂ | further ≤₁ |
|---|---|---|---|
| f(p,q,s) | α P(p) β P(q) β′ P(s) | β, β′ | none from β, β′ |
| h(p,q) | α P(p) β P(q) | β | β ≤₁ all of P(q) |
| g(s) | α β P(s) β′ | β, β′ | β ≤₁ all of P(s), not β′ |

For c, g, f alone the shape α β P(s) is enough for g, with α <₂ β and β ≤₁ all of P(s).

**Theorem [hand].** s is embedded in t if and only if P(s) is covered by P(t).

*Proof.* (⟹) P of an argument is a part of P of the term; with the same first symbol, map place by place. (⟸) By induction. For s = c nothing is to be shown. Otherwise the α of s has a <₂-successor, so it goes to the α of a subterm u of t, and all of P(s) goes into the block P(u), because α ≤₁ everything. The <₂-successors of α go to those of u.
- *The same first symbol.* The marks β go to the marks in order. So each segment goes into the segment with the same number, and the induction applies to it.
- *Different first symbols* are impossible. f or g into h: two successors are needed, there is one. f into g, h into g: P(p) needs a point between α and the image of β. For f the first mark goes to the first mark of g. For h the mark has a point above it in <₁, so it also goes to the first mark of g. In g no point lies between α and this mark. g or h into f: a mark with a point above it in <₁ is needed, and those of f have none.

The map and its inverse are computable, so RCA₀ derives: 𝒯(c,g,f) is WQO ⟺ `gfSent`; 𝒯(c,g,h,f) is WQO ⟺ `foSent` [hand]. With our theorems in Lean on these sentences (`gf_ne_iff_prv`, `fo_mo_iff_prv`):
- the strengths are those of the well-orders N₁ and M, of types φ(1,0,1,0) and φ(1,1,1,0);
- ACA₀ does not derive that 𝒯(c,g,f) being WQO implies the same for 𝒯(c,g,h,f) (`SepG.sep` for the sentences);
- each larger class of patterns with ≤, for example all of ≤₂-height 1 with at most two <₂-successors at each point, is WQO only if `foSent` holds. So ACA₀ does not derive that this class is WQO.

## The natural class 𝒩₂: two bounds

𝒩₂: all patterns of order 2 with ≤₂-height ≤ 1, at most two <₂-successors at each point, and each such successor maximal in ≤₁.
- **Lower:** if 𝒩₂ is WQO, then Kruskal's theorem holds for the terms over c, f (the map above) [hand].
- **Upper:** `foSent` implies that 𝒩₂ is WQO [hand; tested]. Code a sequence of blocks with h, the empty one with c; a block without <₂ as g(F), with one successor as f(F₁,c,F₂), with two as f(F₁,g(F₂),F₃). If the codes are embedded, the patterns are covered.
- **A value** v in ordinals: a sequence is a sum, a block is φ(0,0,F), φ(0,1+F₁,F₂) or φ(1+F₁,F₂,F₃), with 1 added in the last place where the value would equal one of the places before. Coverings never lower v [computation, no proof]. If that holds in general, the values below φ(1,0,0,0) give a well-order that WQO of 𝒩₂ implies.
- Conjecture: the maximal order type of 𝒩₂ is φ(1,0,0,0) [conj]. Then 𝒩₂ would lie below `gfSent`, not at it.

## Tests [computation], `scratch/pat.cpp`, `scratch/pat8.log`

| what | pairs | result |
|---|---|---|
| terms over c,g,f up to 9 symbols, embedded against covered (both shapes for g) | 59,049 each | 0 differences |
| terms over c,g,h,f up to 8 symbols | 221,841 | 0 differences |
| control: g as a plain block α P(s) | 59,049 | 717 covered, not embedded |
| control: the short shape of g together with h | 221,841 | 1,213 covered, not embedded |
| 𝒩₂, all 5,049 patterns up to 7 points: v under covering | 25,492,401 | never lower (921,554 covered) |
| the same with three successors, 5,365 patterns | 28,783,225 | never lower (992,743 covered) |
| 𝒩₂: codes embedded, then patterns covered | 99,924 embedded | 0 failures |

All patterns made from terms satisfy the laws of a pattern of order 2 (checked in the program). A first form of v without the added 1 failed in 4 pairs up to 5 points; this is the same critical case as in the system M.

## Next steps

1. The theorem in Lean: patterns as finite tables, the map, both directions, and the two sentences in RCA₀. Moderate; no new idea is needed.
2. 𝒩₂ exactly: an upper bound by φ(1,0,0,0) (a proof in the way of `foSent` from M, with v), and that v is monotone.
3. The same class without "maximal in ≤₁": it implies `foSent`; whether `foSent` implies it is open.
