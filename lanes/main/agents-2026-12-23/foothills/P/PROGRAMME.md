# Region P: one alternation (lane F, 26 December 2026)

An *∃-picture* of a structure: a finite pattern occurs. An *∃∀-picture*: a finite pattern occurs, and no further points stand to it in a given finite way ("nothing of that kind lies between, below or beyond"). Structures on ordinals with order, colours, sums, ω^x and the Veblen functions φ_0, …, φ_{n-1}. *Few* = countably many picture sets. General languages only; the relations of resemblance and the blocked rows are not touched.

## The table

| Structures | ∃: few / decidable | ∃∀: few / decidable | Grade of the ∃∀ part |
|---|---|---|---|
| order alone | yes / yes | yes / yes; exact list in the note, section 1 | hand |
| order and one colour | yes / yes | **no / no** | hand |
| ω^ξ with sums (= closed under sums and parts) | yes / yes | yes / yes | hand; decidable by Büchi |
| closed under sums, 1 a member | yes / yes | **no / no**, already below ω³ | Lean |
| closed under sums, φ_0, …, φ_{n-1} and parts | yes / yes | **yes / no** | few: hand, on a Lean theorem; not decidable: Lean and the theorem on Diophantine equations |
| the same with infinitely many marks | yes / yes | **no / no** | hand |

The ∃ columns are from `foothills/H/NOTE.md`.

## Landmarks

- Mostowski–Tarski, with Doner: the first-order theory of well-orders is decidable. Büchi: the weak monadic theory of every ordinal is decidable, and so is the first-order theory of (ω^ξ, +) for every ξ. (Both as quoted in the introduction of Bès and Choffrut, arXiv 1803.01418, read.)
- Choffrut, "Elementary Theory of Ordinals with Addition and Left Translation by ω": the first-order theory of (ω^ω, +, x ↦ ωx) is undecidable (as quoted there). Note: the function is ω·x, not ω^x; two search summaries had it wrong.
- Bès and Choffrut, same paper: the ∃*∀⁶ fragment for ordinals ω^{ω^λ} with multiplication alone is undecidable, by reduction from Hilbert's tenth problem. The reduction in section 3 of the note is of the same kind, for another language.
- Pakhomov, arXiv 1312.3002 (abstract only): elementary theories of notation systems for ω_n from reflection principles, another signature: decidable up to ω_3, undecidable from ω_4 on.
- Not found: a statement on one alternation for sums with ω^x. A short search only.

## Outposts, ranked

1. **Sums and ω^x with one alternation.** *Climbed: few, not decidable (sections 2, 3).*
2. **Sets closed under sums with a unit.** *Climbed: neither (section 4).*
3. **Sums and x ↦ ωx on ω^ω with one alternation:** the full theory is undecidable (Choffrut). Does one alternation suffice? First test: a row of coefficients c_i with c_{i+1} = c_i + n, said with universal quantifiers only.
4. **ω^x with order but without sums:** one increasing map with very regular gaps. Probably decidable; test: is the theory of (ε₀, <, ω^x) that of a sum of simple pieces?
5. **How low can the quantifiers go?** Four universal variables here, all bounded by one point. With one or two?
6. **A repaired form of "between":** allow "nothing between" only for common fixed points. Then the set is few and perhaps decidable again; it says how much one alternation is harmless.
