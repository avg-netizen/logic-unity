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
| the same, but after ∃ all quantifiers run through generators, any number and order, plain terms | yes / yes | **yes / yes** (note, sections 8–10) | bound: Lean; procedure: hand |
| the same with one ∀ over generators and remainders of points | | few / **no** (section 11) | Lean |
| the same with entries of points at one quantified generator, finite sets of generators | | yes / yes (section 15) | hand, on Büchi's theorem |
| the same with entries at two quantified generators compared | | few / **no** (section 16) | Lean |
| one universal quantifier over points, plain terms | | few / yes (section 17) | hand, tested |
| two universal quantifiers over points, plain terms | | few / **no** (section 22) | Lean |
| quantifiers over generators, with the part of a point below a generator, plain terms | | few / **no** (section 23) | Lean |
| ε₀ with order and ω^x, no sums | | one structure / yes, the full first-order theory (section 19) | hand, sketch |
| ω^ω with sums and x ↦ ω·x | | one structure / **no** (section 12) | hand, short rows checked by computer |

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
3. **Sums and x ↦ ωx on ω^ω.** *Climbed: one alternation suffices for undecidability (section 12).*
4. **How low can the quantifiers go?** *Climbed: over generators any number is harmless with plain terms (section 9); over points one is harmless and two are too many (sections 17, 22). My earlier expectation "two are harmless" was wrong.*
5. **A repaired form of "between".** *Climbed: decidable, list completed in section 16.*
6. **"w is a summand of x".** *Climbed: safe, and exactly weak monadic logic over the generators in strength (section 15); two moving places are not safe (section 16).*
7. **The part of x below w in plain terms only, and generators hidden at any depth.** *Climbed: the first is not safe (section 23); the second is not safe for plain terms, and for given points only finite sets can be said (section 24).*
8. **∃-statements for sums with ω·x.** Equations such as t + s = ω²s + ω already have solutions of unbounded length. Decidable? *In print: yes (Choffrut, "Elementary theory of ordinals with addition and left translation by ω", Theorem 2, sketch). The same paper states that the Π₂ part is undecidable, so section 12 of the note is not new.*
9. **ω^x with order but without sums.** *Climbed: decidable (section 19, sketch).*

**State after the fourth climb:** the questions of this region are answered; the table in section 25 of the note is the result. What is left are further cases.

## What I would open next

1. **A calculus for the safe side** (near). The safe language has points, plain terms, quantifiers over generators, entries at one place. Give it a finite list of axioms and rules and prove that it derives exactly the true statements for a given order type of generators. The decision procedure says that this is possible; whether the rules can be short and natural is the question.
2. **How hard is one alternation exactly?** (near) The true ∃∀-statements of ε₀ lie between Σ₁ and Σ₂ of arithmetic. If they are Σ₂-complete, one alternation about ε₀ is as strong as its form allows; if they are Σ₁, every true one has a witness that can be checked, which would be a surprise.
3. **The same test on other notation systems** (far). Pakhomov (abstract only) has notation systems from reflection principles whose elementary theories are decidable up to one level and undecidable from the next. Is the first undecidable level the first at which a point holds a map and not only a set? Published, general structures only.
