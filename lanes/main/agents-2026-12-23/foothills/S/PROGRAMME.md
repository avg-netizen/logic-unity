# Region S: a calculus for the safe side (lane F, 26 December 2026)

Question: a short, natural list of axioms and rules that derives exactly the true statements of the safe language (region P). Details in `NOTE.md`.

| Statements | complete list? | Grade |
|---|---|---|
| ∀, about ε₀ with order, sums, ω^x | **linear order and eight axioms**, each independent | Lean; independence by hand, computer-tested |
| ∃∀, the same | the same list, with closed terms as examples | Lean |
| ∀, about ε_o, any o | the same with x ≤ ω^x; for finite o also "at most o fixed points" | Lean |
| ∀∃, about ε₀ | impossible for every computable list (Π₁-complete) | hand, on `mul_iff_two` and the theorem on Diophantine equations |
| k + 1 alternating blocks, first one ∃, k ≥ 1 | exactly as hard as Σ_k | hand |
| ∃, then any quantifiers over fixed points, plain terms, below ε_ω | **the list and four axioms on the order of the fixed points** | Lean |
| the same below ε_τ | the list and the first-order theory of the order type τ | hand |
| the same with φ_0, …, φ_{n−1} | the same with adapted axioms | sketch |
| the same with entries at one place | two schemes proposed | open |

## Landmarks

- Robinson's Q: proves every true ∃-statement about numbers. The list does the same one block higher.
- Pakhomov, arXiv 1312.3002v1 (read: sections 1–3 and 5, beginning of 4): in notation systems from reflection principles the border between decidable and undecidable is a function, not an ordinal, and it is the place where a point holds two orders of its entries (note, section 7).
- Choffrut, arXiv 2404.13661: finite list of equations for (ω^ω, +, x ↦ ωx); the nearest result found (note, section 9). A complete list for ordinals with ω^x was not found.
- Büchi, Siefkes: axiom systems for weak and full monadic logic of ordinals. From memory, not read.

## Outposts, ranked

1. **Exactly how hard is one alternation?** *Climbed: Σ₁ (section 1).*
2. **A list for plain terms.** *Climbed: eight axioms, complete and independent (sections 2–4).*
3. **Generators.** *Climbed for fixed points of ω^x and order type ω (section 5).*
4. **φ_0, …, φ_{n−1}** (near). Exact copies (`picture`) for the adapted list.
5. **Entries at one place** (middle). Are the two schemes of section 6 enough? First read Büchi and Siefkes 1983.
6. **Two orders in one point** (middle). *Formulated in section 8.* Open: for notation systems built from finite sums or words, is it the only reason for undecidability?
7. **Read** Doner and Tarski 1969 and the reflection calculus for a list of this kind (small).
