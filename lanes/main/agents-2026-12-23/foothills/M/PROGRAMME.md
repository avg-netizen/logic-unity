# foothills M: the smallest collapses. Map

Lane D, Claude Opus 5.6, 26 December 2026. Results: `NOTE.md`. Grades as in `../D/PROGRAMME.md`. General or finite systems only: no pattern systems, no tapes.

**The region.** A term system D can be closed under itself exactly if in it the greatest argument decides (`../J/NOTE.md`, section 4). Otherwise terms must be put back below by a rule that keeps part of the order. How large is the result for systems with finitely many constructors, and what decides it?

**Landmarks**

| Known | Source |
|---|---|
| Collapse ϑ of a dilator: arguments below the value, order kept if arguments stay below. The least one exists; "well-founded for every dilator" is equivalent to Π¹₁ comprehension | Freund, arXiv 1809.06759, 1809.06769, 1809.06774 [literature] |
| Trees with n binary labels in ascending order, sequences with gap condition: maximal order types | Uftring, arXiv 2507.21877; van der Meeren, Rathjen, Weiermann, arXiv 1411.4481 [literature, in part] |
| A monotone function of two arguments generates at most ε₀; more arguments pass Γ₀ and stay near the small Veblen ordinal | Schmidt 1979, de Jongh; quoted in arXiv 1411.4481 [literature] |
| Lexicographic path orders of finite signatures: supremum is the small Veblen ordinal; from arity 3 on as strong as the Veblen function of that many places, not for arity 2 | Schmidt; arXiv 0907.5527, Prop. 3.3.2 [literature] |
| Two unary symbols: total orders of terms have type ω, ω² or ω^ω | Martin and Scott 1997 [literature, abstract] |

**Outposts**

1. **When is the collapse well-founded? DONE [Lean].** Exactly if D keeps well-orders; for finite systems, if each constructor grows in each argument.
2. **Is there a ceiling? DONE [Lean for the comparison with trees; the rest in print].** The small Veblen ordinal, never reached.
3. **The first jump. DONE [Lean].** One constructor of two arguments: ω or ε₀. One comparison decides.
4. **The datum m. DONE, refuted [Lean].** Three arguments: y, x, z gives ε₀, x, z, y gives Γ₀, both with m = 2. Corrected rule for all k in `NOTE.md`, section 7 [hand, sketch].
5. **Two constructors. DONE [computed and hand].** Two of two arguments: ω, ε₀, φ₂(0), Γ₀. One of two and one of one: ω, ω^ω, ε₀, φ₂(0).
6. **Bounded arity, infinitely many constructors.** Is ϑ(Ω^ω) still a ceiling, if the constructors are ordered like ω? By labels in a well-order one expects jumps at ϑ(Ω^k·α), all below ϑ(Ω^ω) for small α. Small. Far.
7. **The rule for all finite systems. DONE [hand; upper bounds tested by program].** The ordinal is computed from the table: levels from the lowest up, each adds Ω^(m−1), m the number of records; only the bottom needs a closer look. No table without a decision. `NOTE.md`, section 10; `scratch/ordinal.py`.
8. **The corrected rule of section 7 in Lean, m = 2 for all k.** Medium. Near.
9. **The same sum with infinitely many levels.** If the constructors are ordered like an ordinal α and m stays bounded, the rule suggests φ at the transfinite sum of the Ω^(m−1). *First test:* levels ordered like ω, all F. Takes the place of the guess in 6. Medium. Near.
