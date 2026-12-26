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
4. **The datum m.** One constructor of k arguments: does the number m of arguments that are greater than all arguments compared before them decide the size? *First test:* three arguments, m = 2: exactly ε₀? *Yes:* the size is read off D(Ω) = Ω^m. Medium. Near.
5. **Several constructors, not stacked.** Two constructors of two arguments whose terms are mixed: which types occur between ε₀ and Γ₀? *First test:* all comparison tables of two such constructors, by program. *Yes (a short list):* a finite table of jumps. Medium. Near.
6. **Bounded arity, infinitely many constructors.** Is ϑ(Ω^ω) still a ceiling, if the constructors are ordered like ω? By labels in a well-order one expects jumps at ϑ(Ω^k·α), all below ϑ(Ω^ω) for small α. Small. Far.
