# foothills J: systems over every well-order. Map

Lane D, Claude Opus 5.6, 26 December 2026. Results: `NOTE.md`. Grades as in `../D/PROGRAMME.md`. No pattern systems, no tapes: systems here are general or small.

**The region.** In place of one notation system, take the same system D over an arbitrary linear order X. D(X) is built uniformly: an order embedding of X in Y gives one of D(X) in D(Y). Such D are Girard's *predilators*; those that keep well-orders are *dilators*. Three questions: where must one test that D is a dilator; what does "D(X) is a well-order for every well-order X" say; can D(X) be counted relative to X.

**Landmarks**

| Known | Source |
|---|---|
| A predilator is determined by its values on finite orders; "D is a dilator" is Π¹₂-complete | Girard; quoted in arXiv 2404.06872, 2406.03801 [literature] |
| The least X where a computable predilator breaks down can be any computable ordinal, and ω₁^CK; the supremum is δ¹₂ | arXiv 2406.03801, Example 4.2, Prop. 4.3 [literature] |
| "X well-ordered ⇒ D(X) well-ordered" is equivalent to: ACA₀ for ω^X, ACA₀⁺ for ε_X, ATR₀ for φ_X(0), "each set is in an ω-model of ATR" for Γ_X | Girard, Hirst; Marcone and Montalbán; Friedman, Rathjen, Weiermann; surveys arXiv 2010.12453, 1405.4485 [literature, abstracts] |
| Π¹₁ comprehension: every dilator has a well-founded Bachmann–Howard fixed point | Freund [literature] |
| Each Π¹₂-sound T has a dilator of its Π¹₂ consequences, with value \|T + WO(α)\| at computable α | Aguilera and Pakhomov, arXiv 2109.11652 [literature] |

**Outposts**

1. **Where to test. DONE [Lean].** *Conjecture:* X = ω is enough for finitely many constructors. *First test:* one constructor with two arguments. **Refuted**; the right bound is ω + (k − 1) for arity k, and there is a finite criterion.
2. **What |T| does not see. DONE [sandbox].** Which statements "for every well-order X above A, …" can be added to T without changing |T|? All of them, if A is as long as |T|.
3. **Relative counts. DONE [sandbox].** Which laws of `saturation` survive for X from outside? All; only the start uses that X is well-ordered.
4. **Systems closed under themselves. DONE [Lean; strength by hand].** Is E(X) = X + D(E(X)) well-founded for every well-order X? Exactly if D keeps well-orders and the greatest argument decides (Girard's flowers). For finitely many constructors this is a finite check, and E(α) is α + c, α·ω or α^ω.
5. **Infinitely many constructors of bounded arity.** ω·k is enough; is it needed? *First test:* arity 4, two moving blocks that are both necessary. *Yes:* infinitely many constructors cost a factor; *no:* ω + (k − 1) always. Small. Far.
6. **Uniform proofs. DONE [hand].** If "X well-founded ⇒ D(X) well-founded" is provable for each computable X, is it for every X? No, even if D(α) < |T + WO(α)| for all α.
7. **Bounded arity, infinitely many constructors, closed.** Does E(α) stay near α^ω above some ordinal that depends on D only? *First test:* one constructor of two arguments for each n. *Yes:* ε-numbers need unbounded arities. Small. Far.
8. **Natural embeddings between finite systems.** Decide whether D(α) ≤ E(α) for all α, and whether D embeds naturally in E. The second is a finite search, the first differs from it (`NOTE.md`, section 5). *Yes:* the gap of section 5 becomes computable in small cases. Small. Far.
