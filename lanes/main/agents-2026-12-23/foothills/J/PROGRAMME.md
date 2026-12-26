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
4. **Finite systems closed under themselves.** Take a finite system D that keeps well-orders, and the least system E with E(X) = X + D(E(X)). Is E a dilator, and is its strength read off the blocks of D? *First test:* D(X) = X·X. *Known nearby:* sums and collapses as fixed points of dilators (Freund). *Yes:* the criterion of 1 gives strength without an analysis. Medium. Far.
5. **Infinitely many constructors of bounded arity.** ω·k is enough; is it needed? *First test:* arity 4, two moving blocks that are both necessary. *Yes:* infinitely many constructors cost a factor; *no:* ω + (k − 1) always. Small. Far.
6. **Uniform proofs.** If D(X) is provably well-founded for each computable X, is "for every X" provable? Expected no, by 2. Small, perhaps already in the literature.
