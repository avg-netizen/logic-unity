I've finished §2.2 except Lemma 2.40, which is only partly proved, and §2.3 was not started. Two new modules, `Wilken2021FineLoc.lean` (1138 lines) and `Wilken2021Log.lean` (361 lines), build cleanly with no errors or warnings; all 102 new theorems show only `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit` or `native_decide`.

1. **Proved in Lean:** Lemma 2.30 (for `η > 1`), Def 2.34 (`ᾱ`), Lemmas 2.36 and 2.37 (all three claims), Def 2.38 (fine localization), Lemma 2.39, Lemma 2.41 and Def 2.42 (`ζ`). Proving Lemma 2.41 also gave the exact value of `ϑτ` at fixed-point level 0, which W3 had left open.
2. **Lemma 2.41 ("corrected 4.10") is right** for Wilken's `τ ∈ {1} ∪ E`. On a general ladder the third case must read `log τ + η` instead of `(−1+τ) + η`, and the restriction to epsilons `> τ` is essential.
3. **Paper discrepancies, edge cases only, each checked in Lean:**
   - Lemma 2.30 fails literally at `η ≤ 1`: the counterexample is `τ = 1, Δ = 0, η = 1`.
   - Lemma 2.37's `*`-equation fails at `τ = 1`: for `α = ε₁` and `ᾱ = ε₀`, `(Ω₁+1)* = 1` but `(Ω₁)* = 0`.
   - Lemma 2.37's membership dichotomy breaks down when `ᾱ = τ`; this one is a reading claim.
4. **Lemma 2.40 is open.** It reduces to a "gap" property: every `γ` between `β̄` and `β` has `β̄ ≤ γ̄`. That property is proved in Lean when `β̄ = βₙ₋₁`. The reduction from it to Lemma 2.40 is a paper argument, not Lean-checked. The case `β̄ = ϑτ(Δ+η')` is not proved.
5. **Next step for W5:** prove the gap property in that remaining case, then start §2.3 (`Parτ`, `Tτ[σ]`, base transformation `π`). The report gives a sketch for each step.

Two shell commands were refused (`sed -i` and a redirect to `/tmp`); I redid them with the Edit tool and a piped build, and neither wrote a file. Nothing was committed or deleted.

Files are in `lanes/wilken2021/W4-fine-loc-base` and `lean/LogicUnity/CrossRepo`:
- REPORT.md
- Wilken2021FineLoc.lean
- Wilken2021Log.lean
