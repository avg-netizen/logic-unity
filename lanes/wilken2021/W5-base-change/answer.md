All of §2.2 now compiles in Lean: Lemma 2.40 is proved (`lemma_2_40`, `α < β ↔ FineLexLT Ω α β`), closing W4's open gap case (the gap property when β̄ > βₙ₋₁, both sub-cases) and adding uniqueness of the NF split (`IsLastSplit.unique`, `lastSplit_eq`).

§2.3 got as far as Lemma 2.44. π_{σ,τ} is defined (Def 2.43, with `Par` and `Tτ[σ]`), and its domain is proved to be exactly `Tτ[σ]`. From Lemma 2.44, Lean-checked:
- it is an order isomorphism onto `Tσ` (for σ ≤ τ) and is additive on its whole domain;
- it commutes with ϑₖ, with `*`, and with τ-localization, and preserves parameters;
- the inverse is π_{τ,σ}, and composition works as expected.

None of this needs the two ladders to agree above level 0.

**Discrepancy found (hand calculation, not Lean-checked):** for σ = 1, π does not commute with `·̄` or with ζ. Take τ = ε₀, α = ϑτ(ϑτ(Ω₁) + τ):
- **ζ:** π(ζ^τ_α) = 1, but ζ of π(α) is 0.
- **bar:** π(ᾱ) = ε₀, but the bar of π(α) is ω^{ε₀+1}.

Lemma 2.44 claims ζ-commutation for σ = 1, which this contradicts; the bar part is Lemma 2.50(2). Both should be read with σ ∈ E (the brief's "π ∘ log" commutation also fails at σ = 1). The REPORT has the details.

**Still open:**
- Commutation with `·̄`, the fine localization and ζ for σ ∈ E.
- Everything from Def 2.45 on (ι, λ, Lemmas 2.46–2.51, the translation maps) was not started.

**Build:** four new modules (1,618 lines, 86 theorems) compile with no errors or warnings, no `sorry`/`admit`/`native_decide`, and every `#print axioms` is `[propext, Classical.choice, Quot.sound]`. W1–W4 and `lakefile.toml` are untouched; nothing was committed or deleted.

**Next step for W6:** prove that π commutes with `·̄` and ζ when σ ∈ E. The REPORT lists the five transfer steps; fine localization then follows by induction.

Files are in `lean/LogicUnity/CrossRepo/`:
- Wilken2021FineLex.lean
- Wilken2021BaseChange.lean
- Wilken2021BaseAdd.lean
- Wilken2021BaseLoc.lean

The report is `lanes/wilken2021/W5-base-change/REPORT.md`.
