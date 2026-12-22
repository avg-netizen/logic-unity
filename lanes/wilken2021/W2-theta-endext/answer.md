I've formalized all of Wilken 2021 §2.1 that the brief asked for. The four new modules build, and the 74 new theorems all depend only on `propext`, `Classical.choice`, `Quot.sound`, with no `sorry`, `admit`, `native_decide` or warnings. The new modules are `Wilken2021Compare` (566 lines), `Wilken2021Segment` (207), `Wilken2021EndExt` (322) and `Wilken2021Limit` (237).

- **Comparison machinery:** Lemma 2.2(a), 2.3(c) (normal-form summands), 2.7 on all of `Tⁿₘ₊₁`, Cor 2.8, injectivity of `ϑⁿₘ`, Lemma 2.10(b,c,d) in Wilken's exact `α*` form, and 2.11(a,b). `α*` is defined from the hulls (as `star`), not from term syntax. That it equals Wilken's syntactic `max(Pⁿₘ\Ωₘ ∪ {0})` is only a reading argument, and Def 2.9 and Lemma 2.10(a) are not formalized.
- **Theorem 2.13 and Cor 2.14:** `Tⁿₘ ∩ Ωₘ₊₁ = θⁿₘ`, and every collapsed argument `ξ` in a hull satisfies `ξ < θⁿₖ₊₁`.
- **Lemma 2.15 and Cor 2.16:** `ϑⁿₘ` and `ϑⁿ⁺¹ₘ` agree, the hulls agree, `θⁿₘ < θⁿ⁺¹ₘ`, and `Tⁿₘ ⊆ Tⁿ⁺¹ₘ`. At the top level the agreement holds on all of `Ωₙ`, which is stronger than Wilken's `θⁿₙ₋₁` convention.
- **Def 2.17, Theorem 2.18, Cor 2.19, Conv 2.20:**
  - The limit function `thetaLim` is defined and well-defined.
  - `Tₘ = ⋃ₙ Tⁿₘ` and `Tₘ ∩ Ωₘ₊₁ = θₘ`.
  - `θⁿₘ` equals the nested term `ϑₘ(⋯ϑₙ(0)⋯)` exactly.
  - `oneInf = ⨆ₙ ϑ₀(⋯ϑₙ₊₁(0)⋯)`, and `TLim Ω 0 ∩ Ω₁ = oneInf`. This closes W1's open `[paper]` gap. For `τ = 1` it holds by instantiating `stdLadder`; I did not add a separate theorem for that.

Not done: Lemma 2.4 for `α > 0`, Lemma 2.6, and §2.1's material on term height and subterms (Defs 2.21–2.23, Lemma 2.26). None of these are needed for 2.13–2.19. I found no mathematical errors in §2.1.

**Next step for W3:** prove Lemma 2.26 for the limit functions (injectivity and the `α*` comparison for `thetaLim`). It should follow by carrying `theta_lt_theta_iff_star` through `thetaLim_eq_of_lt_dom` and `T_subset`. §2.2 uses that lemma throughout.

I wrote no files besides the four modules and `REPORT.md`, and ran no git commands. I also added a note to the build allow-list memory about which shell forms are refused. Everything is in `lanes/wilken2021/W2-theta-endext/REPORT.md`, including the exact statements and the verbatim axiom output.
