I finished §2.2 through Lemma 2.35 (the brief's minimum target), all checked in Lean. The three new modules build with no errors, no warnings and no `sorry`, and all 112 `#print axioms` lines show only `[propext, Classical.choice, Quot.sound]`.

- **`Wilken2021LimCompare.lean`** (474 lines): defines `starLim` and proves it is the same for every large enough system `n`. It proves Lemma 2.26 for the limit functions `thetaLim`: values in `P ∩ [Ωₘ, Ωₘ₊₁)`, injectivity across levels, `α* < ϑ(α)`, and the comparison. It also proves the unique principal decomposition of `TLim`, and Lemma 2.29 (`ϑₘ(Δ+η)` is an epsilon number above `Ωₘ` iff `Δ > 0`).
- **`Wilken2021Subterm.lean`** (491 lines): a subterm relation on ordinals that stands in for Wilken's term syntax (Def 2.23). It proves:
  - membership in the parameter hull can be read off the subterms (`mem_K_iff`);
  - W2's semantic `star` is exactly Wilken's `α*ₘ = max(Pₘ(α) ∪ {0})` (Remark 2.25.3 and Def 2.23). W2 had left this as an unproved reading claim.
- **`Wilken2021Localization.lean`** (598 lines): Lemma 2.31; Def 2.32 (the localization sequence is well defined and terminates); Lemma 2.33 (a), (b) and (c); and Lemma 2.35 (localizations compare lexicographically).

**Not done:**
- Lemma 2.4 is only proved as bounds (`ω^ξ ≤ ϑₘ(ξ) ≤ ω^(Ωₘ+ξ+1)`), which is all Lemma 2.29 needs. The exact form is open.
- Lemma 2.30 and the whole fine-localization block (Def 2.34 through Def 2.42) were not attempted.
- Term height and `Parτ` were not formalized.

**Differences from the paper:**
- My subterm relation splits parameters below τ into their summands and omits partial sums. That changes nothing for `Pₘ` or `α*`. It does matter for `Parτ` in §2.3, so W4 will need to handle it.
- Several lemmas hold on larger domains than Wilken states.
- I found no mathematical error in §2.2 up to Lemma 2.35.

**Next step for W4:** prove Lemma 2.30. Both Def 2.34 (`ᾱ`) and Def 2.42 (`ζ`) depend on it. The report sketches the proof using the lemmas already in place.

No other files were touched. One shell command (a build redirected to a temp file) was refused; I reran it as a plain piped build, which wrote nothing. I also updated the build allow-list memory note with what worked this session.

Files are in `lean/LogicUnity/CrossRepo/`:
- Wilken2021LimCompare.lean
- Wilken2021Subterm.lean
- Wilken2021Localization.lean

The report, with exact statements and the verbatim axiom output, is in `lanes/wilken2021/W3-localization/REPORT.md`.
