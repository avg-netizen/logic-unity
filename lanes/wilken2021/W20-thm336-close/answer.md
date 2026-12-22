Unconditional Theorem 3.36 is still not proved. The whole of `CoreRest42` is now in Lean except one step: the rejection at `γ₂,…,γ_m`. I didn't create the names `thm_3_36_full`, `thm_3_36_acc` and so on, because they would have been conditional. The exports are `thm_3_36_full_of_reject`, `…_of_lexMax` and `…_of_crux`, plus the five clauses as `…_of_reject`.

**Proved without extra assumptions, on all of λ-TS:**
- **Part 1, reachability:** `mts_γ(β₁)` reaches `β₁`. For a chain pivot `ts_γ(β₁) = (α_{n₀},…,αₙ,β₁)`, and for a final pivot it is `(β₁)`.
- **Part 2, TS-membership:** `case42_lamTS` shows `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS`.
- **Part 3, the lift, except the rejection:** this covers the `δ`-part rejection, the exclusion of Def. 3.20.2.1, divisibility, acceptance at `γ₁`, the merge of `β₂,…,β_k`, and the `tsExt` segment bookkeeping.

**The one open step.** I proved in Lean that each of these three statements is enough for all five clauses of 3.36:
- `MtsRejectAll`: the rejection itself.
- `MtsLexMaxAll`: the paper's Lemma 3.29(3), that `mts` is the lexicographically maximal µ-covering. This is the paper's own argument, now checked in Lean.
- `MuCruxAll`: the hint's second route, as a four-point statement about µ and `ts`. With it, the equality sub-case `β₁^i = γ_{i+1}` needs no assumption. Only the configuration `γ_{i-1} < γᵢ < β₁^i ≤ µ_{γ_{i-1}} < γ_{i+1} ≤ µ_{γᵢ}` depends on `MuCrux`.

**Informal analysis (not checked in Lean):**
- The paper calls Lemma 3.7(3) "immediate", but it isn't. Lex-maximality doesn't follow from how `mts` is defined; it amounts to ruling out that four-point configuration.
- The brief's laminarity in its short form, `β ∈ E ∩ (γ, µ_γ] ⇒ µ_β ≤ µ_γ`, looks false. A hand calculation with ϑ/ι gives `µ_β > µ_γ` in a case with no epsilon in `(β, µ_γ]`. That example doesn't touch the brief's fuller version with the extra point `a₂`.
- My attempt to actually build the four-point configuration ran into contradictory constraints on the coefficients. That suggests the paper is right, but proving it would need the ϑ/ι machinery applied to µ at two different bases.

**Verification:**
- The build command from the brief completes successfully, with 0 errors and 0 warnings in the six new files.
- There are 59 `#print axioms` lines, one per public theorem, and all are subsets of `[propext, Classical.choice, Quot.sound]`.
- There is no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.
- No W1–W19 file or `lakefile.toml` was edited, no git command was run, and nothing was deleted.

The §3.3 bonus (Def. 3.37) wasn't started, because it depended on the full theorem closing. The best next target is `MuCrux`, and `thm_3_36_full_of_crux` is the plug-in point. I also added this round's Lean pitfalls to the build-notes memory file.

Files are in `lean/LogicUnity/CrossRepo/`:
- `Wilken2021Thm336Final.lean`
- `Wilken2021Thm336FinalReach.lean`
- `Wilken2021Thm336FinalLift.lean`
- `Wilken2021Thm336FinalCase.lean`
- `Wilken2021Thm336FinalLexMax.lean`
- `Wilken2021Thm336FinalCrux.lean`

The report, `REPORT.md`, is in `lanes/wilken2021/W20-thm336-close/`.
