W17 closed Lemma 3.22 in full and Lemma 3.31. **Theorem 3.36 is still not closed**: it now holds for every multiplicative principal and is reduced to one open case.

**Verification:** the required `lake build LogicUnity.CrossRepo.Wilken2021TSBijection` completes with 0 errors and 0 warnings in the four new files. There are 52 `#print axioms` lines, one per public theorem, and all print `[propext, Classical.choice, Quot.sound]`. The new files contain no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`. No earlier file or `lakefile.toml` was touched, and no git commands were run.

**[Lean] Lemma 3.22, full** (`Wilken2021TSBijectionMono`):
- `lemma_3_22_full` covers all of P with no conditions. Corollaries `tsExt_strictMono`, `tsExt_injective` and `tsExt_lex_iff` make `ts` strictly `<lex`-increasing and injective on all of P.
- The brief's suggested invariant (`i₀(β₁) ≥ i₀(β)`) is true but not enough on its own. Later factors can push the insertion back to position `i₀`, and from then on the tail has to be compared in base `α_{i₀}`. The proof handles this with:
  - a translation lemma (`tsJoin_shift`), which redoes the insertion in base `α_{i₀}` using `muBase_between`;
  - a factor lemma (`tsBase_mul_factor`);
  - the induction hypothesis at β in base `α_{i₀}`.

**[Lean] Lemma 3.31** (`Wilken2021TSBijectionHat`):
- `lemma_3_31_1`: β̂ ≤ α̂.
- `lemma_3_31_2`: λ^τ_α < α̂, from `mu_normal` and multiplicative closure of α̂.
- `hatOp_base_indep`: the base of β̂, which the paper leaves implicit, makes no difference.

**Theorem 3.36:**
- **[Lean] On every multiplicative principal** (`thm_3_36_mult`): `o(ts α) = α`, the evaluation terminates, and `ts(o(ts α)) = ts α`, in every υ-segment. Every evaluation block turns out to be a singleton, so this is case 4 of Def. 3.35 with n₀ = 0.
- **[Lean] Closed under Def. 3.20.2.1 joins** (`thm_3_36_join21_seg`), through Def. 3.35 case 2.
- **[Lean] Logical structure:** with 3.22 settled, (2) ⟹ (1), and (2) ⟺ (1) plus `ts` being onto TS. (2) alone also gives both halves of (3): strict monotonicity and continuity.
- **[open] Insertions (Def. 3.20.2.2).** These are Def. 3.35 case 3 and case 4 with n₀ > 0. They need the `hOp`/`sk`/`mts` facts (full Lemmas 3.29 and 3.32), plus surjectivity of `ts` onto TS.
- **[open] Core(R₂) slice.** I found no shortcut for P ∩ [1, oneInf stdΩ]. It needs the same insertion step, so Milestone 1 is not yet unblocked by this round.

The report also flags one band not yet covered: γ < α < γ^ω with α/γ > γ. It needs an `mnfHead` bound that isn't in Lean yet. Def. 3.37 is not started.

Files are in `lean/LogicUnity/CrossRepo/`:
- `Wilken2021TSBijectionMono.lean`
- `Wilken2021TSBijectionHat.lean`
- `Wilken2021TSBijectionEval.lean`
- `Wilken2021TSBijection.lean`
- report: `lanes/wilken2021/W17-thm336-close/REPORT.md`
