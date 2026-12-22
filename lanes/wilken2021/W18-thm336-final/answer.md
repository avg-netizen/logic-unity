Full unconditional Theorem 3.36 is **not** closed this round. It is now reduced in Lean to one explicit obligation, `CoreRest`, which covers Def 3.35 cases 3 and 4 only. `thm_3_36_full_of_rest` proves that `CoreRest` gives all of 3.36: termination of `o` on all of `TS`, (1), (2), and both halves of (3).

The build target `lake build LogicUnity.CrossRepo.Wilken2021Thm336` completes with 0 errors and 0 warnings in the six new files. There are 52 `#print axioms` lines:
- 51 print `[propext, Classical.choice, Quot.sound]`;
- `snoc_of_ne` prints `[propext, Quot.sound]`, a subset of those.

There is no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`. Only new `Wilken2021Thm336*` files plus the report were written; there was no git activity and nothing was deleted.

**Audit [paper].** W15's `evalO`, `hOp`, `sk`, `mts` and `lSeq` match Def 3.33–3.35 in every case, so I found no bug.
- **Termination gap:** W15's termination argument needs a uniform bound on sequence lengths (the paper's `ht(α₁)+1`), and nothing in Lean proves that bound.
- **Out-of-domain `mts`:** W15's `mts` can "reach" its target through a non-µ edge outside the paper's domain. So in case 4, showing that `h` lands in `TS` genuinely needs full Lemma 3.32.

**Closed in Lean:**
- **Termination without the length bound:** `lamTS_acc` proves that `<lex` is well-founded on every `λ-TS`. Every call of `o` goes `<lex`-down, so termination falls out of the same induction as 3.36(2).
- **The induction itself:** `thm_3_36_of_steps` runs it, and the shape obligations for cases 2 and 3 are proved (`hOp_shape`, `step_case2`, `step_case3`).
- **Case 2 in full:** `core_case2` proves that `ts` inverts Def 3.35 case 2 on all of `TS`. This also closes the band W17 left open (`γ < α < γ^ω` with `α/γ > γ`). `thm_3_36_2_snoc_case2` and `thm_3_36_1_snoc_case2` give unconditional propagation of 3.36 along case 2.

**Still open (`CoreRest`):**
- **Case 3:** showing `h` lands in `TS` (should follow from the `sk` definition alone) and the lift back through `ts` (needs inverting `sk`).
- **Case 4 with `n₀ = 0`:** a change of base along singleton blocks, the converse of W17's `tsBase_step_single`.
- **Case 4 with `n₀ > 0`:**
  - showing `h` lands in `TS` needs full Lemma 3.32;
  - the `<lex` step needs only a per-block bound;
  - the lift is the critical-index argument of Thm 3.20 in [59].
- **Def 3.37 (the bonus):** not started.

The most tractable next steps are case 3's `TS` membership and the case-4 `<lex` bound. The full report, with the remaining-work list, is at `lanes/wilken2021/W18-thm336-final/REPORT.md`.
