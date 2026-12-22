# W20 — Theorem 3.36: `CoreRest42` (Def. 3.35 case 4.2)

Session 2026-12-16 (Opus 5.5). This was the final round.

## Outcome

**Full unconditional Theorem 3.36 is still not proved.** There is no unconditional
`thm_3_36_full`, `thm_3_36_acc`, `thm_3_36_1`, `thm_3_36_2`, `thm_3_36_3_iff` or
`thm_3_36_3_cont`. These names were not used for conditional results.

### What W20 closed in Lean

W20 proved everything in `CoreRest42` except one statement: the rejection at `γ₂,…,γ_m` in the
scan of Def. 3.20.2.2. All the following hold on all of `λ-TS`, with no extra hypothesis.

- **[Lean] Part 1, reachability.** `mts_γ(β₁)` reaches `β₁`.
  - For a chain pivot, `ts_γ(β₁) = (α_{n₀},…,αₙ,β₁)`.
  - For a final pivot, `ts_γ(β₁) = (β₁)`.
  - `mts = (γ,…,γ_m)⌢(β₁)` continues every reference chain ending in `γ`, and `β₁ ≤ µ_{γ_m}`.
- **[Lean] Part 2, TS-membership.** `case42_lamTS`: `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS`.
- **[Lean] Part 3, the lift, except the rejection.** All of the following are proved:
  - the `δ`-part rejects;
  - Def. 3.20.2.1 is excluded by the maximality of `sk`;
  - `β₁` divides the last factor of `x`;
  - `γ₁` accepts with candidate `ts_γ(β₁)`;
  - the later MNF factors `β₂,…,β_k` merge;
  - the `tsExt`/segment bookkeeping goes through.

### The one open statement, and two sufficient conditions for it

All three statements below are proved, in Lean, to give all of Theorem 3.36.

| hypothesis | content | reduction (Lean) |
|---|---|---|
| `MtsRejectAll` | `head ts^{γᵢ}(β₁) > µ_{γ_{i-1}}` for `2 ≤ i ≤ m`, wherever `mts_γ(β₁)` reaches `β₁ ∈ M` | `core_rest42_of_reject`, `thm_3_36_full_of_reject` |
| `MtsLexMaxAll` | Lemma 3.29(3) of [Wilken 2021] (= [59] L. 3.7(3)): `mts_γ(β)` is the `≤lex`-maximal µ-covering | `rejectAll_of_lexMaxAll`, `thm_3_36_full_of_lexMax` |
| `MuCruxAll` | four points: for `c < y ≤ µ_c` (in `E`) and `w ∈ P ∩ (y, µ_y]`, if `head ts^y(w) ≤ µ_c` then `w ≤ µ_c` | `rejectAll_of_crux`, `thm_3_36_full_of_crux` |

- `rejectAll_of_lexMaxAll` is the paper's own argument, now checked.
  - If `β₁^i ≤ µ_{γ_{i-1}}`, then `γ↾_{i-1}⌢ts^{γᵢ}(β₁)` is a `CovPath` from `γ` to `β₁`.
  - That path is `>lex mts`.
  - The step that took real work is that `ts^{γᵢ}(β₁)` lies in the `γ`-localization of `β₁`.
    This is `maxCand_extend`, via `muEdgeLoc_holds` and `loc_loc`.
- `rejectAll_of_crux` follows the brief's second route.
  - W15 `maxCandidate_sublist` puts the `mts` tail `(γ_{i+1},…,β₁)` inside `ts^{γᵢ}(β₁)`.
  - So `ts^{γᵢ}(γ_{i+1})` has the same first entry. This uses Lemma 3.21(2).
  - Then `MuCrux` gives `γ_{i+1} ≤ µ_{γ_{i-1}}`. That contradicts the least-index choice of `γᵢ`
    in `mts_γ(γ_{i+1})` (`mts_prefix`, `mts_last_iff`).
  - The sub-case `β₁^i = γ_{i+1}` is therefore unconditional. Only the configuration
    `γ_{i-1} < γᵢ < β₁^i ≤ µ_{γ_{i-1}} < γ_{i+1} ≤ µ_{γᵢ}` needs `MuCrux`.
- `thm_3_36_2_snoc_case42` is the local, inductive form.
  - It assumes Thm. 3.36(2) and termination at `h`, plus `MtsRejectAll`.
  - It concludes them at `α⌢β`.

## [paper] Analysis of the open step (informal, not verified)

- **"Immediate" is too strong.**
  - [59] proves Lemma 3.7(3) with "immediate consequences of the definitions".
  - But `mts` picks, from the top, the least-index µ-parent. Lexicographic maximality from the
    left does not follow from the definitions.
  - It is equivalent in use to excluding the four-point configuration above (the
    `MuCrux`/`reject_of_lexMax` analysis).
- **The brief's laminarity, as literally stated, looks false.** The statement checked here is
  `β ∈ E ∩ (γ, µ_γ] ⇒ µ_β ≤ µ_γ`, without the extra point `a₂`.
  - Hand calculation with Wilken's ϑ/ι:
    - take `γ = ϑ(Ω₁·λ)` with `ι_{γ}(λ) = β = ϑ^γ(Ω₁·B)`;
    - then `µ_γ ∈ {β, β·ω}`;
    - but `µ_β = ω^{ι_β(B)}` can be much larger.
  - This example has no epsilon in `(β, µ_γ]`. So it does not refute the brief's form with
    `a₂ ∈ E ∩ (a₁, µ_{a₀}]`, `a₁ ∈ loc(a₂)`.
- **A direct attempt to build the four-point configuration failed.**
  - `β < γ⁺` needs the `Ω₂`-coefficient `W` below the coefficient of `z`.
  - `z ≤ µ_β` needs it above.
  - This suggests the configuration is excluded by the coherence of `ι_γ` and `ι_β`, which
    would make `MuCrux`, and so the paper, correct.
  - It is a heuristic only. Proving it needs the ϑ/ι machinery of W2–W11 (`lemma_3_10`,
    `BT`/`baseT`, `iotaT`), applied to `µ` at two different bases.

## Files

All files are new. No W1–W19 file and no `lakefile.toml` were touched. No git operation was
run and nothing was deleted.

| module (`lean/LogicUnity/CrossRepo/`) | lines | content |
|---|---|---|
| `Wilken2021Thm336FinalReach.lean` | 265 | `loc_pos_eps`, `CovPath` shape (`covPath_last`, `covPath_ref`, `mts_split`), `refEnd_suffix`/`_rebase`/`_muWalk`, `pivot_facts`, `reach_cov` |
| `Wilken2021Thm336FinalLift.lean` | 330 | `MtsReject`, `reject_scan`, `ts42`, `lift42_base`, `join_after`, `core42_of_data` |
| `Wilken2021Thm336FinalCase.lean` | 570 | `case42_shape`, `evalBlocks_seg`, `range_filter_getLast`, `case42_final`, `case42_chain`, `core42_split`, **`case42_lamTS`**, `core_rest42_of_reject` |
| `Wilken2021Thm336FinalLexMax.lean` | 237 | `MtsLexMax`, `locList_sub`, `maxCand_extend`, `reject_of_lexMax` |
| `Wilken2021Thm336FinalCrux.lean` | 330 | `MuCrux`, `mts_prefix`, µ-walk lemmas, `walk_in_loc`, `reject_of_crux` |
| `Wilken2021Thm336Final.lean` | 126 | umbrella: `thm_3_36_full_of_{reject,lexMax,crux}`, five `…_of_reject` clauses, `thm_3_36_2_snoc_case42` |

Total: 1,858 lines and 59 public theorems.

## Verification

- `lake build LogicUnity.CrossRepo.Wilken2021Thm336Final` gave
  `Build completed successfully (3772 jobs)`.
- The six W20 files produce **0 errors and 0 warnings**. This was checked with
  `grep -E "^(warning|error): LogicUnity/CrossRepo/Wilken2021Thm336Final"`.
- There are **59** `#print axioms` lines, one per public theorem.
  - All 59 are subsets of `[propext, Classical.choice, Quot.sound]`.
  - `range_filter_getLast`, `take_succ_eq` and `head_append_cons` print `[propext, Quot.sound]`.
- A grep of the new files finds no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.

## Not done

- **[open]** `MtsRejectAll`, or either of its sufficient conditions `MtsLexMaxAll` and
  `MuCruxAll`. Proving one of them is the only thing left for unconditional Theorem 3.36.
- **Bonus §3.3 (Def. 3.37, `nuTS`/`kappaTS`).** Not started, because the full theorem did not
  close. It could be built on `thm_3_36_full_of_reject` as a conditional development.

## Notes for a successor

- The target is `MuCrux τ` for `IsE1 τ`. It is the smallest statement and involves only `µ` and
  `ts`.
  - A good route is to prove the µ-laminarity `c < y < u ≤ µ_c`, `u ∈ E`,
    `y ∈ loc(u) ⇒ µ_y ≤ µ_c` at the level of `muOp`/`iotaT`.
  - Then show `y ∈ loc(head ts^y(w))`. One option is `muEdgeLoc_holds` once `head ≤ µ_y`.
- Plug-in point: `thm_3_36_full_of_crux` (or `_of_lexMax`, `_of_reject`).
