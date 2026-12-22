# W20 (FINAL ROUND) — Clean-Room Wilken 2021 §3.2 Crown Closure: Discharge `CoreRest42` for Full Unconditional Theorem 3.36 (`P ≃ TS`)

You are executing Round **W20** — the **FINAL ROUND** of our 20-round clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Campaign Finale Goal (`W20`):**
W1–W19 delivered 68 verified modules (22,016 lines, 1,001 theorems) and reduced **ALL five clauses of Theorem 3.36(1, 2, 3)** (`P ≃ TS` across all of `Ord`) to ONE SINGLE remaining obligation: **`CoreRest42`** (Def. 3.35 Case 4 with `n₀ > 0`, TS-membership + lift only, Wilken [59] Thm. 3.20 Case 4.2)!
Your primary mission in this final round is to **completely discharge `CoreRest42`** and export **unconditional `thm_3_36_full`** (plus individual named theorems `thm_3_36_acc`, `thm_3_36_2`, `thm_3_36_1`, `thm_3_36_3_iff`, `thm_3_36_3_cont`) via `thm_3_36_full_of_rest42`!

## Files NOT to touch
- Do **NOT** edit any W1–W19 files (`Wilken2021Hull.lean` through `Wilken2021Thm336Rest.lean`) or `lakefile.toml`.
- Create **ONLY** new modules with prefix `Wilken2021Thm336Final` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021Thm336Final.lean` and clean splits like `Wilken2021Thm336FinalReach.lean`, `Wilken2021Thm336FinalLexMax.lean`, `Wilken2021Thm336FinalLift.lean`) and `lanes/wilken2021/W20-thm336-close/REPORT.md`.

## Sources to read first
1. W19 report and exact `CoreRest42` interface (already built in `.lake/build/lib/lean`!):
   - `lanes/wilken2021/W19-thm336-core-rest/REPORT.md` (especially lines 97–141!)
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336Rest.lean` (`CoreRest42`, `thm_3_36_full_of_rest42`)
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336RestSk.lean`, `Wilken2021Thm336RestCase3.lean`, `Wilken2021Thm336RestCase3Lift.lean`, `Wilken2021Thm336RestCase4Lex.lean`, `Wilken2021Thm336RestCase4Zero.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021EvalCov.lean` (`CovPath`, `mts`, `maxCandidate_sublist`, `mts_shortest`)
2. All Wilken reference texts are in `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/`:
   - `2018-tracking-chains-revisited.txt` — lines 225–380 (Def 3.2–3.11, **Lemma 3.3, 3.7, 3.8**) and lines 546–605 (**Thm. 3.20 Case 4.2**).
   - `2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1580–1770 (Def 3.27–3.35, Lemma 3.29, 3.31, 3.32, Thm. 3.36, Def 3.37).
   - `2012-tracking-chains-of-varsigma2-elementarity.txt` (this is `[7]`, containing **Lemma 6.5** on `μ`-intervals / localization!).
   - `2018-pure-patterns-of-order-2.txt` (this is `[5]` / `[17]`, containing Lemmas 3.5, 3.14–3.17!).

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

Import `LogicUnity.CrossRepo.Wilken2021Thm336Rest`.

### Core Target: Prove `core_rest42 : ∀ l s, IsLamTS l s → CoreRest42 l s` and export `thm_3_36_full`!

Follow W19's clean 3-part breakdown of `CoreRest42` (notation: `n₀ > 0` pivot, `γ = γ_{n₀, m_{n₀}-1}`, `mts_γ(β₁) = (γ₁ = γ, γ₂, …, γ_m, β₁)`):

1. **Part 1 — Reachability of `mts_γ(β₁)` (Lemma 3.8 / 3.32) & `γ < β₁`:**
   - Prove `γ < β₁` always holds in Case 4.2 (`n₀ > 0`), so `hOp` takes its `mts` branch: `h = α↾_{n₀-1} ⌢ (γ₁, …, γ_{m-1}) ⌢ sk_{β₁}(γ_m)`.
   - Prove `ts_γ(β₁) = (α_{n₀}, …, α_n, β₁)` (for a non-final-block pivot: W17's `tsBase_step_single` gives `ts_γ(α_{n₀}) = (α_{n₀})`, then W19's `tsBase_step_of_single` applies in base `γ` along the singleton blocks after `n₀`; for a final-block pivot: `ts_γ(β₁) = (β₁)` directly).
   - Apply `muEdgeLoc_holds` in base `γ` to turn `ts_γ(β₁)` into a `CovPath` from `γ` to `β₁`, then `mts_shortest` yields `CovPath _ γ β₁ (mts _ γ β₁)`.

2. **Part 2 — TS-membership (`IsLamTS l r`):**
   - Interior localization points are epsilons (`eps_of_argD_ne_zero`).
   - Each edge satisfies `γ_{i+1} ≤ μ_{γ_i}` (with `μ` base-independent via `muBase_between`), and `γ ≤ μ_{α_{n₀-1}}` since `γ < α_{n₀} ≤ μ_{α_{n₀-1}}`.
   - Apply W19's `skAt_tracking` to conclude `IsLamTS l r`!

3. **Part 3 — The Lift (`tsExt (x * b) = p ++ [b]`) & Rejection at `γ₂, …, γ_m`:**
   - First check the `δ`-part rejection (`skAt_reject`), `γ₁` acceptance (`ts_γ(β₁)` has head `α_{n₀} ≤ μ_{α_{n₀-1}}`), divisibility (`case3_dvd`), and later MNF factors (`join_tail`).
   - **Key lemma needed for rejection at `γ₂, …, γ_m`:** for every `i ∈ {2, …, m}`, letting `β^i = ts^{γ_i}(β₁) = (β₁^i, …)`, we need **`β₁^i > μ_{γ_{i-1}}`**!
   - **Careful mathematical hint (check both routes!):**
     - Suppose for contradiction `β₁^i ≤ μ_{γ_{i-1}}`. Since `(γ_{i+1}, …, γ_m, β₁)` is a `MaxCandidate` above `γ_i`, W15's `maxCandidate_sublist` ALREADY gives **`β₁^i ≤ γ_{i+1}`**!
     - If `β₁^i = γ_{i+1}`, then `γ_{i+1} ≤ μ_{γ_{i-1}}`, IMMEDIATELY contradicting the least-index choice of `γ_i` in `mts`!
     - If `β₁^i < γ_{i+1}`, we get the 4-element `loc`-chain `γ_{i-1} < γ_i < β₁^i ≤ μ_{γ_{i-1}} < γ_{i+1} ≤ μ_{γ_i}` where `γ_i` and `β₁^i` are BOTH epsilon numbers in `(γ_{i-1}, μ_{γ_{i-1}}]` AND `γ_{i+1} ≤ μ_{γ_i} < γ_i^+`!
     - Check whether **Lemma 3.29(3) / [59] Lemma 3.7(3)** (`s ≤lex mts` for every `CovPath`) OR directly refuting that 4-element `loc`-chain via **`μ`-interval laminarity** (`[7]` Lemma 6.5 in `2012-tracking-chains-of-varsigma2-elementarity.txt`, `alphaPlus`, `max(E ∩ [0, μ])` from Lemma 3.14(c), or `muBase` monotonicity / `Wilken2021MuBase`) is cleaner!
     - Note: Check carefully whether Wilken's "lexicographically maximal" in Lemma 3.7(3) means **lex-maximal** (requiring `μ`-laminarity to rule out `(a₀, a₂, a₃)` beating `(a₀, a₁, a₃)`) — if you prove the `μ`-laminarity lemma (`a₀ < a₁ < a₂ ≤ μ_{a₀}` in `loc` with `a₁, a₂ ∈ E` ⇒ `μ_{a₁} ≤ μ_{a₀}`, or check its exact statement in `[7]` Lemma 6.5!), then BOTH Lemma 3.29(3) AND the rejection at `γ₂, …, γ_m` fall out cleanly!

4. **Export Full Unconditional Theorem 3.36:**
   - Prove `core_rest42` and plug into `thm_3_36_full_of_rest42` to export:
     - `thm_3_36_full`
     - `thm_3_36_acc` (`∀ s, IsExtTS s → Acc EvalCall s`)
     - `thm_3_36_2` (`∀ s, IsExtTS s → tsExt (evalO s) = s`)
     - `thm_3_36_1` (`∀ a, IsAddPrincipal a → evalO (tsExt a) = a`)
     - `thm_3_36_3_iff` (`∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)`)
     - `thm_3_36_3_cont` (continuity of `evalO` in the last entry)
   - **Bonus if `thm_3_36_full` closes with turns remaining:** Define **§3.3 Def. 3.37** (`nuTS`, `kappaTS` on `P`, `IsKappa`) in `Wilken2021Thm336FinalS33.lean` (imported by `Wilken2021Thm336Final.lean`) and prove their basic strict monotonicity / continuity / fixed-point properties directly from `thm_3_36_full`!

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on all new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021Thm336Final
  ```
- Append `#print axioms` for EVERY public theorem and confirm all print ONLY subsets of `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W20-thm336-close/REPORT.md`.
