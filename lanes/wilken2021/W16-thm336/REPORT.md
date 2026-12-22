# W16 — §3.2 closure: Lemma 3.21 (full), Lemma 3.22 (partial), Theorem 3.36 (structure + instances)

Session 2026-12-16 (Opus 5.5). Outcome in one line: **Lemma 3.21 is closed. Theorem 3.36 is not.**
Lemma 3.22 is proved whenever `γ ∈ M ∪ [τ, τ^ω]`, for any `α < γ`, and lifted to Def. 3.24 on `M`.
Thm 3.36(2)/(3) are derived from the remaining obligations. Thm 3.36(1)/(2) are proved unconditionally only on
three explicit sub-regions.

## Files (new only; no W1–W15 file or `lakefile.toml` touched; no git operations)

| module | lines | content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021TSIsoSound.lean` | 494 | full Lemma 3.21, `tsExt ∈ TS` |
| `lean/LogicUnity/CrossRepo/Wilken2021TSIsoMono.lean` | 199 | Lemma 3.22 on `M ∪ [τ, τ^ω]` |
| `lean/LogicUnity/CrossRepo/Wilken2021TSIsoPersist.lean` | 233 | prefix persistence under insertion; 3.22 for `γ ∈ M ∪ [τ,τ^ω]`, any `α` |
| `lean/LogicUnity/CrossRepo/Wilken2021TSIsoSeg.lean` | 246 | Lemma 3.22 transported to Def. 3.24 (`tsExt`) |
| `lean/LogicUnity/CrossRepo/Wilken2021TSIso.lean` | 443 | Thm 3.36: conditional parts + unconditional instances (umbrella) |

## Verification

- `lake build LogicUnity.CrossRepo.Wilken2021TSIso` (which imports the other four) gave `Build completed successfully (3749 jobs)`.
  It produced **0 errors and 0 warnings** in the five new files.
- **37** `#print axioms` lines, one per public theorem. Every one prints `[propext, Classical.choice, Quot.sound]`.
- The new files contain no `sorry`, `admit`, `axiom`, `native_decide` or `set_option` (checked by grep).

## [Lean] Lemma 3.21 — closed (`Wilken2021TSIsoSound`)

W14's `doInsert` is `private`, so its helper block is re-hosted verbatim and kept private. The same is done for the
localization helpers `locStart`, `locExtend` and `refLoc` from `TSCover`. The W14 outer strong induction is then
completed with the invariant `Inv t a`: `Tracking ∧ BoundedEnd ∧` transport of the last split `q` of `log a` to the
final entry. In the bar step, `endDvd` makes `Eligible`'s first disjunct (`b ≤ x ∧ q ∣ log x`) hold every time.

- `tsBase_mem_TS : IsE1 t → IsAddPrincipal a → t ≤ a → a < infOp t → IsTS t (tsBase t a)`
- `tsExt_mem_ExtTS : IsAddPrincipal a → IsExtTS (tsExt a)` (for every `α ∈ P`)
- `lemma_3_21_full` proves membership in `TS` and clauses (1)–(4):
  - (1) is W12's `lemma_3_21_1`.
  - (2) is phrased through `IsLastSplit w q (log α)`: the last MNF factor of `α` is `ω^q`, and `αₙ ∈ P ∩ [ω^q, α]`
    has `log αₙ =NF w' + q`. This is stronger than the paper because it does not need `α ∉ M`.
  - (3) the prefix is a strictly increasing run of epsilon numbers in `(τ, α)`.
  - (4) every edge has `αᵢ₊₁ ≤ μτ_{αᵢ}`, and if `αᵢ < αᵢ₊₁` then `(τ, α₁,…,αᵢ₊₁)` is a sublist of `locList τ αᵢ₊₁`.
    This is stronger than the paper, which leaves out `τ`.
- Public helpers: `tsBase_bounded`, `tsBase_head_ge`, `tsBase_mult_head`.

## [Lean] Lemma 3.22 — proved on `M ∪ [τ, τ^ω]` (`Wilken2021TSIsoMono`, `Wilken2021TSIsoSeg`)

- `tsBase_prefix_of_mu` (laminarity of µ-parents): take `π ∈ E ∩ (τ, α)`, `α ∈ M`, `α ≤ μτ_π`. Then
  `tsτ(α) = tsτ(π) ++ v` with `v ≠ []` and every entry of `v` at most `α`. The proof places `π` in the localization
  of `α` with W14's `muEdgeLoc_holds`, then uses `Nat.le_findGreatest` on `tsIndex`.
- `lemma_3_22_multOrSmall` and `lemma_3_22_mult` give `tsτ(α) <lex tsτ(γ)` for `α < γ` in `M ∪ [τ, τ^ω]`.
  The proof is strong induction on `γ` through its µ-parent, plus `pow_omega_lt_eps`: no epsilon number lies in
  `(τ, τ^ω]`.
- `tsInsertRev_persist` (`Wilken2021TSIsoPersist`) is prefix persistence for Def. 3.20.2.2. Suppose the insertion
  runs on `P⌢π⌢v` with `v ≠ ()`, and the candidate head for `v`'s first entry is `≤ μτ_π`. Then the result is
  `P⌢π⌢v₁⌢tsCandidate z β` with `v = v₁⌢z⌢v₂`.
- `tsBase_prefix_of_mu_gen` is the laminarity lemma for **arbitrary** `α ∈ P ∩ (π, μτ_π]`. The non-`M` step shows
  `ᾱ ≥ π` from `lastSplit`, then uses 2.1 when `ᾱ = π` and persistence when `ᾱ > π`.
- `lemma_3_22_gen_left` gives `tsτ(α) <lex tsτ(γ)` for **every** `α < γ` in `[τ, τ^∞) ∩ P` with
  `γ ∈ M ∪ [τ, τ^ω]`. Lemma 3.22 is now open only for `γ ∉ M`, `γ > τ^ω`.
- `tsExt_strictMono_of Q` reduces Lemma 3.22 for `ts` (Def. 3.24, all υ-segments) to the base lemma on any class
  `Q ∋ ε^ω`. Instances:
  - `tsExt_strictMono_lex` is the **full** statement, *conditional* on `BaseLexMono (fun _ => True)`, i.e. the full
    base Lemma 3.22.
  - `tsExt_strictMono_mult` is **unconditional** on `M`.
- Lex toolkit: `SeqLexLT.append_left/append_right/of_prefix/mid/cons_lt/below_snoc`.

## [Lean] Theorem 3.36 (`Wilken2021TSIso`)

**Part A: exact logical structure, conditional.**
- `evalO_strictMono_of`: 3.36(3) monotone half, from 3.36(2) and Lemma 3.22 for `ts` (trichotomy).
- `tsExt_evalO_of_inj`: 3.36(2) from 3.36(1) and injectivity of `o` on `TS`.
- `evalO_continuous_of`: 3.36(3) continuity, from (1), (2) and 3.22. For `r ≠ ()`, `r⌢β ∈ TS`, `β` a limit of `P`
  above `ω`: `o(r⌢β) = sSup {o(r⌢ξ) | ξ ∈ P ∩ (1, β)}`. This uses `IsExtTS.snoc_le` (`TS` is closed under lowering
  the last entry).

**Part B: unconditional instances of 3.36(1) and (2).** These also check `evalO` against Def. 3.35.
- `thm_3_36_root` and `evalO_segPrefix`: `ts(υ_{λ+n+1}) = (υ_{λ+1},…,υ_{λ+n+1})`, which `o` fixes (case 4, `n₀ = 0`).
  The evaluation terminates (`Acc EvalCall`).
- `thm_3_36_quot`: for `ξ ∈ P ∩ (1, υ_{λ+n+1}]`, `ts(υ_{λ+n+1}·ξ) = (υ_{λ+1},…,υ_{λ+n+1}, ξ)` and
  `o` of it is `υ_{λ+n+1}·ξ` (case 2).
- `thm_3_36_below_eps` and `tsBase_below_eps`: below the next epsilon above `τ`, `tsτ(α) = (α)`. Below `ε₀`,
  `ts(α) = (α)` and `o((α)) = α`.

## [paper] Audit of `evalO` (W15) against Def. 3.35 — no mismatch found on the checked paths

- **Case 1** (`α = ()`, `β = 1+υ_λ`) has no branch of its own. It falls into case 4, because
  `evalFinalBlock [] b = [b]` when `b ≤ evalBase b`. This is checked in Lean at the segment roots and below `ε₀`.
- **Case 2** is checked in Lean on the `υ_{λ+n+1}·ξ` band (`thm_3_36_quot`). **Case 4** is checked with `n₀ = 0`.
- **Case 3** and case 4 with `n₀ > 0` (the `hOp`/`sk`/`mts` paths) are **not exercised**.
- `hOp` tests only `g < b` in its first clause. Def. 3.34's bound `β < γ̂` is a precondition that `hOp` does not
  check. That is harmless only if every call site meets it. This is part of the open 3.36(2) induction.
- `μ` inside `hOp`, `sk` and `EvalC3` is `muBase (evalBase g) g`, i.e. relative to the υ-segment root. The paper
  writes `µγ` with the base implicit. W14's `muBase_between` supplies the base-independence that is needed.
- A singleton `(β) ∈ TS` is not always a fixed point. Example: `β ∈ M` with `ts¹(β)` of length 2 goes to case 4 with
  `n₀ = 1`. This matches the paper. Lean's `IsTS` admits every such singleton, as the paper does.

## [open] What remains for Milestone 1

1. **Lemma 3.22 for `γ ∉ M`, `γ > τ^ω`.** The pieces already in hand: `ts(γ̄) <lex ts(γ)` follows by the argument
   below (not yet in Lean), and `tsInsertRev_persist` is available. Suggested route:
   - For `α ≤ γ̄`, use IH plus `ts(γ̄) <lex ts(γ)`. Sub-case 2.1 is a prefix. In sub-case 2.2 position `i₀` strictly
     increases.
   - For `γ̄ < α < γ`, write `α = γ̄·δ` with `δ < β`. In sub-case 2.1, persistence with `P = ts(γ̄)` and the invariant
     "first post-prefix entry `≤ δ'`" along the MNF factors of `δ` finishes it.
   - Sub-case 2.2 (`i₀` retreats) still needs a correct invariant, and none is identified yet.
2. **Theorem 3.36(1), (2) in general.** This is the induction along `lSeq` / `widthLex_wf`, and it needs the
   `sk`/`mts`/`hOp` facts (Lemmas 3.29, 3.31, 3.32). It is the largest remaining block. Part A of this round turns
   3.36(3) into a corollary as soon as (1), (2) and 3.22 are in.
3. **Lemma 3.31** (`β̂ ≤ α̂`, `λτ_α < α̂`) is not proved in W16.
4. **Def. 3.37** (`κ`, `ν`) bonus is not started.
