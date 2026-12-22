# W18 — Theorem 3.36: termination, the induction, and Def. 3.35 case 2

Session 2026-12-16 (Opus 5.5).

**Outcome.**
- **Full unconditional Theorem 3.36 is still open.** It is reduced, in Lean, to one precisely stated obligation, `CoreRest`, which covers Def. 3.35 cases 3 and 4.
- `thm_3_36_full_of_rest` proves: `CoreRest` at every node implies all of 3.36. That means termination of `o` on all of `TS`, 3.36(1), 3.36(2), and both halves of 3.36(3).
- **Closed unconditionally this round:**
  - well-foundedness of `<lex` on every `λ-TS`, with no length bound. This is a new termination route that replaces the paper's `lSeq ∈ [h]^{≤h}`.
  - the induction itself;
  - all shape obligations of cases 2 and 3;
  - **Def. 3.35 case 2 inverted by `ts` on all of `TS`** (Thm. 3.20 case 2 of [59]).
- **Audit:** W15's `evalO`/`hOp`/`sk`/`mts`/`lSeq` agree with Def. 3.33–3.35 in every case. No bug was found. The one real gap was the termination measure (see below).

## Files

Only new files were created. No W1–W17 file and no `lakefile.toml` were touched. No git operations were run and nothing was deleted.

| module (`lean/LogicUnity/CrossRepo/`) | lines | content |
|---|---|---|
| `Wilken2021Thm336Wf.lean` | 326 | `<lex` well-founded on `λ-TS` (`lamTS_acc`) |
| `Wilken2021Thm336Step.lean` | 304 | one-step `evalO`, the induction, `hOp_shape`, case-2/3 shape |
| `Wilken2021Thm336Core.lean` | 102 | `CoreOK`, `thm_3_36_full_of_core` |
| `Wilken2021Thm336Case2.lean` | 276 | case 2 inverted at the `tsτ` level |
| `Wilken2021Thm336Case2Lift.lean` | 338 | branch identification, `core_case2` |
| `Wilken2021Thm336.lean` | 78 | umbrella: `CoreRest`, `thm_3_36_full_of_rest` |

## Verification

- `lake build LogicUnity.CrossRepo.Wilken2021Thm336` gave `Build completed successfully (3759 jobs)`.
  - The six new files produce **0 errors and 0 warnings**. This was checked with `grep -E "^(warning|error): LogicUnity/CrossRepo/Wilken2021Thm336"`.
  - An earlier filter of mine missed one `unused name` warning, which is now fixed.
- There are **52** `#print axioms` lines, one per public theorem, and 52 axiom reports.
  - **51** print exactly `[propext, Classical.choice, Quot.sound]`.
  - `snoc_of_ne` prints `[propext, Quot.sound]`, a subset of the allowed triple.
- A grep of the new files finds no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.

## [paper] Audit of W15 against Def. 3.33–3.35

The definitions were checked line by line against the 2021 text (l. 1660–1730) and [59] Def. 3.10–3.14. All agree:

- **`α₀`.** `evalPrev p b` is `αₙ`, or `1+υ_{λ+m}` = `max(υ_{λ+m},1)` when `n=0`. `dropWhile (·= evalRoot ·)` strips exactly the maximal prefix `(υ_{λ+1},…,υ_{λ+m})`.
- **Blocks.** `evalBlocks` gives `γ_i = ts^{α_{i-1}}(α_i)`. `evalFinalBlock` gives the three clauses of `γ_{n+1}`. The case-3 test uses `µ_{β₁}` with base `evalBase β₁` (the segment root), as the paper suppresses it.
- **Cases 2 and 3.**
  - `EvalC2` is `α ≠ () ∧ β₁ ≤ αₙ`, with footnote 5's `n ≥ 1` fix.
  - `EvalC3` is `β₁ ∈ E_{>αₙ}`, `k>1`, `β₂ ≤ µ_{β₁}`. The call is `h_{β₂}(α⌢β₁)`, followed by multiplication with `β'`.
- **Case 4.** The pivot is the last block of length `>1`, so `n₀`. `z.1 = α↾_{n₀-1}`, and `γ = γ_{n₀,m_{n₀}-1}` is the second-to-last entry. The call is `h_{β₁}`, followed by multiplication with `β`.
- **`hOp`** matches Def. 3.34's three clauses, with `mts_γ(β) = η⌢(ε,β)`. The `η = ()` case gives `sk_β(γ)`.
- **`sk`** matches Def. 3.33, with `µ_{δᵢ}·β` read as truncation of the MNF to factors `≥ β`.
- **`mts`** matches Def. 3.28: least index, base `[α]`.

Two points to record.
- **Termination measure.** Def. 3.35 recurses in `lSeq ∈ [h]^{≤h}`, `h = ht(α₁)+1`. W15's `eval_accessible` needs a *uniform* bound `h` on the lengths of all `lSeq`s in a call tree, i.e. Lemma 3.5 of [17], and that is not in Lean. Without a length bound, lex on `ℕ`-lists is not well-founded. **W18 avoids this altogether** (next section).
- **Out-of-domain `mts`.** W15's `mts t a b = mts t a c ⌢ (b)` appends `b` even when `mts t a c` does not reach `c`. It can therefore "reach" `b` through a non-µ edge `a → b`. This is harmless inside the paper's domain `β < γ̂`, where Lemma 3.32 makes `mts` a µ-covering. It does mean that `h_β(…) ∈ TS` in case 4 really needs Lemma 3.32 with `β₁ < γ̂` (see `[open]`).

## [Lean] Termination without `lSeq` (`Wilken2021Thm336Wf`)

- `subLex_step`: the tree argument. Lex descent below a prefix is well-founded once it is well-founded below every *live* child.
- `chainTail_acc`: over a fixed base `τ`, the live nodes are reference chains (`RefEnd`). Along `x < y ≤ µτ_x` the `ϑ`-argument drops (W15 `evalArgDrop`), so no live branch is infinite.
- **`lamTS_acc`: `<lex` is well-founded on `λ-TS`.**
  - The prefix `(υ_{λ+1},…,υ_{λ+m})` has an infinite live branch.
  - It is handled by `lamTS_head_bound`: the entry after `υ_{λ+m}` is `≤ υ_{λ+m+1}`, and equality ends the sequence. So a lex descent never raises `m`, and is a descent in (`m`, chain tail).
- Every call of `o` goes `<lex`-down, so termination comes out of the same induction as 3.36(2).

## [Lean] The induction (`Wilken2021Thm336Step`, `…Core`, umbrella)

- `evalO_of_go` / `evalO_of_stop` unfold one step of `evalO` through W15's public case lemmas.
- `thm_3_36_of_steps`: if every `s ∈ λ-TS` satisfies `StepOK`, then `Acc EvalCall s ∧ ts(o(s)) = s` holds on all of `λ-TS`. `StepOK` asks that the call stay in `λ-TS`, be `<lex s`, have a principal multiplier, and lift `ts`.
- `stepOK_of_core`: the discharged shape facts reduce `StepOK` to `CoreOK`.
- `thm_3_36_full_of_core`: `CoreOK` everywhere gives all of 3.36. 3.36(3) is stated as an iff (`<lex` ⟺ `<`). Continuity uses W17's lemmas.
- `thm_3_36_full_of_rest`: the same from `CoreRest` (cases 3 and 4 only), since case 2 is closed.

Shape facts, all unconditional:
- `hOp_shape`: every `h_β(α⌢γ)` has the form `α⌢(γ,…)`.
- `step_case2`: the call `o(α)` is in `λ-TS` (`lamRS_to_TS`, `lamTS_dropLast`) and lex-below.
- `step_case3`: `h_{β₂}(α⌢β₁) <lex α⌢β` (`mnfHead_lt`).
- `step_case4`: the multiplier in case 4 is principal.

## [Lean] Def. 3.35 case 2 (`Wilken2021Thm336Case2`, `…Case2Lift`)

- `case2_join_base` is the `tsτ` level, by induction on the MNF factors of `β`:
  - `β₁` attaches by Def. 3.20.2.1 (`tsJoin_pos`);
  - each later `β_{j+1}` merges into the last entry as `[π·β_{j+1}]` by Def. 3.20.2.2. MNF uniqueness rules out `π ∈ E_{>αₙ}`.
  - Divisibility comes from `dvd_log_of_last_eps`, i.e. Lemma 3.21(2): the last factor of `x` is `αₙ`.
- `case2_lift_main` lifts this to `ts` on the main branch of a υ-segment.
- `ts_main_branch` is branch identification. If `ts(x)` ends in a nonempty reference chain, then `x` is on the main branch, and `tsτ(x)` is that chain.
  - `split_roots` splits off the roots `υ_{j+1}`.
  - The band `γ < x < γ^ω` is refuted: there `x = γ·αₙ = αₙ > γ^ω`.
- **`core_case2`: Def. 3.35 case 2 is inverted by `ts` on all of `λ-TS`.**
  - This includes `α = (υ_{λ+1},…,υ_{λ+m})`, via injectivity and `mul_lt_powOmega` (`γ·β < γ^ω` when `β₁ ≤ γ`).
  - This also closes **the band W17 left open** (`γ < α < γ^ω` with `α/γ > γ`).
- `thm_3_36_2_snoc_case2`: unconditionally, 3.36(2) and termination pass from `α` to `α⌢β` in case 2.
- `thm_3_36_1_snoc_case2`: unconditionally, 3.36(1) passes from `x` to `x·β` whenever `ts(x)⌢β` is a case-2 extension.

## [open] `CoreRest`: what remains for full 3.36

All four items are Thm. 3.20 of [59] (l. 546–599 of the 2018 text). They follow its cases.

1. **Case 3.**
   - `h_{β₂}(α⌢β₁) = α⌢sk_{β₂}(β₁) ∈ λ-TS`. This should follow from W15's `skAt` alone: each step is eps, increasing, and truncated `µ ≤ µ`.
   - The lift `ts(o(h)·β') = α⌢β` is the "`δ_j·β₂ > µ_{δ_{j-1}}`" computation, which needs `sk` inversion. It was not attempted.
2. **Case 4, `n₀ = 0`.** All blocks are singletons, and we need `ts(β) = α⌢β`. This is the converse of W17's `tsBase_step_single`, a base change along singleton relative `ts`.
3. **Case 4, `n₀ > 0`.**
   - `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS` needs `β₁ < γ̂`, i.e. the Remark after [59] Def. 3.11 with Lemma 3.17 of [5]. It then needs full Lemma 3.32 (`mts` a µ-covering).
   - `<lex α⌢β` needs only a per-block bound (`γ < α_{n₀}`), via W16's `tsBase_bounded` and positional bookkeeping inside `evalBlocks`. It was not done.
   - The lift is the max-cov and critical-index argument of Thm. 3.20 4.2.
4. **Def. 3.37** (`ν`, `κ`) was not started. The bonus was not reached.

## Notes for W19–W20

- The fastest next win is item 1: case 3 TS-membership from the `skAt` equations, plus the case-4 `<lex` bound. Both are bookkeeping.
- After that, items 2 and 3 carry the remaining mathematical content.
- Since `<lex` is now the termination measure, nothing about `lSeq` or `ht` needs to be proved.
