W16 closed Lemma 3.21 completely, but Theorem 3.36 is not closed. Lemma 3.22 and 3.36 are done in part. The target `lake build LogicUnity.CrossRepo.Wilken2021TSIso` succeeds with no errors or warnings in the five new files. All 37 `#print axioms` lines show only `[propext, Classical.choice, Quot.sound]`, and the files contain no `sorry`/`admit`/`axiom`/`native_decide`/`set_option`. I didn't touch any W1–W15 file or `lakefile.toml`, and ran no git commands.

**What is proved:**
- **Lemma 3.21, all of it** (`Wilken2021TSIsoSound`). `tsBase_mem_TS` shows every `tsτ(α)` is a valid tracking sequence, and `tsExt_mem_ExtTS` does the same for every `α ∈ P`. `lemma_3_21_full` covers clauses (1)–(4). Clause (2) is stated in terms of the last-term split of `log α`, not the multiplicative normal form, and needs no `α ∉ M` hypothesis. W14's helpers were `private`, so I copied them unchanged into the new file and finished the induction W14 described.
- **Lemma 3.22, except one case** (`TSIsoMono`, `TSIsoPersist`). `lemma_3_22_gen_left` proves `tsτ(α) <lex tsτ(γ)` for every `α < γ` whenever `γ` is multiplicatively principal or `γ ≤ τ^ω`. Two new lemmas carry this:
  - **Prefix lemma** (`tsBase_prefix_of_mu_gen`): if `π < α ≤ μπ`, then `tsτ(π)` is a proper prefix of `tsτ(α)`.
  - **Insertion lemma** (`tsInsertRev_persist`): the insertion step of Def. 3.20 keeps a protected prefix intact.
- **Lemma 3.22 for `ts`** (`TSIsoSeg`). `tsExt_strictMono_of` reduces the extended `ts` of Def. 3.24 to the per-base lemma across all υ-segments. From it, `tsExt_strictMono_lex` is the full statement, conditional on full base 3.22. `tsExt_strictMono_mult` holds unconditionally for multiplicative principals.
- **Theorem 3.36** (`Wilken2021TSIso`):
  - **Conditional:** `o` is strictly increasing on TS, given 3.36(2) and Lemma 3.22. 3.36(2) follows from (1) once `o` is injective. Continuity in the last entry follows from (1), (2) and 3.22.
  - **Unconditional, on three regions only:** the υ-segment roots, which `o` fixes. The band `υ_{λ+n+1}·ξ` with `1 < ξ ≤ υ_{λ+n+1}`, which uses case 2 of Def. 3.35. And everything below `ε₀`, where `ts(α) = (α)` and `o((α)) = α`.

**Check of `evalO` against Def. 3.35:** I found no mismatch on the paths I tested (cases 1, 2, and 4 with `n₀ = 0`). Case 3, and case 4 with `n₀ > 0`, are not exercised. `hOp` doesn't check the paper's bound `β < γ̂`, so every call site has to guarantee it. That obligation sits inside the open 3.36(2) induction.

**Still open** (detailed in the report):
1. Lemma 3.22 when `γ` is not multiplicatively principal and `γ > τ^ω`. One sub-case (2.2, where the insertion index moves back) has no invariant identified yet.
2. Theorem 3.36(1) and (2) in general: the induction on `lSeq` using `widthLex_wf`, which needs the `sk`/`mts`/`hOp` facts. This is the largest remaining piece.
3. Lemma 3.31 and the Def. 3.37 bonus were not started.

I added this round's Lean pitfalls to the existing memory note: which Mathlib checkout builds actually use, and `open scoped Classical` instead of `open Classical` so `#print axioms` prints `Classical.choice`.

Files are in `lean/LogicUnity/CrossRepo/`:
- Wilken2021TSIsoSound.lean
- Wilken2021TSIsoMono.lean
- Wilken2021TSIsoPersist.lean
- Wilken2021TSIsoSeg.lean
- Wilken2021TSIso.lean

Report: `lanes/wilken2021/W16-thm336/REPORT.md`
