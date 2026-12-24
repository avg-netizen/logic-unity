## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: `GeminiCrossRootRestDecide3` builds and passes the joint audit, so the hand steps of RestDecide2 (2026-12-23 receipt) are now Lean-checked; the memo grades RestK/OrdR decidability as resolved.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Memo: Unconditional Decidability of `RestK` and `OrdR` (CROSS-ROOT, Item #14, Round 3)

- **Date:** 2026-12-23
- **Target:** `BLOCKED-OPUS56.md` Item #14 (`ROADMAP.md` Queue → `CROSS-ROOT`: deciding `RestK` / `OrdR`, round 3 — eliminating the remaining 3 classes `ClosingG`, `ExprG`, `IndexG` to obtain unconditional `DecidablePred RestK` and `Decidable (OrdR P)` on valid ranked tapes).
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRestDecide3.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootRestDecide3`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1958-gemini-cross-root-rest-decide-3.md`

---

## Summary of Results

**Status: RESOLVED (Lean-checked, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`).**

Building on `GeminiCrossRootRestDecide` (which reduced `DecidablePred RestK` and `Decidable (OrdR P)` to `(DecidablePred ClosingG, DecidablePred ExprG, DecidablePred IndexG)`) and `GeminiCrossRootRestDecide2` (which proved `compositeInput_block_iff` and the twin block/case/recognized/prefix lemmas), `GeminiCrossRootRestDecide3.lean` resolves both remaining obstructions and proves unconditional decidability of `ClosingG`, `ExprG`, `IndexG`, `RestK`, and `OrdR`:

| Claim | Lean Identifier | Grade |
|---|---|---|
| Obstruction #2 (`t`-elimination): `∃ t, z < rank (gSeq p q m k t) ↔ z < rank (gTwin p q m k)` | `exists_t_lt_gSeq_iff` | **Lean-checked** |
| Twin `CompositeInput` ↔ `∃ n, Reaches (family epsStep n) twin` for `gTwin`, `xTwin`, `iTwin`, plus `xTwin`/`iTwin` ⇒ `gTwin`/`gBase`/`gSeq` | `gTwin_composite_iff`, `xTwin_composite_iff`, `iTwin_composite_iff`, `xTwin_implies_gTwin`, `iTwin_implies_gTwin` | **Lean-checked** |
| Obstruction #1 (Layer-exit master bound): any `Reaches (family epsStep n) twin` for `gTwin p q m k <+: twin` forces `a ≤ zr εF (m + 1)`, `twin_r ≤ limRank a m`, and `twin_r ≤ zr εF (m + 2)` | `layer_exit`, `twin_reaches_bound` | **Lean-checked** |
| Computable rank comparison on `CompositeInput` tapes via `Nat.find` on `transFirst_domain` | `nameOf`, `ltName_iff`, `leName_iff` | **Lean-checked** |
| Unified `(m, k)`-bounding theorem for all three classes (`ClosingG`, `ExprG`, `IndexG`) | `gtwin_mk_bound` | **Lean-checked** |
| Unconditional decidability of `ClosingG`, `ExprG`, `IndexG` | `decClosingG`, `decExprG`, `decIndexG` | **Lean-checked** |
| Unconditional decidability of `RestK` and `OrdR` (on valid ranked tapes) | `decRestK`, `decOrdR_uncond` | **Lean-checked** |

---

## Proof Architecture

### 1. Obstruction #2 (`t`-Elimination)
Using `compositeInput_block_iff` from `GeminiCrossRootRestDecide2`, we prove `gTwin_composite_iff`, `xTwin_composite_iff`, and `iTwin_composite_iff`, showing that for each twin, `CompositeInput twin ↔ ∃ n, Reaches (family epsStep n) twin`. From `Reaches (family epsStep n) (gTwin p q m k)`, prefix descent (`reach_pre`) and `close_child` yield `CompositeInput (stem ++ gBase p m k)` and `∀ t, CompositeInput (gSeq p q m k t)` (`gTwin_reaches_sub`). For `xTwin` and `iTwin`, prefix containment `gTwin p q m k <+: twin` immediately transfers `CompositeInput` down to `gTwin`, `gBase`, and every `gSeq` (`xTwin_implies_gTwin`, `iTwin_implies_gTwin`). Finally, normality of `G = level a εF b` gives `exists_t_lt_gSeq_iff`:
`(∃ t, z < G (offset G zB + t)) ↔ z < G (offset G zB + ω)`.
This eliminates the unbounded existential `t` from all three classes in favor of a single computable rank comparison against `gTwin p q m k`.

### 2. Obstruction #1 (`limBase p m` and Layer-Exit Induction)
To bound `m` and `k`, we prove `twin_reaches_bound`: if `Reaches (family epsStep n) twin` for any `twin` extending `gTwin p q m k` with rank `twin_r = level a εF b (offset ... zB + δ)` (`δ > 0`), then:
1. `p.term.rank εF ≤ zr εF (m + 1)`,
2. `twin_r ≤ limRank (p.term.rank εF) m` (where `limRank a m = ⨆ k, rB εF a m k`), and
3. `twin_r ≤ zr εF (m + 2)`.

The proof descends from `family epsStep n` to `family epsStep 0` (using `frozen_len`, ruling out `family epsStep 0 <+: twin` via `not_family0_prefix`), takes the first step to `stem ++ pb epsStep (2^(c+1) - 1)`, notes `m + 1 ≤ 2^(c+1) - 1` by rank monotonicity, descends to `stem ++ pb epsStep (m + 1)` (ruling out `pb (m + 1) <+: twin` via `not_pb_succ_prefix`), and takes the unique `.M`-step (`self_step`) into the position layer `lay (posPivot m) (posA m) (pb epsStep m)`.

Inside the position layer, `layer_exit` performs strong induction on walk length:
- `Form.upper` calls transport via `BOPath.Above.Product.upper_calls`.
- `Form.link` rows at `p₀ ≥ 4` transport via `BOPath.Above.Product.later_calls` and `node_tags`.
- `Form.link` rows at `p₀ = 3` exit via `frame_step_any` (every child has `C := stem ++ closeAt (pb epsStep m) (withReader (atBlock D') epsStep (slot (pb epsStep m)))` of rank `limRank d' m` as a prefix), followed by two applications of `frozen_len` and `not_close_prefix` (showing `C <+: twin` is impossible). Either the walk exits with `lay (posPivot m) (posA m) D' <+: twin` (giving `D' <+: Src.im4 epsStep p` by `lay_prefix_sub`, `d' ≤ a`, and `twin_r ≤ limRank d' m`), or returns to `lay (posPivot m) (posA m) D'` with strictly shorter walk length.
- Dropping to `posA m` (`rank ≤ nextOf (firstLevel εF 1) (zr εF (m + 1))`) is ruled out by `firstLevel_next_le_level` + `next_level_one_le`, and `d' < a` is ruled out by `prior_limRank_le`. Hence `d' = a`, giving `a ≤ zr εF (m + 1)` and `twin_r ≤ limRank a m`.

### 3. Unified Computable `(m, k)`-Bounding (`gtwin_mk_bound`)
A key simplification eliminates any need for a Regime 1/2/3 case analysis:
- Because `xTwin_implies_gTwin` and `iTwin_implies_gTwin` reduce `ExprG` and `IndexG` to `CompositeInput (gTwin p q m k)`, `twin_reaches_bound` applied to `gTwin` yields `z < gR ≤ zr εF (m + 2) < ⨆ M, zr εF (M + 1) = rank (family epsStep 0)` and `z < gR ≤ limRank a m`.
- Using `nameOf` (`Nat.find` on `transFirst_domain.mpr`) and `ltName_iff`, we first check `z < rank (family epsStep 0)`. If false, no `(m, k)` exists. If true, `mBound` computably finds `M₀` with `z < zr εF (M₀ + 1)`, and `level_m_bound` (from `GeminiCrossRootRestDecide`) gives `m ≤ max M₀ mp`.
- For each fixed `m ≤ max M₀ mp` (where `p.lv4 = some mp`):
  - If `m < mp`, then `zr εF (m + 1) ≤ zr εF mp ≤ a ≤ zr εF (m + 1)` forces `a = zr εF (m + 1)`, which forces `k = 0` (since `k ≥ 1` would give `zr εF (m + 2) ≤ rB (zr εF (m + 1)) m 1 ≤ zB < gR ≤ zr εF (m + 2)`).
  - If `mp ≤ m`, then `limBase p m` and every `stem ++ gBase p m j` are `CompositeInput` (`limBase_composite`, `goodBase_seq`). We test `z < limRank a m` via `ltName_iff`; if true, `kBound` computably finds `K` with `z < rB εF a m K`, forcing `k ≤ K` in both the `zB ≤ z` branch (by `rB_mono`) and the `lvOK` branch (where `k = 0`).

### 4. Unconditional Decidability
Combining syntactic parsing (`baseOf P`, `srcsBySize P.length`, `segBySz [()] P.length`, `decGoodBase`, `decCompositeInput_of_goodBase`) with `decExistsMK` yields `decClosingG`, `decExprG`, and `decIndexG`. Passing these to `decRestK_of` and `decOrdR_of` from `GeminiCrossRootRestDecide` yields `decRestK : DecidablePred RestK` and `decOrdR_uncond : Valid P → Ranked P → Decidable (OrdR P)`.

---

## Caveats / Scope Notes
- `decOrdR_uncond` takes `(v : Valid P) (r : Ranked P)` — matching the signature of `decOrdR` in the repo (`RoadCrossRootRestDecide.lean` / `GeminiCrossRootRestDecide.lean`), which decides `OrdR` on valid ranked tapes.
- `decRestK`, `decClosingG`, `decExprG`, and `decIndexG` are unconditional `DecidablePred` instances on arbitrary `Pat` with no `Valid`/`Ranked` hypotheses.
- All computations use `Nat.find` on decidable boolean predicates; standard Lean/Mathlib axioms `[propext, Classical.choice, Quot.sound]` appear (from ordinal/Mathlib lemmas and `Nat.find` existential witnesses), with no `sorryAx` and no `Lean.ofReduceBool` / `native_decide`.

---

## Verification & `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRestDecide3.lean
```

Output (0 errors, 0 warnings):
```text
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.exists_t_lt_gSeq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.twin_reaches_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.gtwin_mk_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decClosingG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decExprG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decIndexG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decRestK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decOrdR_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
