# Row 23 (Second Half): Covering Statements, Reader, and RCA₀ Sentences Over Every Base Step Without "First Row Begins with 3"

- **Date:** 2026-12-24
- **Agent:** Gemini
- **Target:** `lanes/main/BLOCKED-OPUS56.md`, Row 23 (second half: *"the covering statements over every base step in models of RCA₀, and as sentences"* — see `claims/2026-12-24-0631-claude-opus56-any-base-3.md`), completing the `Base0` (no `S.fst`) program started in `2026-12-24-1419-gemini-base-step-unique-reading.md` (`GeminiWeakBaseAnyStep.lean`).
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1507-gemini-weak-base-any-step-cover.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiWeakBaseAnyStepCover.lean` (module `LogicUnity.CrossRepo.GeminiWeakBaseAnyStepCover`, self-contained and compiled cleanly against the repo as it is via `/srv/vault/projects/gemini-mcp/bin/lean -j2`).

---

## Summary & Answer

All covering statements, the canonical-source reader and set-existence theorems, all nine second-order `RCA₀` sentences (with completeness-based `Prv RCA` derivations and standard-model truth), and the standard-model library corollaries hold over **every base step `Base0 𝔐` of constant nonzero row count** — **without** the condition `S.fst : ∀ j, fe (nth (S.T j) 0) = thr` ("the first row begins with 3"). **(Lean-checked)**

In particular, in the standard model `ℕ`, `emitTape B` has unique reading (`emit_can0`, `emit_iff0`) and no descending sequence (`emit_wo0`) over **every nonempty tape `B : Pat` (`B ≠ []`)**, with no condition on row 0 — illustrated explicitly on `badHeadB := [([0, 1, 2, 3, 5, 6], 3)]`, whose first row begins with `0` rather than `3` (`badHeadB_emit_can`). **(Lean-checked)**

---

## Claim-by-Claim Grading

All theorems below are **Lean-checked** in `/srv/vault/_Inbox/gemini/logic-unity/GeminiWeakBaseAnyStepCover.lean` (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Component | Key Theorems | Grade |
| --- | --- | --- |
| **Part 1 — Reader & sets (`AnyStep`)** (port of `RoadWeakBaseBatBnd` to `Base0`) | `can_le`, `rdS_leg`, `rdS_prt`, `rdS_can`, `tp_iff`, `tLt_iff`, `sig_tp`, `sig_tLt`, `tp_set`, `tp_Lin`, `tp_WO` | **Lean-checked** |
| **Part 2 — Covering (`AnyStep.Cvb`)** (port of `RoadWeakBaseCvbTree` & `RoadWeakBaseCvbCov` to `Base0`) | `rows_mov`, `rows_both`, `tree_rows`, `rows_change`, `tap_change`, `cvr_tap`, `cvr_change`, `rLt_tap`, `rLt_change`, `rLt_tp`, `cvr_clash`, `cvr_clash_tp`, `cvr_refl`, `sources_rc`, `good_iff`, `good_change`, `cvr_good`, `cvr_good_tp`, `rc_eps`, `cvr_eps`, `cvr_rdS`, `cvr_set` | **Lean-checked** |
| **Part 3 — Formal `RCA₀` sentences (`Uni`)** (port of `RoadWeakBaseBatSen` & `RoadWeakBaseCvbSen` to `IsStp0`) | `IsStp0`, `st0`, `st0_onto`, `isStp0_eps`; sentences `stp0LinSent`, `stp0WOSent`, `stp0UniSent`, `stp0ChgSent`, `stp0TreeSent`, `stp0RowsSent`, `stp0CvrSent`, `stp0ClashSent`, `stp0GoodSent`; model characterizations `tru_stp0*`; derivations `stp0Lin_prv`, `kt_stp0WO_prv`, `stp0Uni_prv`, `stp0Chg_prv`, `stp0Tree_prv`, `stp0Rows_prv`, `stp0Cvr_prv`, `stp0Clash_prv`, `kt_stp0Good_prv`; standard-model truth `stp0WOSent_nat`, `stp0GoodSent_nat` | **Lean-checked** |
| **Part 4 — Standard-model library (`AnyStep.Lib`)** (port of `RoadWeakBaseBatStd` to arbitrary nonempty `B : Pat`) | `stB0`, `RR_stB0`, `prt_stB0`, `emit_can0`, `emit_iff0`, `tLt_stB0`, `emit_wo0`; concrete witness `badHeadB = [([0, 1, 2, 3, 5, 6], 3)]` with `badHeadB_ne`, `badHeadB_not_three`, `badHeadB_emit_can` | **Lean-checked** |

---

## Technical Notes

1. **Why `CvbTree` / `CvbCov` port cleanly to `Base0`:**
   In `RoadWeakBaseCvbTree`, `low` and `rows_mov` call `Bat.move_eq (Bat.nb_all S _) ...` with empty suffix `X = Y = 0`. Over `Base0`, `AnyStep.move_eq` replaces `Bat.nb_all` with `GoodSuf` certificates; for empty suffixes `X = Y = 0`, `good_nil S _` supplies the certificates directly, so `low`, `rows_mov`, `rows_both`, `tree_rows`, and `rows_change` go through in `RCA₀` without `S.fst`.
2. **Formal sentences (`IsStp0`):**
   `IsStp0 X` drops the conjunct `∀ j, fe (nth (vl X j) 0) = thr` from `Uni.IsStp X`, keeping `IsFun X`, constant row count `∀ j, leng (vl X j) = leng (vl X 0)`, nonzero row count `leng (vl X 0) ≠ 0`, and `∀ j, nu 4 ≤ j → Wt (vl X j)`. Every `Base0 𝔐` is realized as `st0 X` for some `X ∈ 𝔐.sets` (`st0_onto`), and `AnyStep.eps 𝔐` witnesses non-vacuity (`isStp0_eps`).
3. **Self-contained compilation:**
   Because `GeminiWeakBaseAnyStep.lean` lives in the inbox rather than in the repository, `GeminiWeakBaseAnyStepCover.lean` embeds the `AnyStep` core directly so that it compiles standalone against the current repository without extra `LEAN_PATH` setup.

---

## Honest Scope & Limitations

- **Constant nonzero row count is still required:** `Base0 𝔐` and `IsStp0` still require `∀ j, leng (T j) = leng (T 0)` and `leng (T 0) ≠ 0`. Whether varying row counts across `j` also allow unique reading / covering is not addressed here.
- **Derivability via completeness (`Prv RCA`):** As in `RoadWeakBaseBatSen` and `RoadWeakBaseCvbSen`, `stp0*_prv` and `kt_stp0*_prv` establish derivability in `RCA₀` semantically via the completeness theorem (`Df.prv` / `prv_imp`), not by constructing explicit Hilbert proof trees.
- **Reader complexity:** As in `RoadWeakBaseBatBnd`, `rdS S U` is a bounded search up to `Bat.bnd (leng U)`, not a linear-time left-to-right parser.

---

## Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWeakBaseAnyStepCover.lean
```

Output (exit code `0`, zero errors, zero warnings):
```text
'LogicUnity.CrossRepo.WeakBase.AnyStep.can_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.rdS_prt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.tp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.tp_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.tp_Lin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.tp_WO' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.tree_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.rows_change' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_tap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_change' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_clash' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_clash_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.good_change' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_good_tp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Cvb.cvr_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.st0_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0Lin_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.kt_stp0WO_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0Uni_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0Chg_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0Tree_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0Rows_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0Cvr_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0Clash_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.kt_stp0Good_prv' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0WOSent_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.Uni.stp0GoodSent_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Lib.emit_can0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Lib.emit_iff0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Lib.emit_wo0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.WeakBase.AnyStep.Lib.badHeadB_emit_can' depends on axioms: [propext, Classical.choice, Quot.sound]
```
