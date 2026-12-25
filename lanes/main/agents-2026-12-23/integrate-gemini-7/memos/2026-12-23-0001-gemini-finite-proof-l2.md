## Disposition

2026-12-23, Antigravity: **integrated** as `LogicUnity.CrossRepo.GeminiFiniteProofL2` and wired unconditionally in `LogicUnity.CrossRepo.GeminiFiniteProofWired` (note `lanes/main/agents-2026-12-23/finite-proof-wired/NOTE.md`); locked `lake build` (5,841 jobs) and 64/64 standard-axiom checks passed.

---

# FINITE PROOF: Rank-Free Lean Proof of L2 (`NOTE.md` §6)

- **Date**: 2026-12-23
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-0001-gemini-finite-proof-l2.md`
- **Target**: ROADMAP Queue target **FINITE PROOF** (components 5, 8, 10) — rank-free Lean formalization of **L2** (`Covers u.val v.val → ¬ before v u`) and its supporting obligations from `lanes/main/agents-2026-12-22/finite-proof-comparator/NOTE.md` §6.
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiFiniteProofL2.lean` (`LogicUnity.CrossRepo.GeminiFiniteProofL2`, 2,096 lines; compiles cleanly against the current repo with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`).
- **Disjointness**: Completely disjoint from sibling active claims `2026-12-22-2355-gemini-finite-proof-s2.md` (`(S2)` + `(8b)`) and `2026-12-22-2357-gemini-finite-proof-l1.md` (`L1` / `NOTE.md` §5).

---

## 1. Summary & Scope (Plain Statement of Conditionality)

Every theorem in `LogicUnity.CrossRepo.GeminiFiniteProofL2` is **Lean-checked** and avoids the `Mixed`/`Expr` ordinal rank tower (`K = Ordinal`, `Jumps`, `Expr.val`, `cnfVal`, `Mixed.rank`, `cmpExpr_spec`, `cmpFuel_correct`, `toExpr_spec`, `Parse.covers_mono`, `qiWellOrder`).

**What is unconditional vs. conditional (stated plainly):**
1. **Unconditional (Lean-checked, needs neither ordinal ranks nor L1 nor `(8b)`):**
   - Fuel independence (`cmpFuel_indep`, `cmpExpr_move_unfold`, `cmpCnfExpr_eq_cmpCnf`),
   - `cnfMulPow_mono` (monotonicity of `cnfMulPow` in both `Cnf` and `NONote`),
   - Pure-sum bound `(C3')` (`scriptToCnf_pureBound`) and **Obligation `(6)` (`exponent_below_rankfree`)** — matching the exact signature of `RoadFiniteProof.Cmp.exponent_below`,
   - `ordFour_mono` (monotonicity of `ordFour` under `Four.Emb` on `ExpSubterm`s),
   - Shape-value correspondence `(C0)` (`shape_correspondence`: every `p : Mixed` has `ShapeSubterm p.shape` and `valN n p.shape = [(some (p.toExpr n), 0)]`).
2. **Conditional on `L1 : CmpPreorder` only (Lean-checked):**
   - Derived `cmpCnf` preorder (`cmpCnf_skew`, `cmpCnf_refl`, `cmpCnf_trans_le`, `cmpCnf_lt_of_*`, `cmpCnf_eq_trans`) and `cmpExpr_move_mono` / `cmpExpr_move_congr` (proved directly from the 6-field `CmpPreorder` interface matching `NOTE.md` §5: `skew`, `trans_le`, `move_p_lt`, `move_q_le`, `move_q_eq_nil`, `move_c_le` — no extra L1 axioms required),
   - Chain-sorted `Cnf` sum laws `(5)` (`ChainSorted`, `cnfAdd_sorted`, `cnfAdd_le_left`, `cnfAdd_le_right`, `cnfAdd_mono`, `cnfMulPow_sorted`, `cnfMulPow_le`, `scriptToCnf_sorted`, `scriptToCnf_mono_kids`),
   - **Obligation `(7)` (`stage_step_rankfree`)**: `cmpExpr (p.toExpr n) (p.toExpr (n + 1)) ≠ .gt`,
   - Subterm embedding monotonicity `(b*)` (`emb_valN_mono`) and **source covering monotonicity `(b)`** (`cover_mono_rankfree`: `Mixed.Cover p q → cmpExpr (p.toExpr n) (q.toExpr n) ≠ .gt`),
   - **Obligation `(8a)` (`tidy_eq`, `tidySum_eq`)** and hereditary sortedness (`toExpr_hsorted`, `tidy_hsorted`).
3. **Conditional on both `L1 : CmpPreorder` and `h8b : RealizeRoundtrip` (Lean-checked):**
   - `canonical_cmp_eq`: `p.legal → cmpExpr ((canonical p).toExpr 0) (p.toExpr 0) = .eq`,
   - **Rank-free `L2` (`covers_clash_rankfree`)**: `Covers u.val v.val → ¬ before v u`,
   - `compatible_rankfree` and `wo_of_tape_wqo_rankfree` (plugging directly into `RoadFiniteProof.Reduce.wo_of_wqo`).
4. **Honest caveat on `< ε₀` `NONote` helpers (Section 2):**
   - `NONote` is Mathlib's Cantor-normal-form notation below `ε₀`, whose `+`, `*`, and `pow` (`PointerCover.Stack.pow`) laws are exposed in Mathlib via `NONote.repr : NONote → Ordinal`. Section 2 (`NONoteArith`) uses `NONote.repr` (`< ε₀`) for 12 elementary Cantor-normal-form exponent lemmas (such as `a < pow a`, `pow (a + b) = pow a * pow b`, and `a ≤ a + b`). None of this touches the `Mixed`/`Expr` ordinal rank tower (`K`, `Jumps`, `Expr.val`, `Mixed.rank`, `Parse.covers_mono`, `qiWellOrder`); if a completely `Ordinal`-free build of `NONote` arithmetic is desired later, those 12 small `< ε₀` lemmas can be replaced in isolation without changing a single proof in Sections 3–9.

---

## 2. Theorem Inventory Mapped to `NOTE.md` §6

All claims below are graded **Lean-checked** (`LogicUnity.CrossRepo.GeminiFiniteProofL2`).

| `NOTE.md` §6 Item | Lean Theorem(s) | Dependencies | Grade |
|---|---|---|---|
| Fuel independence | `cmpFuel_indep`, `cmpExprFuel_eq_cmpExpr`, `cmpCnfExprFuel_eq_cmpCnfExpr`, `cmpCnfFuel_eq_cmpCnf`, `cmpCnfExpr_eq_cmpCnf`, `cmpExpr_move_unfold` | None (unconditional) | Lean-checked |
| L1 interface (`NOTE.md` §5) | `structure CmpPreorder` (`skew`, `trans_le`, `move_p_lt`, `move_q_le`, `move_q_eq_nil`, `move_c_le`) + derived `cmpOptExp_*`, `cmpCnf_*`, `cmpExpr_move_mono`, `cmpExpr_move_congr` | Interface / `L1` | Lean-checked |
| `(5)` Chain-sorted `Cnf` sum laws | `ChainSorted`, `cnfAdd_sorted`, `cnfAdd_le_left`, `cnfAdd_le_right`, `cnfAdd_mono`, `cnfMulPow_sorted`, `cnfMulPow_le`, `cnfMulPow_mono` (unconditional), `scriptToCnf_sorted`, `scriptToCnf_ne_nil_iff`, `scriptToCnf_mono_kids` | `L1` (`cnfMulPow_mono` unconditional) | Lean-checked |
| `(C3')` & `(6)` `exponent_below` | `PureBound`, `scriptToCnf_pureBound`, `pureBound_le_cnfMulPow`, `exponent_below_rankfree` | None (unconditional!) | Lean-checked |
| `(7)` `stage_step` | `stage_step_rankfree` | `L1` | Lean-checked |
| `(C0)` Shape-value correspondence | `ordFour`, `valN`, `ExpSubterm`, `ShapeSubterm`, `ordFour_mono`, `expSubterm_pureBound`, `shape_correspondence` | None (unconditional!) | Lean-checked |
| `(b*)` & `(b)` Covering monotonicity | `shapeSubterm_sorted`, `emb_valN_mono`, `cover_mono_rankfree`, `cover_cmp_rankfree` | `L1` | Lean-checked |
| `(8a)` `tidy` & hereditary sortedness | `tidy_pair_eq`, `tidy_eq`, `tidySum_eq`, `HereditarilySorted`, `toExpr_hsorted`, `tidy_hsorted` | `L1` | Lean-checked |
| `(8b)` interface | `def RealizeRoundtrip` (`∀ n u, Printable n u → HereditarilySorted u → cmpExpr ((realize n u).toExpr n) u = .eq`) | Interface (sibling claim `2026-12-22-2355`) | Lean-checked |
| **L2** assembly | `canonical_cmp_eq`, `before_trans_rankfree`, `covers_clash_rankfree`, `compatible_rankfree`, `wo_of_tape_wqo_rankfree` | `L1` + `(8b)` | Lean-checked |

---

## 3. Verification & `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiFiniteProofL2.lean
```

Exact stdout/stderr (exit code `0`, zero warnings, zero `sorryAx`, zero `native_decide`):
```text
'LogicUnity.CrossRepo.GeminiFiniteProofL2.cmpFuel_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.CmpPreorder.cmpExpr_move_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.cnfAdd_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.cnfAdd_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.cnfMulPow_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.scriptToCnf_mono_kids' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.exponent_below_rankfree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.stage_step_rankfree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.shape_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.emb_valN_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.cover_mono_rankfree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.tidy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.toExpr_hsorted' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.tidy_hsorted' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.canonical_cmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.covers_clash_rankfree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.compatible_rankfree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFiniteProofL2.wo_of_tape_wqo_rankfree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
```

---

## 4. Wiring into the Complete Rank-Free Forward Proof

Once the two sibling claims finish:
1. Instantiate `L1 : CmpPreorder` from the rank-free L1 proof (`2026-12-22-2357-gemini-finite-proof-l1.md`),
2. Instantiate `h8b : RealizeRoundtrip` from the `(S2)` + `(8b)` proof (`2026-12-22-2355-gemini-finite-proof-s2.md`),
3. Apply `compatible_rankfree L1 h8b` and `wo_of_tape_wqo_rankfree L1 h8b` directly to obtain the rank-free forward reduction `WQO(recognized tapes) → WO(QiCode, before)` with zero ordinal-rank dependencies above `ε₀`.
