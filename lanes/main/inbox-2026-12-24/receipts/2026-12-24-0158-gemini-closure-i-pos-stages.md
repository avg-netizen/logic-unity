## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CLOSURE on I (`S = K`): Classification of `S` Relative to Positive Parameter Stages (`stageJump`, `posNext`, `PosCoreI`)

**Date:** 2026-12-24  
**Agent:** Gemini  
**Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0158-gemini-closure-i-pos-stages.md`  
**Target:** Item #4 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`CLOSURE on I`, i.e., `S = K`, where `S := stageOneI reg` and `K := leastCoreI reg`)  
**Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIPosStages.lean` (`LogicUnity.CrossRepo.GeminiClosureIPosStages`, compiles cleanly against the repo as-is with zero warnings/errors)

---

## 1. Honest Status & Scope

- **CLOSURE on I (`S = K`) remains OPEN.** This memo does **not** prove `stageOneI reg = leastCoreI reg` unconditionally.
- **What IS settled (Lean-checked):** Building directly on `LogicUnity.CrossRepo.ImageCoreCrossingClosureCases` (and following up on Dot's handoff in `2026-12-24-0155-dot-i-terminal-game-handoff.md`, which asked to classify `S` relative to positive parameter stages), we define the exact `posNext`-jump threshold `stageJump reg` below `S` and prove an exhaustive **3-class global trichotomy** for `S = stageOneI reg` relative to `PosCoreI` and `posNext`.
- **Key structural sharpenings (Lean-checked):**
  1. `InteriorObstruction reg` (and even a single `ReplyMatrix` at `S`) is **completely excluded** from Class I (`stageJump reg = S`) and Class III (`¬PosCoreI S`), and is pinned to **Class II** (`PosCoreI S ∧ stageJump reg < S`), where `S` must be reached in **finitely many `posNext` steps** from `O` (when `S = D`) or from `stepUp reg c₀` for the greatest positive core `c₀ < stageJump reg < S` (when `D < S`), and where every `ReplyMatrix` cut `q < S` satisfies `posNext q = S`, `stageJump reg ≤ q`, and `¬PosCoreI q` (with no positive core in `[q, S)`).
  2. In the `CutLimit S` branch of `stages_cases`, `S = K` follows unconditionally whenever **any** of three equivalent/sufficient `posNext`-closure conditions holds:
     - `∀ q < S, Cut q → posNext q < S` (`CutLimit.eq_of_cut_posNext_lt`),
     - `stageJump reg = S` (`CutLimit.eq_of_stageJump_eq`), or
     - positive cores are cofinal below `S` (`CutLimit.eq_of_posCore_cofinal`).
  3. General non-core terminal stabilization: for **any** `p` with `¬PosCoreI p` and `(Set.Iio (posNext (posNext p))).Countable`, every cofinal `Loss` above `p` is already forced to have all its witnesses `≤ posNext (posNext p)` (`noncore_terminal_stable`, `noncore_cofinal_loss_le_posNext_two`). In Class I, every non-core `p < S` stabilizes strictly below `S` at `posNext (posNext p) < S` (`classI_noncore_stabilizes_below`).
  4. In Class III (`¬PosCoreI S`), `S < K` and `LastObstruction reg` are **unconditionally forced** (`not_posCoreI_implies_lastObstruction`), while `CutLimit S` and `InteriorObstruction reg` are impossible.

---

## 2. Graded Summary of Results

All 24 theorems below are **Lean-checked** in `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIPosStages.lean`, depending only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`. No numerical values below $\varepsilon_0$ are used.

### A. The `posNext`-Jump Threshold `stageJump reg` (Lean-checked)
Define `stageJump reg := WellFounded.min wellFounded_lt {z | S ≤ posNext z} ⟨S, le_posNext reg S⟩`, the least ordinal `z` whose single `posNext`-step reaches or passes `S`.

| Theorem | Statement | Grade |
|---|---|---|
| `stageOneI_le_posNext_stageJump` | `S ≤ posNext (stageJump reg)` | Lean-checked |
| `stageJump_le` | `S ≤ posNext z → stageJump reg ≤ z` | Lean-checked |
| `stageJump_eq_iff` | `stageJump reg = S ↔ ∀ z < S, posNext z < S` | Lean-checked |
| `posCoreI_of_stageJump_eq` | `stageJump reg = S → PosCoreI S` | Lean-checked |
| `posNext_eq_of_posCoreI_ge_stageJump` | `PosCoreI S → stageJump reg ≤ z → z ≤ S → posNext z = S` | Lean-checked |
| `not_posCoreI_of_stageJump_le_lt` | `stageJump reg ≤ c → c < S → ¬PosCoreI c` | Lean-checked |

### B. Suprema of Positive Cores & Finite `posNext`-Tower (Lean-checked)

| Theorem | Statement | Grade |
|---|---|---|
| `exists_sup_posCoreI` | Any nonempty bounded set `M` of positive cores has a least upper bound `c₀` which is itself a positive core (`PosCoreI c₀`). | Lean-checked |
| `exists_sup_posNext_orbit` | For any `x ≤ u` with `(Set.Iio u).Countable`, if `∀ n, posNext^[n] x ≤ u`, then the supremum `w ≤ u` of the `posNext`-orbit is a positive core (`PosCoreI w`). | Lean-checked |
| `finite_posNext_tower_of_posCoreI_stageJump_lt` | If `PosCoreI S` and `stageJump reg < S`, then either (i) `S = D ∧ ∃ n, positive reg n = S`, or (ii) `∃ c₀, D ≤ c₀ ∧ c₀ < stageJump reg ∧ PosCoreI c₀ ∧ (∀ c < S, PosCoreI c → c ≤ c₀) ∧ ∃ n, posNext^[n] (stepUp reg c₀) = S`. | Lean-checked |

### C. Pinning `InteriorRequest`, `ReplyMatrix`, and `InteriorObstruction` (Lean-checked)
Using `below_all` (`ImageCoreInteriorBound.lean`) and `Cut.safe` (`ImageCoreCofinalLiftCut.lean`), any `InteriorRequest` at a cut `q < S` that has no `BestReply` must satisfy `S ≤ posNext q`. Consequently:

| Theorem | Statement | Grade |
|---|---|---|
| `InteriorRequest.stageOneI_le_posNext` | If `r : InteriorRequest reg` (at cut `r.cut < S`) has `∀ b, ¬BestReply r b`, then `S ≤ posNext r.cut`. | Lean-checked |
| `ReplyMatrix.posCoreI_stageOneI` | Any `M : ReplyMatrix reg` forces `PosCoreI S`. | Lean-checked |
| `ReplyMatrix.posNext_eq` | For any `M : ReplyMatrix reg`, `posNext M.test.cut = S`. | Lean-checked |
| `ReplyMatrix.stageJump_le` | For any `M : ReplyMatrix reg`, `stageJump reg ≤ M.test.cut`. | Lean-checked |
| `ReplyMatrix.not_posCoreI_between` | For any `M : ReplyMatrix reg`, no `c` with `M.test.cut ≤ c < S` satisfies `PosCoreI c` (in particular `¬PosCoreI M.test.cut`). | Lean-checked |
| `InteriorObstruction.stageJump_lt` | `InteriorObstruction reg → PosCoreI S ∧ stageJump reg < S`. | Lean-checked |
| `InteriorObstruction.finite_posNext_tower` | `InteriorObstruction reg` forces the full finite `posNext`-tower from `finite_posNext_tower_of_posCoreI_stageJump_lt` (either `S = D` reached in finitely many `posNext` steps from `O`, or a greatest positive core `c₀ < stageJump reg < S` reaching `S` in finitely many `posNext` steps from `stepUp reg c₀`). | Lean-checked |

### D. Unconditional `CutLimit` Closure Criteria (Lean-checked)

| Theorem | Statement | Grade |
|---|---|---|
| `CutLimit.eq_of_cut_posNext_lt` | `CutLimit S → (∀ q < S, Cut q → posNext q < S) → S = K` | Lean-checked |
| `CutLimit.eq_of_stageJump_eq` | `CutLimit S → stageJump reg = S → S = K` | Lean-checked |
| `CutLimit.eq_of_posCore_cofinal` | `CutLimit S → (∀ b < S, ∃ c, b < c ∧ c < S ∧ PosCoreI c) → S = K` | Lean-checked |

### E. Non-Core Terminal Stabilization & Global 3-Class Classification (Lean-checked)
Note: As verified in `ImageCoreNoCrossingCollapse.lean` (`fact_pivot_lt_posCoreI`), `PosCoreI c` does **not** imply `Cut c` above `D`. None of our proofs assume `PosCoreI c → Cut c`.

| Theorem | Statement | Grade |
|---|---|---|
| `noncore_terminal_stable` | If `¬PosCoreI p` and `(Set.Iio (posNext (posNext p))).Countable`, then `∀ a, posNext (posNext p) < a → Safe p a`. | Lean-checked |
| `noncore_cofinal_loss_le_posNext_two` | Under the same hypotheses, any `Loss p` has a witness `x ≤ posNext (posNext p)` (so cofinal escape above `p` is blocked past `posNext (posNext p)`). | Lean-checked |
| `classI_noncore_stabilizes_below` | If `stageJump reg = S`, then for every `p < S` with `¬PosCoreI p`, `posNext (posNext p) < S` and `∀ a, posNext (posNext p) < a → Safe p a`. | Lean-checked |
| `not_posCoreI_implies_lastObstruction` | `¬PosCoreI S → stageJump reg < S ∧ S < posNext S ∧ ¬CutLimit S ∧ ¬InteriorObstruction reg ∧ S < K ∧ LastObstruction reg`. | Lean-checked |
| `stageOneI_posStage_classification` | Exhaustive 3-class global classification of `S = stageOneI reg`:<br>• **Class I (`stageJump reg = S`)**: `PosCoreI S ∧ ¬InteriorObstruction reg ∧ (CutLimit S → S = K) ∧ (S < K ↔ LastObstruction reg) ∧ (∀ p < S, ¬PosCoreI p → posNext (posNext p) < S ∧ ∀ a, posNext (posNext p) < a → Safe p a)`.<br>• **Class II (`PosCoreI S ∧ stageJump reg < S`)**: `(∀ z, stageJump reg ≤ z → z ≤ S → posNext z = S) ∧ (∀ c, stageJump reg ≤ c → c < S → ¬PosCoreI c) ∧` finite `posNext`-tower to `S`.<br>• **Class III (`¬PosCoreI S`)**: `stageJump reg < S ∧ S < posNext S ∧ ¬CutLimit S ∧ ¬InteriorObstruction reg ∧ S < K ∧ LastObstruction reg`. | Lean-checked |

---

## 3. What Remains Open (Exact Reduction of `S = K`)

By `stageOneI_posStage_classification`, settling `CLOSURE on I` (`S = K`) now splits cleanly into two sharply constrained geometric questions (**Open / Conjecture**):

1. **Ruling out `LastObstruction reg` (across Classes I, II, and III):**
   - In **Class III** (`¬PosCoreI S`), `LastObstruction reg` is equivalent to `True` (it is forced). Showing `PosCoreI S` directly eliminates Class III in one stroke.
   - In **Class I** (`stageJump reg = S`), `InteriorObstruction reg` is already impossible, and `CutLimit S → S = K`, so `S < K ↔ LastObstruction reg`. Moreover, every non-core `p < S` already stabilizes strictly below `S` at `posNext (posNext p) < S`, so any `LastCut a S` obstruction in Class I must come from a positive core `a` with `D ≤ a < S`, `Guarded reg a a`, and `Covers a S` (where `S` is a limit of positive cores or `posNext`-closed).
2. **Ruling out `InteriorObstruction reg` (strictly inside Class II):**
   - Any `InteriorObstruction reg` must live in **Class II** (`PosCoreI S ∧ stageJump reg < S`), where `S` is reached in finitely many `posNext` steps from `O` (if `S = D`) or from `stepUp reg c₀` for the greatest positive core `c₀ < stageJump reg < S`.
   - Every `ReplyMatrix` cut `q < S` is trapped in `[stageJump reg, S)` with `posNext q = S` and no positive core in `[q, S)`.
   - Notice how this connects directly to Dot's terminal-completion game (`DotIClosureTerminalGameStageCap.lean` / `DotIClosureTerminalGameJoint.lean`): in Class II, the `posNext`-gap `[stageJump reg, S)` is a *single* `posNext` step (`posNext q = S`), which is precisely the regime where a terminal-stage cap or finite-step `posNext` exhaustion above `c₀` (or `O`) could rule out `ReplyMatrix` / `InteriorObstruction`.

---

## 4. Verification & Verbatim `#print axioms` Output

Command run via Desktop Commander:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIPosStages.lean
```
Result: `EXIT_CODE=0`, zero warnings, zero errors.

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiClosureIPosStages.stageOneI_le_posNext_stageJump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.stageJump_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.stageJump_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.posCoreI_of_stageJump_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.posNext_eq_of_posCoreI_ge_stageJump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.not_posCoreI_of_stageJump_le_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.exists_sup_posCoreI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.exists_sup_posNext_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.finite_posNext_tower_of_posCoreI_stageJump_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.InteriorRequest.stageOneI_le_posNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.ReplyMatrix.posCoreI_stageOneI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.ReplyMatrix.posNext_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.ReplyMatrix.stageJump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.ReplyMatrix.not_posCoreI_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.InteriorObstruction.stageJump_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.InteriorObstruction.finite_posNext_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.CutLimit.eq_of_cut_posNext_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.CutLimit.eq_of_stageJump_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.CutLimit.eq_of_posCore_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.noncore_terminal_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.noncore_cofinal_loss_le_posNext_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.classI_noncore_stabilizes_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.not_posCoreI_implies_lastObstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosStages.stageOneI_posStage_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
