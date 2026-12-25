# Track A `Limit.Exact (root H)`: Application-Pullback Obstructions on `Inv (root H) i` and Elimination of `W 34, W 98, W 112, W 114, W 124`

- **Target**: Row 20 of `lanes/main/BLOCKED-OPUS56.md` (`Track A: Limit.Exact (root H)`).
- **Lean file**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvPullback.lean` (`LogicUnity.CrossRepo.GeminiTrackAInvPullback`), verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`).

## Exact Lean Statements of Main Theorems (All Hypotheses) [Lean]

```lean
theorem not_mem_inv_of_eval_app_right (H : Leveled) {i n r rw v : ℕ} {a w : LTerm}
    (hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) i)
    (ha : evalL n a = r) (hwr : evalL n w = rw) (hval : value (2 ^ n) r rw = v)
    (hbad : ∀ b : LTerm, evalL n b = v →
      term (initial H) (root H) b ∉ Inv (D := initial H) (root H) i) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i

theorem not_mem_inv_of_eval_self_app (H : Leveled) {i n r v : ℕ} {a : LTerm}
    (ha : evalL n a = r) (hval : value (2 ^ n) r r = v)
    (hbad : ∀ b : LTerm, evalL n b = v →
      term (initial H) (root H) b ∉ Inv (D := initial H) (root H) i) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i

theorem not_mem_inv_of_eval_action_care (H : Leveled) {i n r m k v : ℕ} {a : LTerm}
    (ha : evalL n a = r) (hm : m ≤ n) (hk : k < n)
    (hval : value (2 ^ n) r (2 ^ m) = v)
    (hdvd : 2 ^ k ∣ v) (hndvd : ¬ 2 ^ (k + 1) ∣ v)
    (hcm : Care (D := initial H) (root H) m i)
    (hnck : ¬ Care (D := initial H) (root H) k i) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i

theorem not_mem_inv_0_of_eval6_pullback (H : Leveled) {a : LTerm}
    (ha : evalL 6 a = 16 ∨ evalL 6 a = 18 ∨ evalL 6 a = 28 ∨ evalL 6 a = 30 ∨
          evalL 6 a = 32 ∨ evalL 6 a = 34 ∨ evalL 6 a = 44) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0

theorem not_mem_inv_0_of_eval7_pullback (H : Leveled) {a : LTerm}
    (ha : evalL 7 a = 48 ∨ evalL 7 a = 50 ∨ evalL 7 a = 60 ∨
          evalL 7 a = 62 ∨ evalL 7 a = 64 ∨ evalL 7 a = 66) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0

theorem not_mem_inv_0_of_eval9_eq_112 (H : Leveled) {a : LTerm} (ha : evalL 9 a = 112) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0
theorem not_mem_inv_0_of_eval9_eq_114 (H : Leveled) {a : LTerm} (ha : evalL 9 a = 114) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0
theorem not_mem_inv_0_of_eval9_eq_124 (H : Leveled) {a : LTerm} (ha : evalL 9 a = 124) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0

theorem W34_not_mem_inv_0 (H : Leveled) : term (initial H) (root H) (RoadStem256.W 34) ∉ Inv (D := initial H) (root H) 0
theorem W98_not_mem_inv_0 (H : Leveled) : term (initial H) (root H) (RoadStem256.W 98) ∉ Inv (D := initial H) (root H) 0
theorem W112_not_mem_inv_0 (H : Leveled) : term (initial H) (root H) (RoadStem256.W 112) ∉ Inv (D := initial H) (root H) 0
theorem W114_not_mem_inv_0 (H : Leveled) : term (initial H) (root H) (RoadStem256.W 114) ∉ Inv (D := initial H) (root H) 0
theorem W124_not_mem_inv_0 (H : Leveled) : term (initial H) (root H) (RoadStem256.W 124) ∉ Inv (D := initial H) (root H) 0

theorem not_mem_inv_1_of_eval6_pullback (H : Leveled) {a : LTerm}
    (ha : evalL 6 a = 16 ∨ evalL 6 a = 19 ∨ evalL 6 a = 28 ∨ evalL 6 a = 31 ∨
          evalL 6 a = 32 ∨ evalL 6 a = 35 ∨ evalL 6 a = 44 ∨ evalL 6 a = 47) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1

theorem not_mem_inv_2_of_eval7_pullback (H : Leveled) {a : LTerm}
    (ha : evalL 7 a = 16 ∨ evalL 7 a = 29 ∨ evalL 7 a = 30 ∨ evalL 7 a = 31 ∨
          evalL 7 a = 32 ∨ evalL 7 a = 45 ∨ evalL 7 a = 46 ∨ evalL 7 a = 47 ∨
          evalL 7 a = 48 ∨ evalL 7 a = 61 ∨ evalL 7 a = 62 ∨ evalL 7 a = 63 ∨
          evalL 7 a = 64 ∨ evalL 7 a = 77 ∨ evalL 7 a = 78 ∨ evalL 7 a = 79) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2
```
(Also proved: `W34_separates_above_kappa4`, `W98_separates_above_kappa4`, `W112_separates_above_kappa4`, `W114_separates_above_kappa4`, `W124_separates_above_kappa4`, each establishing `(∀ N ≤ κ₄, evalL N (u_0 · W r) = evalL N (u_1 · W r)) ∧ (∃ N > κ₄, evalL N (u_0 · W r) ≠ evalL N (u_1 · W r))` [Lean].)

## Scope Verdict
This settles **part** of Row 20 (`Inv (root H) i` classification and candidate-bridge elimination): it establishes the general application-pullback laws, eliminates 32 explicit finite-table residue classes across `i ∈ {0, 1, 2}`, refutes `W 34`, the $A_{10}$-survivor `W 98`, `W 112`, `W 124`, and the named reverse-obstruction `W 114` from `Inv (root H) 0` (with strict finite-table separation above `κ₄`), but does **not** settle `ExactAt (root H) 0 7` or `Limit.Exact (root H)`.

## What Is Still Open
- `ExactAt (root H) 0 7` (equivalently `Care (root H) 7 0`) and `Limit.Exact (root H)` remain open [source].
- Among `W 1 .. W 128` outside `RangeU (root H) 0` (`W 2, W 12, W 14`), four `A_10`-survivors (`W 46, W 76, W 78, W 110`) and two reverse-obstructions (`W 126, W 128`) remain open for membership in `Inv (root H) 0` [computation]. None of `{46, 76, 78, 110, 126, 128}` pull back into `{112, 114, 124}` in `A_9` [computation].
- Whether `Inv (root H) i = RangeU (root H) i` in general (or whether `W 126`/`W 128` can be refuted unconditionally) remains open [conj].

## Method Summary [Lean]
1. **Closure pullback**: Since `Inv (root H) i` is closed under `(initial H).app` (`app_mem_inv`), any `a` with `a · w` (`w ∈ Inv (root H) i`) or `a · a` evaluating to an excluded `evalL n` residue is excluded (`not_mem_inv_of_eval_app_right`, `not_mem_inv_of_eval_self_app`).
2. **Mod-64/128/512 verification**: A single kernel-checked `A_9` table (`fPrefixesCheck 512 cand512 = true := by decide +kernel`) yields `cell512`, and `dyadic_projection` yields `cell64` and `cell128`.
   - `i = 0`, mod 64: `34 · 34 = 44`, `32 · 12 = 44`, `{16, 28, 30}` self-square to `32`, `18 · 12 = 32` (mod 64), killing `W 34` and `W 98` purely in `A_6`.
   - `i = 0`, mod 128: `64 · 2 = 66`, `{48, 60, 62}` self-square to `64`, `50 · 12 = 64` (mod 128).
   - `i = 0`, `A_9`: `value 512 112 32 = 256` (`5 ↦ 8`, `Care 5 0` vs `¬ Care 8 0`), `value 512 124 8 = 256` (`3 ↦ 8`, `Care 3 0` vs `¬ Care 8 0`), and `value 512 114 2 = 124` (pullback via `u_1 ∈ Inv 0`), killing `W 112, W 124, W 114`.
   - `i = 1`, mod 64: `32 · 12 = 44`, `{16, 28, 31}` self-square to `32`, `19 · 12 = 32` (mod 64).
   - `i = 2`, mod 128: pullback of `{79}` via `a · a` and right-application by `u_2 · x` (`13`), `u_2 · u_1` (`14`), `u_2 · W 3` (`15`).

## `#print axioms` Output [Lean]
```text
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_of_eval_app_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_of_eval_self_app' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_of_eval_action_care' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval6_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval7_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval9_eq_112' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval9_eq_114' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval9_eq_124' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W34_not_mem_inv_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W98_not_mem_inv_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W112_not_mem_inv_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W114_not_mem_inv_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W124_not_mem_inv_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W34_separates_above_kappa4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W98_separates_above_kappa4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W112_separates_above_kappa4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W114_separates_above_kappa4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.W124_separates_above_kappa4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_1_of_eval6_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_2_of_eval7_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
```
