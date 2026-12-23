# CLOSURE on I (`S = K`): Round 2 Structural Obstructions on `ReplyMatrix` and `LastObstruction`

- **Date:** 2026-12-23
- **Target:** Item #4 of `lanes/main/BLOCKED-OPUS56.md` — **CLOSURE on I (`S = K`, i.e., `stageOneI reg = leastCoreI reg` / `Covers S S`)**, Active 1 in `ROADMAP.md`.
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1522-gemini-closure-i.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIRound2.lean` (`LogicUnity.CrossRepo.GeminiClosureIRound2`)
- **Status of the headline open problem (`S = K`):** **OPEN** (neither proved nor refuted). This memo delivers 18 unconditional `Lean-checked` theorems tightening both branches of `signed_gap_tested` (`InteriorObstruction` / `ReplyMatrix` under `CutLimit S`, and `LastObstruction` / `RowArrays` / `EdgeArrays` under `LastCut a S`), plus `R1Calculator` verification of all ordinal thresholds below $\varepsilon_0$ appearing in the file.

---

## 1. Honest Scope & Headline Assessment

- **`S = K` (`stageOneI reg = leastCoreI reg`)** — **Status: conjecture / open problem.** Neither a proof of `S = K` nor a counterexample `S < K` is established here.
- **What this work actually establishes (no overclaiming):**
  - Every theorem in `GeminiClosureIRound2.lean` is an unconditional structural constraint on any hypothetical counterexample `S < K` (or an exact equivalence for `S = K` in Branch 1) in the existing `Reg Ω` framework of `SubtleOmegaSystem.lean`.
  - None of the results here closes either branch of `signed_gap_exact` / `signed_gap_tested`:
    - In **Branch 1 (`CutLimit S`)**, the barrier is now sharply localized to the single-external-point `Covers S` problem on `Iic S` (`CutLimit.stageOneI_eq_leastCoreI_iff_Iic_covers`) and to cuts `q ≥ q*` where `q* ⋖ leastFailParamI reg hlt` (hence `q ≥ ω^(ω + 1)` on `Ordinal.{0}`). However, ruling out an `InteriorRequest` without a `BestReply` at `q ≥ q*` (or ruling out `ReplyMatrix`) remains open.
    - In **Branch 2 (`LastCut a S`)**, the least failing step `b` is uniquely pinned to `q*` (`b ⋖ leastFailParamI reg hlt`), the `RowArrays` splice geometry at `b` is made explicit, and `EdgeArrays` roofs `r` are unconditionally bounded below by `position a + ω²` (`link = true`) and `position a + ω^ω` (`link = false`). However, neither `b = a` nor `a < b < S` is ruled out.

---

## 2. Summary of New Results (All Graded)

Notation follows `SubtleOmegaSystem.lean` and `ImageCoreStageOne.lean`: `O := botI reg`, `S := stageOneI reg`, `K := leastCoreI reg`.

### Part 1: Branch 1 (`CutLimit S`, `InteriorObstruction`, `ReplyMatrix`)

1. **`InteriorRequest.covers_le_cut`** — **Grade: Lean-checked.**
   Any `InteriorRequest reg S p xs l x q` that fails to have a `BestReply` (i.e. `¬ BoundsLosers reg S p xs l x q`) forces `∀ c, Covers c S → c ≤ q`.
   *Significance:* Combined with `signed_gap_tested`, any failing interior test must have its cut `q` at or above every parameter `c` with `Covers c S`.

2. **`ReplyMatrix.pred_leastFailParamI_le_cut`** — **Grade: Lean-checked.**
   Every `ReplyMatrix reg S` whose `test` has cut `q` satisfies `q* ≤ q`, where `q*` is the unique immediate predecessor of `leastFailParamI reg hlt` (`q* ⋖ p*`).

3. **`ReplyMatrix.omega_pow_omega_add_one_le_cut_ordinal`** — **Grade: Lean-checked.**
   On `Ω = Ordinal.{0}`, every `ReplyMatrix reg S` has cut `q ≥ ω^(ω + 1)` (combining item 2 with `exists_succ_eq_leastFailParamI_ordinal` from `ImageCoreLeastFailParamBounds.lean`).

4. **`covers_stageOneI_le`** — **Grade: Lean-checked.**
   For any `c : Ω`, `Covers c S → c ≤ S`.

5. **`EscapeAt.no_cut_between_and_covers`** — **Grade: Lean-checked.**
   If `EscapeAt S p` and `Covers c S`, then no `Cut q` satisfies `p < q < c`.

6. **`not_escapeAt_below_cut_of_covers`** — **Grade: Lean-checked.**
   If `Cut q`, `Covers c S`, and `q < c`, then `∀ p < q, ¬ EscapeAt S p`.

7. **`not_escapeAt_below_of_cutLimit_covers`** — **Grade: Lean-checked.**
   If `CutLimit c` and `Covers c S`, then `∀ p < c, ¬ EscapeAt S p`.

8. **`CutLimit.exact_tail_below_cut_of_covers`** — **Grade: Lean-checked.**
   Under `CutLimit S`, if `Cut q`, `Covers c S`, and `q < c`, then every finite set `F ⊆ Iio q` has stable `TerminalType` at `S` (i.e. `∀ p < S, ∃ f, Copy p F f ∧ TerminalType f S` / exact tail stability below `q`).

9. **`InteriorRequest.leastTopTypeParam_stageOneI`** — **Grade: Lean-checked.**
   For any `InteriorRequest reg S p xs l x q` without a `BestReply`, setting `F := insert S (insert q xs.toFinset)`, we have `F.filter (S ≤ ·) = {S}` and `LeastTopTypeParam S F S`.

10. **`InteriorRequest.leastTopTypeParam_stepUp`** — **Grade: Lean-checked.**
    Under the same hypotheses, `LeastTopTypeParam (stepUp reg q) F S` also holds (showing that the top-type parameter obstruction is already triggered at `stepUp reg q`, not merely at `S`).

11. **`CutLimit.stageOneI_eq_leastCoreI_iff_Iic_covers`** — **Grade: Lean-checked.**
    Under `CutLimit S`,
    $$S = K \iff \forall F : \mathrm{Finset}\,\Omega,\; (\forall z \in F,\, z \le S) \to \exists f,\; \mathrm{Copy}\,S\,F\,f \land \forall z \in F,\, f(z) < S.$$
    *Significance:* Exact single-external-point equivalence for Branch 1. Unlike Branch 2 (`LastCut a S`), where `Repair` genuinely involves points strictly above `S` (`a < S < r`), in Branch 1 points strictly above `S` play no role in deciding `S = K`: `S = K` fails under `CutLimit S` iff some finite subset of `Iic S` containing `S` fails to reflect below `S` via a `Copy S`.

12. **`InteriorRequest.at_covers_drops_below`** — **Grade: Lean-checked.**
    At the boundary `Covers q S`, every `Copy q (insert S (insert q xs.toFinset)) f` with image strictly below `S` satisfies `f q < f S < q`. (This sharpens how any `Copy q` map of the obstruction set must compress both `q` and `S` strictly below `q`, even though `Copy (stepUp reg q)` cannot compress `S` below `S`.)

### Part 2: Branch 2 (`LastCut a S`, `LastObstruction`, `RowArrays`, `EdgeArrays`)

13. **`LastCut.least_step_eq_pred_leastFailParamI`** — **Grade: Lean-checked.**
    For any `hlt : S < K`, any `b` witnessing `LastCut.least_step` (`Covers b S` and `¬ Covers (stepUp reg b) S`) satisfies:
    - `b ⋖ leastFailParamI reg hlt`,
    - `stepUp reg b = leastFailParamI reg hlt`,
    - `∀ x, Covers x S ↔ x ≤ b`.
    *Significance:* Uniquely identifies the `LastCut.least_step` parameter `b` with `q*` from `ImageCoreLeastFailParamBounds.lean`, unifying the `LastCut` and `leastFailParamI` analyses.

14. **`RowArrays.single_point_flip_of_up`** — **Grade: Lean-checked.**
    In a `RowArrays` witness with `up = true` (so `c = stepUp reg b`), `b ∈ xs`, and for every `i < j < n`, the splice of `(W i, W j)` agrees with `W j` off `b`, fixes every `z < b`, moves only `b` downward from `W j b` to `W i b`, and flips `Fact · l`.

15. **`RowArrays.strictAnti_at_b_of_not_up`** — **Grade: Lean-checked.**
    In a `RowArrays` witness with `up = false`, the map `i ↦ W i b` is strictly decreasing on `0..n-1`.

16. **`EdgeArrays.roof_height_true`** — **Grade: Lean-checked.**
    For any `EdgeArrays` witness with `link = true` and roof `r`, `position a + ω^2 < position r` (derived via `Double (f a) (f y)` and `double_iff_width`).

17. **`EdgeArrays.roof_height_false`** — **Grade: Lean-checked.**
    For any `EdgeArrays` witness with `link = false` and roof `r`, `position a + ω^ω < position r` (derived via `Cut.early_limit_pin`).

### Part 3: `R1Calculator` Verification of Ordinal Thresholds Below $\varepsilon_0$

18. **`r1check_closure_i_thresholds`** — **Grade: Lean-checked (`by decide`).**
    Checks the three ordinal thresholds appearing in this file (`ω²`, `ω^ω`, and `ω^(ω + 1)`) via `R1Calculator`'s `endpoint` and `intervalCheck`:
    - `endpoint (ω²) = ω² + 2`, `intervalCheck ω² (ω² + 2) = true`
    - `endpoint (ω^ω) = ω^ω + (ω + 1)`, `intervalCheck ω^ω (ω^ω + ω + 1) = true`
    - `endpoint (ω^(ω + 1)) = ω^(ω + 1) + (ω + 2)`, `intervalCheck ω^(ω + 1) (ω^(ω + 1) + ω + 2) = true`

---

## 3. Relation to Prior Work & What Remains Open

- **Relation to `I-SIGNED-RESIDUAL.md` and Round 1 (`2026-12-22-2227-gemini-closure-i.md`):**
  - Round 1 established the `Covers O S` / `leastFailParamI` lower bounds (`ω^(ω + 1) ≤ q* < S` on `Ordinal.{0}`).
  - Round 2 connects `leastFailParamI` directly to both halves of `signed_gap_tested`:
    - In Branch 1, `ReplyMatrix` cuts are forced to satisfy `q* ≤ q` (hence `ω^(ω + 1) ≤ q`), and `S = K` reduces exactly to `Copy S` reflection of finite subsets of `Iic S` (`CutLimit.stageOneI_eq_leastCoreI_iff_Iic_covers`).
    - In Branch 2, `LastCut.least_step`'s `b` is proved to be *identical* to `q*`, `RowArrays` splits cleanly into single-point `b`-flips (`up = true`) vs. strictly decreasing `W · b` (`up = false`), and `EdgeArrays` roofs are forced strictly above `position a + ω²` (`link = true`) or `position a + ω^ω` (`link = false`).
- **Remaining Open Gap (hand analysis / conjecture):**
  - *Branch 1:* To refute `ReplyMatrix` (or `InteriorObstruction`), one must either construct a `Copy S` reflection of `F := insert S (insert q xs.toFinset)` below `S` using `Covers O S` and the `CutLimit S` sequence of cuts converging to `S`, or show that the `LeastTopTypeParam (stepUp reg q) F S` witness contradicts `stageOneI` minimality.
  - *Branch 2:* To refute `LastObstruction`, one must close both `b = a` (ruling out `EdgeArrays` / `Repair` above `S` with `position a + ω² < position r` or `position a + ω^ω < position r`) and `a < b < S` (where `b = q*` is strictly above the last cut `a`, so `LastCut` alone does not supply a cut at `b`).

---

## 4. Verification & Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIRound2.lean
```
Result: Exit code `0`, zero warnings, zero `sorry`, zero `native_decide`.

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.covers_le_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.ReplyMatrix.pred_leastFailParamI_le_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.ReplyMatrix.omega_pow_omega_add_one_le_cut_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.covers_stageOneI_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.EscapeAt.no_cut_between_and_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.not_escapeAt_below_cut_of_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.not_escapeAt_below_of_cutLimit_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.CutLimit.exact_tail_below_cut_of_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.leastTopTypeParam_stageOneI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.leastTopTypeParam_stepUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.CutLimit.stageOneI_eq_leastCoreI_iff_Iic_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.at_covers_drops_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.LastCut.least_step_eq_pred_leastFailParamI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.RowArrays.single_point_flip_of_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.RowArrays.strictAnti_at_b_of_not_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.EdgeArrays.roof_height_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.EdgeArrays.roof_height_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIRound2.r1check_closure_i_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
