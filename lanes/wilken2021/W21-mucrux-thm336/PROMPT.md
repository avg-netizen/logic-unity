# W21 (Targeted Bonus Round) — Close Full Unconditional Theorem 3.36 (`P ≃ TS`) via `MuCruxAll` / `MtsRejectAll`

You are executing a single targeted follow-up round (**W21**, Opus 5.5 high) of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Single Laser-Focused Mission:**
W1–W20 delivered 74 verified modules (23,874 lines, 1,060 theorems) and proved **every piece of Theorem 3.36(1, 2, 3)** unconditionally EXCEPT ONE statement (`Wilken2021Thm336Final.lean`):
- `MuCruxAll` (`thm_3_36_full_of_crux`), OR
- `MtsLexMaxAll` (`thm_3_36_full_of_lexMax`), OR
- `MtsRejectAll` (`thm_3_36_full_of_reject`).

Proving ANY ONE of these three immediately yields ALL five unconditional clauses of **Theorem 3.36**:
- `thm_3_36_full`
- `thm_3_36_acc` (`∀ s, IsExtTS s → Acc EvalCall s`)
- `thm_3_36_2` (`∀ s, IsExtTS s → tsExt (evalO s) = s`)
- `thm_3_36_1` (`∀ a, IsAddPrincipal a → evalO (tsExt a) = a`)
- `thm_3_36_3_iff` (`∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)`)
- `thm_3_36_3_cont` (continuity of `evalO` in the last entry).

## Files NOT to touch
- Do **NOT** edit any W1–W20 files (`Wilken2021Hull.lean` through `Wilken2021Thm336Final.lean`) or `lakefile.toml`.
- Create **ONLY** new modules with prefix `Wilken2021Thm336Uncond` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021Thm336Uncond.lean` and clean splits `Wilken2021Thm336Uncond*.lean`) and `lanes/wilken2021/W21-mucrux-thm336/REPORT.md`.

## Sources to read first
1. W20 report and exact definitions (already built in `.lake/build/lib/lean`!):
   - `lanes/wilken2021/W20-thm336-close/REPORT.md`
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336Final.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336FinalCrux.lean` (`MuCrux`, `MuCruxAll`, `rejectAll_of_crux`)
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336FinalLexMax.lean` (`MtsLexMax`, `MtsLexMaxAll`, `rejectAll_of_lexMaxAll`)
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336FinalLift.lean` (`MtsReject`, `MtsRejectAll`)
2. Prior `μ` / `ι` / `α⁺` / `loc` / `BT` modules already built:
   - `lean/LogicUnity/CrossRepo/Wilken2021Trans.lean` (`alphaPlus`, `alphaPlus_eq_thetaLim_alpha`, `TRestr_trans`, `theta_trans`, `argD_trans`, Lemma 2.48(b,d))
   - `lean/LogicUnity/CrossRepo/Wilken2021Mu.lean`, `Wilken2021MuLambda.lean`, `Wilken2021MuBase.lean`, `Wilken2021MuBaseTrans.lean` (`muOp`, `muBase`, Lemma 3.7 `μ < α⁺`, Lemma 3.10, Lemma 3.14(a–d), `muBase_between`)
   - `lean/LogicUnity/CrossRepo/Wilken2021TSFull.lean` (`muEdgeLoc_holds`)
   - `lean/LogicUnity/CrossRepo/Wilken2021TSBijectionHat.lean` (Lemma 3.31 `β̂ ≤ α̂`).
3. Wilken reference texts in `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/`:
   - `2012-tracking-chains-of-varsigma2-elementarity.txt` (Lemma 6.5 and §6 on `μ`-intervals / localization)
   - `2018-pure-patterns-of-order-2.txt` (Lemmas 3.5, 3.14–3.17)
   - `2018-tracking-chains-revisited.txt` (Lemmas 3.3, 3.7, 3.8, Thm. 3.20)
   - `2021-pure-sigma2-elementarity-beyond-the-core.txt` (§3.1–3.2).

## Mathematical Guidance (Check Both Truth & Sharpness!)

Recall `MuCrux T` (`Wilken2021Thm336FinalCrux.lean`):
```lean
def MuCrux (T : TSOrd) : Prop :=
  ∀ c y w, IsEps c → IsEps y → T < c → c < y → y < w → w < infOp T → IsAddPrincipal w →
    y ≤ muBase T c → w ≤ muBase T y → (tsBase y w).headD 0 ≤ muBase T c → w ≤ muBase T c
```

1. **First: inspect `MuCrux T` closely using `alphaPlus` (`y⁺`), `muOp`, and `iotaT`!**
   - Let `u := (tsBase y w).headD 0`. If `u = w`, then `w ≤ muBase T c` trivially!
   - If `u < w`: then `u ∈ E` (`tsBase` non-last entry is epsilon), `y < u < w ≤ muBase T y < y⁺`, and `u ≤ muBase T c < c⁺`.
   - **Immediate split on `y⁺` vs `u`:**
     - If `y⁺ ≤ u`, then by Lemma 3.7 (`muBase T y < y⁺`), we get `w ≤ muBase T y < y⁺ ≤ u ≤ muBase T c` IMMEDIATELY!
     - So we may assume **`y < u < y⁺`** AND **`u ≤ muBase T c < c⁺`** AND **`u < w ≤ muBase T y`** AND **`u` is the head of `tsBase y w`** (so in particular `u` has a `μ`-chain reaching `w`, hence **`u < muBase y u`** and `w < u^hat`!).
   - **Check carefully:**
     - Using `muOp` / `Lemma 3.14(c)`, `u ∈ E` and `u ≤ muBase T c` implies `u ≤ ι_{T,c}(λ_c)` where `c = ϑ_T(Ω₁·(λ_c + k_c) + η_c)`!
     - Check whether `y < u < y⁺` with `u ≤ ι_{T,c}(λ_c)` ALREADY forces **`y⁺ ≤ muBase T c`** (or forces **`muBase T y ≤ muBase T c`**), OR whether `u < w` with `head (tsBase y w) = u` gives the needed contradiction (`w ≤ muBase T c`, e.g. via `u^hat` / `ι_{c,y}` / `Lemma 3.10` / `[7]` Lemma 6.5)!
   - **Important sanity check:** If you discover an actual counterexample to the standalone 4-point statement `MuCrux T` (e.g., because `MuCrux` drops the hypothesis that `c, y, w` sit in `loc` / `mts`), DO NOT waste turns trying to prove a false `MuCrux` — check whether `MtsRejectAll` (which carries the full `mts` / `CovPath` / `loc` structure!) holds and prove `MtsRejectAll` directly to plug into `thm_3_36_full_of_reject`!

2. **Deliverables (`LogicUnity.CrossRepo.Wilken2021`):**
   - Import `LogicUnity.CrossRepo.Wilken2021Thm336Final`.
   - Prove `muCrux_all : MuCruxAll` (or `mtsLexMax_all : MtsLexMaxAll` or `mtsReject_all : MtsRejectAll`).
   - Export the **unconditional** Theorem 3.36 suite:
     - `thm_3_36_full`
     - `thm_3_36_acc`
     - `thm_3_36_2`
     - `thm_3_36_1`
     - `thm_3_36_3_iff`
     - `thm_3_36_3_cont`
   - **Bonus if `thm_3_36_full` closes with turns remaining:** Define §3.3 Def. 3.37 (`nuTS`, `kappaTS` on `P`) in `Wilken2021Thm336UncondS33.lean` (imported by `Wilken2021Thm336Uncond.lean`) and prove their basic strict monotonicity / continuity properties from `thm_3_36_full`.

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on all new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021Thm336Uncond
  ```
- Append `#print axioms` for EVERY public theorem and confirm all print ONLY subsets of `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W21-mucrux-thm336/REPORT.md`.
