## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** integrated by Codex on 2026-12-23 (`lanes/main/inbox-2026-12-23/`). It stayed in the inbox because claims were open. Those claims are stale now, and the inbox Lean still matches the hash Codex recorded. Moved without further change.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# CROSS-ROOT: Uninscribed Steps of Stage `k >= 1` in Words and Closing Rows

- **Date:** 2026-12-22 21:44 CST
- **Target:** CROSS-ROOT (Components 3, 4, 6) — uninscribed steps of stage `k >= 1` (`lifted epsStep k`, function `stage εF k`) as steps of words and closing rows over described bases
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2131-gemini-cross-root-uninscribed-steps.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootUninscribedSteps.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps`)
- **Verification:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootUninscribedSteps.lean` → `LEAN_OK` (exit 0, zero warnings, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`)

## Summary of Results

All 16 headline theorems below are **Lean-checked**.

1. **Exact obstruction in the existing `Expr` / `Gen.Desc` language (`Lean-checked`).**
   - Define `stageAfter k x := stage εF k (offset (stage εF k) coreBound + x)` (so `stageAfter k 0 = ceilingAt (stage εF (k - 1))` for `k >= 1`).
   - `expr_avoids_nonfixed` and `desc_avoids_nonfixed`: for every `k >= 1`, any `y ∈ Set.range (stage εF k)` with `coreBound < y` and `y < stage εF k y` is never equal to `w.val εF` for any `w.WF εF` and never equal to `D.rank` for any `D : Gen.Desc` with `D.Ok`.
   - `desc_avoids_stageAfter_omega`: in particular, `stageAfter k ω` is strictly outside the image of `Gen.Desc.rank` on `D.Ok`. Hence uninscribed stage-`k` steps genuinely leave the existing `Gen.Desc` description language and require an extended description layer.

2. **Index extraction and exact rank law (`Lean-checked`).**
   - `idxU k n w` extracts `offset (stageAfter k) (w.val εF)` up to `± 1` (`idxU_spec : IdxK k εF (stageAfter k) (idxU k w.wt w) (w.val εF)`).
   - `unins_rank_law`: for `k >= 1`, `D = .idx c` (`D.Ok`), `Good d`, `Digs (Fine k) d`, `Pos d`, `d ≠ []`:
     `stage εF k (offset (stage εF k) D.rank + cnfVal εF d) = stageAfter k (cnfVal εF (cnfAdd (idxDU k D) d))`.
   - `unins_rank_law_low`: for `D = .low f` and `d = (some w, f') :: t` with `coreBound < w.val εF`, `offset (stage εF k) (Gen.Desc.low f).rank` is absorbed, giving `stageAfter k (cnfVal εF ((some w, f') :: t))`.

3. **Extended canonical descriptions `UDesc` and exact computable comparison (`Lean-checked`).**
   - `UDesc := base (D : Gen.Desc) | unins (k : ℕ) (J : Cnf)`, with smart constructor `uninsU` collapsing fixed-point singletons `[(some (.move i u v s), 0)]` (`k <= i`) back to `.base (pureD w)`.
   - `stageAfter_cnf_nfix`: every normalized `.unins k J` satisfies `stageAfter k (cnfVal εF J) < stage εF k (stageAfter k (cnfVal εF J))`.
   - `cmpU_spec`: `cmpU U V` is a computable exact comparator satisfying `(cmpU U V).Compares U.rank V.rank` for all `U.Ok`, `V.Ok`.
   - `UDesc.unique`: canonical uniqueness — `U.Ok → V.Ok → U.rank = V.rank → U = V`.

4. **Constructive walk-name compilation (`Lean-checked`).**
   - `writeF_spareAtK` generalizes `writeF_spareAt` to any stage `k <= i` via `upgrade_stage (lifted T k)` and `lifted_add`.
   - `uninsName_hits`: compiles every normalized `.unins k J` into a walk name in `denotesE epsStep`, using `spend_fixedR` when the leading term is `some (.move i u v s)` (`k <= i`) and `spend_totalR` on `tailF (stage εF k) coreBound` from `factorRows` (via `root_spare` + `upgrade_large`) when the leading term is `none` or `some .seed`.
   - `nameU_sound` and `nameU_total_unins`: `nameU` is sound on all `U.Ok` and **total** (never returns `none`, zero `Far` gap) on every normalized `.unins k J`.

5. **Mixed words, absorption hierarchy, closing rows, and concrete witness (`Lean-checked`).**
   - Fixed-point absorption laws for mixed inscribed/uninscribed words (enabling `low_pass` absorption in both directions):
     - `unins_fixed_by_higher_ins`: every point `p ∈ Set.range (level a (stage εF i) b)` of an inscribed step with `k <= i` and `0 < b` satisfies `stage εF k p = p`.
     - `unins_fixed_by_higher_unins`: every point `p ∈ Set.range (stage εF m)` of a higher uninscribed step with `k < m` satisfies `stage εF k p = p`.
     - `lower_ins_fixed_by_unins`: every point `p ∈ Set.range (stage εF k)` fixes every lower inscribed step `level a (stage εF i) b` with `i < k` and `a, b < p`.
   - `unins_word_row`: general open/closing row theorem over `Reads U (.idx c)` and `WordOK (stage εF k)`, producing a valid `Block` whose rank is governed by `unins_rank_law` and constructively named by `nameU`.
   - `unins_closing_witness`: for every `k >= 1`, `opRows .cls factorRows (lifted epsStep k (slot factorRows))` is a `Block` of rank `stageAfter k ω` that avoids every `Gen.Desc` (`D.Ok`) yet is constructively named by `nameU`.

## Honest Scope & Limitations

- **Low bases with small increment:** `unins_rank_law_low` requires the increment `d` to lead with `some w` where `coreBound < w.val εF` (so `w ≠ .seed`). For `D = .low f` paired with a small increment (`¬ Lead d`) or `w = .seed`, `offset (stage εF k) (ε_ f.repr)` depends on how `stage εF k` sits below `coreBound` (`BO`), and is not covered by `stageAfter k`.
- **One-step extension vs. recursive nesting:** `UDesc` is a flat one-step extension (`base D | unins k J`) over `Gen.Desc`. Recursively nesting `.unins` inside `Expr` positions/coefficients or extending `Tr`/`treeC` with an uninscribed `Sp` constructor is left as a clean follow-up.
- **Partiality on `UDesc.base`:** `nameU` delegates `.base D` to `nameG`, so it inherits `nameG`'s `Far` hypothesis on inscribed descriptions (`nameU_total`); unconditional totality (`nameU_total_unins`) is proved for every normalized `.unins k J`.

## Verbatim `#print axioms` Output

Command:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootUninscribedSteps.lean
```

Output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.expr_avoids_nonfixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.desc_avoids_nonfixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.desc_avoids_stageAfter_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.idxU_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_rank_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_rank_law_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.cmpU_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.UDesc.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.uninsName_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.nameU_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.nameU_total_unins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_fixed_by_higher_ins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_fixed_by_higher_unins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.lower_ins_fixed_by_unins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_word_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_closing_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
