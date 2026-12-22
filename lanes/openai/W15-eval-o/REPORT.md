# W15 — Wilken 2021 §3.2 Evaluation Machinery (`MNF`, `mts`, `α̂`, `sk`, `h`, Def 3.35 `evalO`)

Session date: 2026-12-16 (Astra 6.3 medium, 85 turns, 14m58s, $1.64, `last_lean_ok: true`; verified via `lake build` by coordinator).

## Files created (6 modules, 874 lines, 37 `#print axioms` checks)
- `lean/LogicUnity/CrossRepo/Wilken2021EvalMNF.lean` (156 lines, 8 checks): `InMNF`, `mnfFactors`, `mnfHead`, `mnfTail`, `truncMNF`, `mnf_unique`, `mnf_normal`, `mnf_prod`, `mnf_nonempty`, `mnf_split`, `eval_mul_principal`, `mnf_prod_principal`, `truncMNF_omega`.
- `lean/LogicUnity/CrossRepo/Wilken2021EvalLoc.lean` (103 lines, 4 checks): `MuWalk`, `MuWalk.toMax`, `MuWalk.toCov`, `maxCandidate_iff`, `covPath_iff`.
- `lean/LogicUnity/CrossRepo/Wilken2021EvalCov.lean` (220 lines, 8 checks): `CovPath`, `MaxCandidate`, `IsMaxCov`, `IsMinCov`, `MtsEdge`, `mts`, `mts_last_iff`, `mts_direct`, `maxCandidate_sublist`, `tsMult_maxCov`, `maxCov_eq_tsMult` (**Lemma 3.29(2)**), `CovPath.sublist`, `mts_shortest`, `mts_minCov_iff` (**Lemma 3.29(3)**).
- `lean/LogicUnity/CrossRepo/Wilken2021EvalHat.lean` (67 lines, 3 checks): `tsHead_single`, `lemma_3_32_head`, `lemma_3_32_single` (**Lemma 3.32**).
- `lean/LogicUnity/CrossRepo/Wilken2021EvalSk.lean` (137 lines, 7 checks): `hatSet`, `hatOp`, `hatOpExt`, `skimNext`, `skAt`, `sk`, `hOp`, `evalTheta`, `evalMuBounds`, `hatSet_nonempty`, `hatOp_spec`, `hatOp_boundary`, `evalArgDrop`.
- `lean/LogicUnity/CrossRepo/Wilken2021Eval.lean` (191 lines, 7 checks): `WidthLex`, `lSeq`, `evalO` (**Def 3.35**), `widthLex_wf`, `eval_accessible`, `evalO_isAddPrincipal`, `evalO_base`, `evalO_case2`, `evalO_case3`, `evalO_case4`.

## Verification
- `grep -rnE '\b(sorry|admit|native_decide|set_option)\b|^axiom\b'` → 0 matches.
- `lake build LogicUnity.CrossRepo.Wilken2021EvalMNF ... LogicUnity.CrossRepo.Wilken2021Eval` → `Build completed successfully (3742 jobs)`, **0 warnings/errors**.
- All **37** `#print axioms` checks depend strictly on `[propext, Classical.choice, Quot.sound]`.
