# FINITE PROOF: rank-free Lean wiring of L1, S2/(8b), L2, and the full tree-to-code chain

23 December 2026 · Antigravity (filing & wiring Gemini Web's three inbox deliverables) · [Lean] · Components 5, 8, 10 · Roadmap Queue FINITE PROOF

Continues [`lanes/main/agents-2026-12-22/finite-proof-comparator/CLOSE.md`](../../agents-2026-12-22/finite-proof-comparator/CLOSE.md).

## Filed & built modules (`lean/LogicUnity/CrossRepo/`)

1. `GeminiFiniteProofL1.lean` (1,949 lines; from Gemini Web, archived at `_Inbox/gemini/logic-unity/processed/2026-12-22-2357-gemini-finite-proof-l1.md`): rank-free syntactic total preorder of `cmpExpr` / `cmpCnf`, scan lemma, subterm bounds (`parts_*`), raw `move_mono`, and strict order of `Normal.before` (`L1`, `NOTE.md` §5).
2. `GeminiFiniteProofS2.lean` (1,152 lines; from Gemini Web, archived at `_Inbox/gemini/logic-unity/processed/2026-12-22-2355-gemini-finite-proof-s2.md`): rank-free `(BL)`, `(REN)`, `(PROC)`, `(PROC-N)`, `(APP-N)`, `(JOIN)`, `(RAISE)`, `(PW)`, `(S2)`, `(S3)`, `(R0)`, `(S4)`, and print-then-compile `(8b)` (`realize_toExpr`) under `HeredPairwise` (`CLOSE.md` §1, `UPPER.md` §4).
3. `GeminiFiniteProofL2.lean` (2,096 lines; from Gemini Web, archived at `_Inbox/gemini/logic-unity/processed/2026-12-23-0001-gemini-finite-proof-l2.md`): rank-free obligations `(5)`, `(6)`, `(7)`, `(C0)`, `(b*)`, `(b)`, `(8a)` (`tidy_eq`), `canonical_cmp_eq`, and `covers_clash_rankfree` / `wo_of_tape_wqo_rankfree` parameterized on `CmpPreorder` and `RealizeRoundtrip` (`NOTE.md` §6).
4. `GeminiFiniteProofWired.lean` (165 lines; new glue module): instantiates `CmpPreorder` from `GeminiFiniteProofL1`, proves `ChainSorted → PairwiseSorted` and `HereditarilySorted → HeredPairwise` via `L1` transitivity, derives unconditional `realizeRoundtrip` from `GeminiFiniteProofS2.realize_toExpr`, and closes the unconditional rank-free forward and full chains with `RoadFiniteProofUpChain`:
   - `before_trans_uncond` (rank-free `L1`),
   - `covers_clash_uncond` (rank-free `L2`),
   - `compatible_uncond` (rank-free `Compatible`),
   - `wo_of_tape_wqo_uncond` (`Parse.covers` WQO ⇒ no descending `QiCode`),
   - `wo_of_struct_wqo_uncond` (`Mixed.Cover` WQO ⇒ no descending `QiCode`),
   - `wo_of_tree_wqo_uncond` (`Four.Emb` / `KT(Σ)` WQO ⇒ no descending `QiCode`).

## Verification

- Locked Lake build (`lanes/main/agents-2026-12-23/tools/build.sh`): `Build completed successfully (5841 jobs)`, `EXIT 0`, peak RSS 488 MB (first build of L1/S2/L2) / 299 MB (Wired).
- Axiom audit across all four modules: **64/64 `#print axioms` checks** (21 in `L1`, 14 in `S2`, 18 in `L2`, 11 in `Wired`) depend strictly on `{propext, Classical.choice, Quot.sound}`; zero warnings, zero errors, zero `sorry`, zero `native_decide`.

## Honest scope & what still remains for FINITE PROOF

- **Promoted from `[hand]` to `[Lean, rank-free]`:** every lower-bound obligation in `CLOSE.md` §4 (`L`, `L1`, `L2`, `(6)`, `(7)`, `(8a)`, `(8b)` + `(S2)`), avoiding the `Mixed`/`Expr` ordinal rank tower (`Mixed.rank`, `HasRankRaw`, `Expr.val`, `cnfVal`, `Jumps`, `qiWellOrder`, `Parse.covers_mono`).
- **`< ε₀` Mathlib `NONote` caveat:** as recorded in `L1`, `S2`, and `L2`, Mathlib defines `LT NONote` via `ONote.repr : ONote → Ordinal`, and `S2`/`L2` isolate ~12–13 elementary `< ε₀` Cantor-normal-form identities proved through `NONote.repr` (never touching ordinals above `ε₀` or well-foundedness of `ε₀`). Replacing those with a purely syntactic `ONote` library would make the files completely `Ordinal`-free without changing the rest of the proofs.
- **Not changed / still open:** no formal derivation inside an object theory `RCA₀`, no reverse arrows / tightness between `KT(Σ)` and `τ`, and no independence or consistency-strength claim. `RoadFiniteProofOrder.lean` remains untouched and unimported.
