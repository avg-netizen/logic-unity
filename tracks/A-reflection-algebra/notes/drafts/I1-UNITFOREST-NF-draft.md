# I-1 draft: total normal form and comparator on `UnitForest.U` (Candidate A, source side)

Date: 2026-12-15. Status: draft, uncommitted. Source blueprint: Gemini memo
`_Inbox/gemini/logic-unity/processed/2026-12-15-rn-unitforest-transient-normalization-and-call-closure.md`.
I checked every step by hand before formalizing it. All Lean is in four new files:
`lean/LogicUnity/CrossRepo/UnitForestNF{J,,Transient,Reader}.lean`
(1147 lines). There is no `sorry` and no `native_decide`. The only axioms are `propext`,
`Classical.choice` and `Quot.sound` (`U1_E`: `propext` only). `lake build LogicUnity.CrossRepo.UnitForestNFReader` passes.

## Verdict on the memo

Everything in the main line of the memo is correct: the closed form of J, the NF algebra, `evalU`, the comparator, M-invariance, E-descent, U1 and the reader.
**One subsidiary claim is false.** Prop. 4.2(3) (and its echo in the §1 summary) says
`evalU (U.E m (repeated 0 0)) = powIter (2^m+1) []` for m ≥ 1. The correct statement is
`powIter (2^m+2) nil` for **every** m, so the memo's m = 0 "exception" is the general rule.
Base 0 needs one extra ω-layer because `J₀ 0 = 1 = ω⁰`, whereas starting from ε_k the first empty unit only
doubles (`J₀ ε_k = ε_k·2`). The memo's *value* `ω↑↑(2^m+1)` is right under the convention ω↑↑1 = ω; only
the exponent in its normal form is off by one. Its Python receipt never tested this formula.
Lean: `evalU_E_repeated_zero`, `memo_4_2_3_false` (PROVED). Prop. 4.2(4) is correct for all m
(`evalU_E_repeated_succ`, PROVED).

## Results (all PROVED in Lean unless marked)

- **J closed form** (`UnitForestNFJ`): `J_one_eq_eps_of_least` (J₁ a = ε_ζ for the least ζ with a < ε_ζ),
  `J_eq_J_one_of_two_le` (J_l a = J_l (J₁ a), l ≥ 2), `J_one_add_eq_of_least` (J_{1+β} a = ε_{ζ+ω^β}, β ≥ 1),
  and `J_closed_form` with `nextEps a := sInf {ζ | a < ε_ζ}` (`lt_eps_iff_nextEps_le`).
- **NF algebra** (`UnitForestNF`). This is a flat inductive `nil | eps i r | pow e r`, isomorphic to the memo's nested
  `List Term` but able to use ordinary induction. Its canonicity predicate `Norm` requires non-increasing summands
  and forbids a `pow` whose exponent is a lone `eps`. The comparator `cmp`/`cmpEP` is computable and defined by
  well-founded recursion on size. Comparing `eps` with `pow` looks only at the heads of the exponent.
  `cmp_spec`: `cmp x y = compare (val x) (val y)` on normalized forms; `val_inj` (canonicity).
  `add1` (add one summand), `opw` (ω^·), `nxt` (computable nextEps: `nxt_spec`, `val_nxt`) and `evalJ`
  (`evalJ_spec`: `val = J (val l) (val a)`).
- **Evaluator**: `evalU_spec` gives `Norm (evalU u) ∧ val (evalU u) = U.t u` for every `u : U`;
  `hasRankU_evalU`; `cmpU_spec` gives `cmpU u v = compare (U.t u) (U.t v)` for all u, v (with lt/eq/gt iffs);
  `evalU_eq_iff` (equal NF ⇔ equal valuation ⇔ equal rank).
- **Call closure**: `evalU_M` (syntactic M-invariance when `steps ≠ 0`); `M_of_steps_zero`;
  `evalU_M_iterate` (every iterate of M, including full transient normalization); `evalU_del`; `cmpU_E_lt`
  (E-descent); `iSup_val_evalU_E`.
- **Transients and U1** (`UnitForestNFTransient`): `evalU_repeated` (ε_n), `evalU_source_one` (ε_ω),
  the corrected and the confirmed 4.2 formulas, `evalU_E_repeated_M_iterate` (4.2(5)). U1 is closed under
  M (`U1_M`), E (`U1_E`) and del. It contains `repeated 0 n` and `U.E m (source 1)`, and `U1_lt_eps_omega` holds.
- **Reader** (`UnitForestNFReader`): `readU u := readNF (evalU u)`. `readU_iff`: `readU u = some n ↔ U.t u = ε_n`
  on all of U. It is backward compatible (`readU_of_read`) and strictly extends Astra's `read`: `readU_strict` accepts a
  bare one-leaf unit and a one-leaf unit over a transient empty unit, both of which `read` rejects. The E-descendants of `repeated 0 n` are not
  ε-numbers (`readU_E_repeated_none`), so their rejection by `read` is semantically correct. `cmpU`
  compares them with everything. `compareSource_some_eq_cmpU` shows that `cmpU` extends `compareSource`.
- EXECUTED (`#eval`, illustration only): `evalU (E 1 (repeated 0 0))` = 4 nested pows;
  `evalU (E 2 (repeated 0 2))` = `powIter 5 (ε₁·2)`; `cmpU (E 3 (source 1)) (source 1) = lt`;
  `readU (E m (source 1)) = some (2^m−1)` for m < 4.

## Not done / scope

- I did not add the memo's V/W key extraction from `evalU` (§4.4, last bullet). Note that `readU` reads only ε_n.
- Why NF is not built on `TransfiniteVeblenCode`/`FiniteArityVeblenCode`: those types are nested over an abstract
  base and have their own comparators. Expressing `+`, `nextEps` and `J` there would mean redoing this work over a
  heavier type. NF is the ε-level fragment (below φ(2,0)) and is self-contained.
- As the memo notes, this is source-side only. It builds no raw R₂ codes beyond V+W+B and does not lift
  `RnSignedCore313` to unrestricted `ii3`. The finite-code attainment of σ remains open.
