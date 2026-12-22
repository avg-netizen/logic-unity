# FINITE PROOF — both reductions as explicit maps; the converse is ordinal-free; the forward direction rests on two named lemmas still proved through ranks; `RoadFiniteProofOrder` does not compile

22 December 2026 · Claude lane finite-proof (Fable 5.2) · [Lean] Candidate A · Components 5, 8, 10 · Roadmap Queue FINITE PROOF

## 1. Audit of `RoadFiniteProofOrder` (agy, released 21 December)

- **It does not build.** `lake build LogicUnity.CrossRepo.RoadFiniteProofOrder` fails with 36 errors (`order-errors.log`, `build-order.log`); no `.olean` is produced, so nothing can import it.
- The errors lie in seven declarations: `scmpCnfExpr_some` (line 1176), `scmp_swap_aux` (1305), `expr_cnf_cnf_trans` (1740), `rightAbsorb_step` (1928), `ordTrans_move_step` (2441), `scmpExpr_order_all` (3346), `scmpExpr_move_mono` (3547). Everything stated after line 1164 that concerns skew-symmetry, transitivity, congruence or monotonicity of `scmpExpr` / `scmpCnf` depends on one of them. So the module's headline results are not proved.
- What is error-free: Part 1 (lines 29–790: the order and addition on raw `ONote`, `snoteNF`, `scnf : Script → ONote`), the definitions of Part 2 (`SExpr`, `scmpExpr`, `scmpCnf`, `mixedToSExpr`, `mixedSCmp`), fuel independence (`scmpFuel_indep`, 943–1090), `scmpExpr_move`, and reflexivity (`scmpExpr_refl`, `scmpCnf_refl`). `scmpCnfExpr_eq_scmpCnf` has no error of its own but uses the failed `scmpCnfExpr_some`.
- "Ordinal-free": no kernel audit is possible for a module that does not compile. By text the file mentions no `Ordinal`, `NONote` or `repr`; it works on raw `ONote` and `ONote.cmp`, whose closure has no `Ordinal` constant (`audit.log`).
- **As a base:** the idea is needed, see §4: the repository's comparator cannot be stated without `Ordinal` in its data. But the file contains no statement relating `mixedSCmp` to `Mixed.cmp` or `before`, nothing about `Mixed.Cover`, and nothing about `canonical`. Repairing it would give transitivity of a mirror only. It was not used.

## 2. How "in RCA₀" is rendered

No object theory exists in the repository: there is no derivability predicate for RCA₀ or PRA and no class of nonstandard models. `RCA0Model` (A-R1494) is a class of ω-models; in that reading this implication carries no information, because both sides hold outright (`Parse.covers_wqo`, `qiWellOrder`) [hand]. The rendering used is therefore: **an explicit map of sequences, with a correctness proof by induction on ℕ over a statement about finitely many terms, from named lemmas about the executable relations.** It is not a derivation in the theory RCA₀.

## 3. Proved [Lean], [RoadFiniteProofReduce](../../../../../lean/LogicUnity/CrossRepo/RoadFiniteProofReduce.lean)

Notation: `Recognized U` is `(Parse.decode (epsStep 5) U).isSome`, `Covers U V` is `Parse.covers (epsStep 5) (epsStep 5) U V = true`; both decidable.

**The reduction for arbitrary relations** (`Compatible lt cov` = `trans` for `lt` and `clash : cov a b → ¬ lt b a`):
- `chain`, `bad_pair`, `bad_of_descending : Compatible lt cov → (∀ n, lt (a (n+1)) (a n)) → ∀ i j, i < j → ¬ cov (a i) (a j)`;
- `break_of_good`: a good pair i < j of any sequence gives n ∈ [i, j) where descent fails;
- `wo_of_wqo`: for any class S of sequences, WQO on S gives no descending sequence in S. The class is the same on both sides.
These have no `Ordinal` constant in their closure and use induction on j − i only.

**Forward, for canonical codes.** The map is the identity: a canonical code is a recognized tape (`std_recognized`, `code_recognized`).
- `forward (a : ℕ → QiCode) (desc : ∀ n, before (a (n+1)) (a n)) : (∀ n, Recognized (a n).val) ∧ ∀ i j, i < j → ¬ Covers (a i).val (a j).val`;
- `forward_finite`, `wo_of_tape_wqo (S : Set (ℕ → Pat))`;
- `coded_forward`: the same on number codes of tapes (`tape n := (Encodable.decode n).getD []`); the output sequence of codes is the input sequence.
- The two lemmas used: **L1** `before_trans` and **L2** `covers_clash : Covers u.val v.val → ¬ before v u`. Here they are proved through ordinal ranks (`qiWellOrder`; `Parse.covers_mono`, `represents`, `before_iff`).

**Converse, from the structural covering.** The map is the parser, `f ↦ Parse.source (epsStep 5) ∘ f`.
- `eps_segment : Segment epsStep` (the computation of `base_step` without its ordinal clauses), `source_legal`, `cover_iff_covers : Mixed.Cover (source U) (source V) ↔ Covers U V` on recognized tapes;
- `converse`: a bad sequence of recognized tapes goes to a bad sequence of legal sources;
- `tape_wqo_of_struct_wqo (S) (G) (closed : ∀ f ∈ S, source ∘ f ∈ G)`: structural WQO on G gives tape WQO on S. `closed` is the one use of set existence.
- `wo_of_struct_wqo`: the two steps composed.

## 4. Where ordinals enter (kernel closure audit, `Audit.lean`, `audit.log`)

Counts of constants named `Ordinal.*` or `Cardinal.*` reachable from a declaration, without and with the bodies of theorems:

| declaration | data only | with proofs |
|---|---|---|
| `chain`, `bad_of_descending`, `break_of_good`, `wo_of_wqo` | 0 | 0 |
| `Mixed`, `Mixed.legal`, `Mixed.Cover`, `Mixed.test`, `Parse.decode`, `Parse.covers`, `Parse.covers_iff`, `Parse.decode_spec`, `Parse.source_tape` | 0 | 0 |
| `eps_segment`, `source_legal`, `cover_iff_covers`, `converse`, `tape_wqo_of_struct_wqo` | 0 | 0 |
| `Mixed.cmp`, `canonical`, `standard`, `before` (definitions) | 57 | 381 |
| `before_trans`, `covers_clash`, `forward` | 57 | 884 |

- **The converse is ordinal-free end to end.**
- **The forward direction is not**, for two separate reasons. (i) The executable order itself is defined over `NONote`, whose normal-form predicate is stated with an `Ordinal` bound in Mathlib: 57 constants in the data of `Mixed.cmp`. No theorem about `before` as defined can have an empty count. (ii) L1 and L2 are proved by ranks: 884 against 57.

## 5. Not done; exact residual

- No derivation in the formal theory RCA₀, and no independence or strength claim.
- **Residual A (L1).** A proof of transitivity of `before` that does not go through ranks. It needs the comparator of A-R2285 restated on raw `ONote` data, a syntactic proof of its transitivity (what `RoadFiniteProofOrder` attempts and does not complete), and the equation of that comparator with `Mixed.cmp` on the image of `toExpr`.
- **Residual B (L2).** `Mixed.Cover p q` excludes `cmp q p = lt` for legal p, q, and `canonical` preserves `cmp`, both without ranks. Nothing exists towards this; it is the larger part. In the repository `Cover.cmp_ne_gt` is two lines through `Four.Emb.mono`.
- No `Primrec` or `Computable` certificate for `Recognized`, `Covers`, `standard`, `before` or `Parse.source`. They are Lean definitions with decidability instances. The forward map on codes is the identity; a certificate for the converse map would need a coding of `Mixed`, whose constructor `move` takes a function `Fin d → Mixed`.
- With A and B, `forward` would have count 57, and 0 once restated over the raw-`ONote` comparator.

## Checks

`lake build LogicUnity.CrossRepo.RoadFiniteProofReduce`: Built, Build completed successfully (5836 jobs) (`build-reduce.log`). The 17 printed axiom lists are within {propext, Classical.choice, Quot.sound}; `chain`, `bad_of_descending`, `wo_of_wqo` use propext and Quot.sound only. No `sorry`, no `native_decide`. `RoadFiniteProofOrder.lean` was not edited.

---

# Round 2 (22 December, rank-free L2 and L1): not proved; the proof obligations, read off the definitions

**Nothing was proved in Lean in this round.** No new module exists. What follows is a reading of the definitions [source: the Lean files named], graded [hand].

## Why the induction cannot run on Mixed sources alone

`Mixed.Cover p q` is `Four.Emb p.shape q.shape` (`PointerCoverFour`): the least relation closed under `atom`, `match3` (same label, three children) and the three dives `one`, `two`, `three`. With ranks, `Four.Emb.mono` (`PointerCoverPromotion`) is `act_le` (each operation is monotone in its three arguments) plus `parts` (each child is below the node).

`shape` sends `seed ↦ atom 2`, `raise t ↦ branch 3 (atom 0) (atom 0) t.shape`, `move p q d kids w ↦ branch 2 p.shape q.shape (plug (weighted d … w))`, and `plug ∘ expand` turns the parsed word (`Script`: `nil`, `say`, `seq`, `loop`) into nodes with labels 0 (sum) and 1 (product by a power), third child `atom 0`. **A derivation of `Emb p.shape q.shape` passes through subtrees of these amount terms, which are not shapes of sources.** The executable comparator is defined on sources only (`Mixed.cmp u v = cmpExpr (u.toExpr 0) (v.toExpr 0)`). So the rank-free proof needs a second sort: sub-scripts, compared through `scriptToCnf` and the comparators `cmpCnfFuel`, `cmpCnfExprFuel` that A-R2285 already defines. `expand` is structural in the script, so every subtree of an amount term is the expansion of a sub-script or a leaf; that makes the two-sorted induction possible in principle.

## The inequalities (⪯ means "the comparator does not return gt"), all at a fixed stage n unless said

1. **Order laws across the three comparators** `cmpExpr`, `cmpCnf`, `cmpCnfExpr`: skew-symmetry and transitivity for every mixed chain (expression/sum/expression and so on). This is L1 and more. agy's file attempts exactly this (`scmp_swap_aux`, `expr_cnf_cnf_trans`, `rightAbsorb_step`, `ordTrans_move_step`, `scmpExpr_order_all`) and these are the declarations that fail.
2. **Move, monotone:** p ⪯ p′, q ⪯ q′, c ⪯ c′ give `move n p q c ⪯ move n p′ q′ c′` (agy `scmpExpr_move_mono`, fails).
3. **Move, parts:** p ⪯ `move n p q c`, q ⪯ `move n p q c`, and c ⪯ `move n p q c` as a sum against an expression (agy `SubBounds`, stated, rests on a failed lemma).
4. **Leaf:** the one-term sum `[(some k, 0)]` equals k in `cmpCnfExpr` (agy `scmpCnfExpr_some`, the first failing declaration, line 1176).
5. **Sum:** `cnfAdd` is monotone in both arguments and each argument is ⪯ the sum.
6. **Product by a power:** `cnfMulPow xs f` is monotone in xs and in f, and xs ⪯ `cnfMulPow xs f`. Exponent subterms are pure, so their side needs the order and addition on `NONote` only (agy's Part 1, lines 29–790, is error-free text for this on raw `ONote`). One cross-sort inequality is needed here and has no counterpart in any file: the exponent, read as a sum, is ⪯ the product when the base script is live. `expand` drops the node when the base is dead, which is what makes it true.
7. **Raise:** `toExpr n (raise t) = toExpr (n+1) t` by definition, so `match3` at a raise node is the induction hypothesis at stage n+1. The dive needs **`toExpr n t ⪯ toExpr (n+1) t`**: raising every stage tag by one does not decrease. With ranks this is `Four.base` (base change F ≤ largeOn F). No syntactic statement of it exists.
8. **Canonical:** `cmp (canonical p) p = eq` for legal p, where `canonical p = realize 0 (form p)`. It needs that printing a reduced expression and compiling it back gives an expression equal in the comparator, and that each collapse step of `tidy` is an equality case of the comparator. In the repository both are proved through ranks (A-R2295–A-R2298).

Then L2 is: induction on the derivation of `Emb`, generalized over the stage and over the two sorts, using 2–7 at each rule and 1 to chain; 8 moves the result from the parses to the canonical codes.

## What resists

Nothing was attempted, so no inequality is known to fail. Item 1 is where the only attempt broke, in the cases where a smaller stage or position is absorbed by the larger head. Items 6 (cross-sort) and 7 have no text anywhere and are the two I would test first, since a false instance there would refute the plan and each can be checked by `decide` on small terms before any proof. Volume estimate: several thousand lines.

## The limit of the rendering, and what an object-level statement would need

In ω-models the implication is vacuous: the conclusion is a true Π¹₁ sentence (`qiWellOrder`) and so is the hypothesis (`Parse.covers_wqo`), and true Π¹₁ sentences hold in every ω-model. The map-of-sequences rendering shows which lemmas carry the argument; it does not show provability in a weak theory.

An object-level statement would need: (i) a theory, RCA₀, or for L1 and L2 alone PRA, since both are universal statements about primitive recursive relations and the reduction adds only induction on a bounded formula; (ii) a coding of tapes as numbers (`Encodable Pat` gives one) under which `decode`, `covers`, `standard` and `before` are shown `Primrec`, which the repository does not have, and for the converse a coding of `Mixed`; (iii) arithmetization of those four relations as formulas, and a consequence relation for the theory. Mathlib supplies first-order languages, structures and semantic consequence over all models, and no proof calculus; semantic consequence over all models of RCA₀ would do. None of (ii) or (iii) is built.
