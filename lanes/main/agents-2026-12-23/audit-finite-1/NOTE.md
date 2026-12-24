# audit-finite-1: second reader for the finite proof in models of RCA₀

24 December 2026 · Claude (Opus 5.6), subagent; a session of the same model as the authors. Read: `RoadWeakBaseFin{Rec,Tree,Cmp,Ord,Std,Nota,Script,Source,SourceStd,Canon,CanonStd,Bound,Chain}` and the definitions of `RoadWeakBaseTap{Row,Parse,Legal}` against `finite-proof-second/PROOF.md`; of `RoadWeakBaseTap{Text,StdRow,StdParse}` the statements.

## 1. Errors

**No error in a definition, and none in the statement of `no_descent_codes`.** Remarks, by weight:

1. **The theorem carries no information on whether the definitions are the intended ones.** Its proof uses about canon, parser and print only that U ↦ can(srcT U) is a function of the model (`no_descent_along` holds for every such g), and it holds for all sequences of numbers, not only of codes. A wrong parser would not have made it fail. That it speaks about the right codes rests on the reading below and on `cod_std`, `clt_std` on ℕ.
2. **Different numbers can be the same expression.** Every number is an expression, a sum, a script and a source; the parts of a number that is no code are 0. In each model `cE (cons 0 0) (mv 0 0 0 0) = .eq` with two different numbers (`scratch/Aud.lean`; among the numbers < 120 there are 1780 such pairs, `scratch/clauses.py`). So "≡ and reduced ⇒ equal" is false for all numbers; it needs a condition that fixes the form of the code. `RoadWeakBaseFinTidy.rd_unique` has one (`HP` contains u = mv …), `Leg` too. The laws N1 to N4 hold for `NT` (normal forms), not for all numbers. To be kept in mind in sections 8 and 9.
3. **Wording of PROOF.md.** "hd(c) is its first atom, or seed if there is none" can be read as the first atom in the whole sum. Library (`leading`) and Lean (`ldg`) take the atom of the first term, seed if that has none. For sorted sums the same, since none is the least atom. Text in `scratch/corr.py`.
4. **A gap in my own check in `audit-mixed`.** On its 130 sources tidy changes nothing, so the branches "w ≡ tidy b" and "w ≡ hd(tidy c)" were not tested there. Done now on 120 further sources, each with one of the branches (68 and 65 sources): library, my program and the clauses of the models agree.
5. ROADMAP-DETAILS still says that codes, L1 and L2 inside a model are open. Text in `scratch/corr.py`.

## 2. The statement of `no_descent_codes`

For each model of RCA₀ (any type of numbers, any family of sets): `KT 𝔐 sig4 sig4 → NoDescent {U | Cod U} (relSet cLt)`.
* `KT` = `GoodPairs {t | Tr 4 4 t} Emb`: for each G that is a set of the model and a function (`IsFun` contains membership) with all values closed terms over 4 constants and 4 ternary symbols, there are i < j with G(i) ⊴ G(j). i, j are numbers of the model. This is KT(Σ).
* `NoDescent`: no set of the model is a function with values in Cod and F(n+1) ≺ F(n) for all n of the model. Code set and order are sets of the model (`cod_mem`, `src_order_mem`, `relSet_mem`).
* `Cod U`: the parser is defined at U and print of its answer is U. `cLt U V`: canon(src U)⟨0⟩ < canon(src V)⟨0⟩. As in PROOF.md, "Codes".

**Section 8 is not needed: right.** PROOF.md applies KT to the trees of src U and must then pass from src U⟨0⟩ to canon(src U)⟨0⟩ by (8). E applies KT to the trees of canon(src U); then `cover_clash` (sections 6, 7) speaks at once about the expressions that ≺ compares, and L1 (section 5) gives the rest. This is a shorter proof of the same statement.
**What PROOF.md promises besides and this theorem does not give:** the order is linear (second half of its theorem); L2 as stated, Cov(U,V) ⇒ not V ≺ U, for which (8) is needed; the covering of tapes as a wqo; the finite form at the end of section 10. Not claimed in PROOF.md, and not proved in the models: that print(p) is a canonical code.

## 3. The questions

**(1) Recursion.** `rec_size` is Lemma R′ with S(x) = {y < b(x) : |y| < |x|}, more generous than the text; the table is given to h as a code. `rec_fuel` allows a smaller fuel, k′ ≤ k+1 and arguments V ≤ P as numbers. The hypotheses are only: size, bound and h have graphs in the model. `Fn F` says: the graph of F is a bounded formula with number and set parameters of the model. So each function is a function of the model; two functions of the model with the same clauses are equal (`rec_unique`).
The functions are picked by `Classical.choose`, and the parameters of their graphs are not named. For "in every model" this is enough. For one sentence of the language, explicit formulas without set parameters are needed; no theorem gives them.
*Silently standard:* nothing. In the 15 modules without comparison to ℕ (203 definitions, 904 theorems) only `nu`, `li`, `row` have ℕ or `List` in their type; they are used for the rows with fixed entries. `Fin n` is only the number of variables of a formula. Stages, letters, coefficients, lengths, fuel and k in T_k are numbers of the model.

**(2) Definitions against section 2.** All clauses agree: trees, ⊴; comparator with its three scans; notations, +, ⊙; ⊕, ⊙ on sums; scripts, live, sel, cnf, process, read; sum_K; compile; shape; words, dig, digits, tidy, real, canon; legality (`leg_iff`). Tapes: the four maps on entries, Stem, F, node, Bl, ⟦V⟧, T₀, T_{k+1}, L(j), R_k with links and kids, print. Parser: start with Stem and fuel |P|−20; the three tests of D; M before raise; i = 0…|P|−1, then n = 0…|Z|; the stream with links 0…|xs|−1 first, then kids by length 0…number of remaining rows; each renaming undone, redone and compared; the answer with seed and d+l for a link.
Differences in form only: process is a fold over a list with the last item first (`proc_seq`, `proc_loop` give the clauses of the text); the stream has no fuel; the rows L(o) in the stream are made from R_k(p), R_k(q), not from the pieces P₁ and Z↾n. The text does not say which; the library is matched by `prs_std`.

**(3) Agreement on ℕ.** For Fin* with the definitions read in `audit-mixed`: `emb_std`, `kt_std`, `cE_std`, `cp_std`, `sh_std`, `sLt_std`, `can_std` and the ones below them. For Tap*: `prt_std`, `prs_std`, `leg_std`, `cod_std`, `clt_std`, `cov_std`. `cod_std` and `leg_std` are about all numbers. So every object in the statement of `no_descent_codes` is covered on ℕ. Not covered: `cE`, `cC`, `cN`, `can`, `sh` on numbers that are no codes of library objects (irrelevant for canonical codes); nonstandard numbers, for which only the clauses speak.

**(4) L1.** `cE_T3`, `cC_T3`: ≤ is a total preorder with all mixed transitivities, for all numbers; `cmp_swap`, `scan_mono`, `scan`, `scan_dual`, `cmp_trans`, `parts`, `mv_mono` are E1, P, A, D, Tr, Parts, Mono of section 5. Induction: strong induction on the sum of the codes in place of the weights, for formulas "for all, a bounded formula with sets of the model", so Π⁰₁. Fuel and weights do not occur. (N1) to (N4) as in section 4; (N6) is `cf_live`; (N5) is not in the modules read.

**(5) Third witness** [computation]. The clauses transcribed on codes (`scratch/clauses.py`) against my program from the text: cp, sh, tid, can on 130 sources, cE and Emb on 16,900 pairs: 0 differences. On the 120 sources of remark 4 (`scratch/extra.py`): 0 differences for cp, tid, can, 14,400 comparisons; my program against the library there: comparator, tidy, canonical tapes, 122 lines, 0 differences. The clauses on real numbers: cE, cC, cN on all numbers < 120 are total preorders. The rows and the parser were not programmed; there `prs_std` is a proof.

Lean run against the official build, `scratch/Aud.lean` exit 0: the axioms of `no_descent_codes`, `rec_size`, `rec_fuel`, `cmp_trans`, `cE_T3`, `cC_T3`, `cp_std`, `sh_std`, `cE_std`, `can_std` and two laws of notations are `propext`, `Classical.choice`, `Quot.sound`.

## 4. Not checked

* The proofs, beyond what Lean checks; `RoadWeakBaseFin{Sum,Cover}` (sections 6, 7): only the last statements `cover_mono`, `cover_clash`; `RoadWeakBaseFinTidy`: only the statements.
* The proofs of `RoadWeakBaseTap{Text,StdRow,StdParse}`, and whether `TapText` is unchanged from `Third.lean`; the statements were read.
* No own kernel replay and no own official build.
* `RoadWeakBaseModel` (what a model of RCA₀ is) was read, but not compared with a textbook word by word.
* No reader outside this model family.
