# audit-final: second reader for the sentences of the final theorem, and the list of what a reader must read

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadWeakBaseLinKt` (98ef5cd), `RoadWeakBaseLinSrc` (cc2940b), `RoadWeakBaseLinCod` (f36df75), and `Df.good`, `Df.noDesc`, `Df.lin`, `Df.wo`, `Df.prv`, `prv_imp` in `RoadWeakBaseLinTree`. New library module: `RoadWeakBaseMain`.

## 1. Errors

**None found** in the formulas, the `tru_…` theorems or the derivability theorems.

Remarks:
1. **"`codSent` is true in ℕ ⇔ the order of the library is a well-order" has no content.** Both sides are theorems, so the equivalence holds whatever the definitions say. The same is true of `kt_std` read as a check. The check on ℕ is in the statements number by number: `cod_std`, `clt_std`, `emb_std`, `cd_tr`, `cd_onto`. `nat_main` joins these.
2. **The four formulas `dCod`, `dcLt`, `dRcg`, `dCov` need no reading, not even their types.** `rca_main` says what the three sentences mean without mentioning them; with wrong types D's `tru_…` theorems would not compile. I wrote these formulas, so another reader should confirm this point: it is enough to see that `rca_main` does not contain them.
3. Three functions, `wsh`, `whi`, `wtg` (words, `FinCanon` 67–81), have a clause only for lists; their value at other numbers is not fixed. `can` uses them at lists only (audit-method, section 3).

## 2. What was not checked

* Whether the definitions on the list in section 4 are the intended ones. For each there is an earlier second reading; I did not repeat it. I wrote `TapRow`, `TapParse`, `TapLegal` and `ForRow`, `ForParse`.
* The method (`Df`, `rec1` to `rec3`): audit-method. The proofs of `prv_iff`, `rca_iff`, `kt_wo`, `cod_lin`: earlier audits; here only their statements.
* `RoadWeakBaseFos*`, the formulas made by the tactic: not read, and not needed.
* **No reader so far is independent:** author and all readers are sessions of one model.
* `RoadWeakBaseMain` has no second reader.

## 3. The sentences

**`Prv`, `RCA`, `Tru`.** The theorems use `Prv RCA` with `Drv`, twelve rules without any mention of structures, and `RCA`, the eight basic axioms with the two schemes. The implication in `kt_cod_prv` is `Fml.imp` of the two sentences, inside the language, not an implication of Lean.

**`ktX` against PROOF.md, 1.4, symbol by symbol.** Variables count from the innermost quantifier.

| Formula | Variables | Reading |
|---|---|---|
| `atX i` | | ⟨0,i⟩+1, the code `atom i` |
| `ndX j x y z` | | ⟨j+1, ⟨x, ⟨y,z⟩+1⟩+1⟩+1, the code `node j x y z`; j+1 keeps it apart from a constant |
| `fourX` | | 1+1+1+1 |
| `treeX T` | t = v0; then i = v0, t = v1; then j,x,y,z = v3…v0, t = v4 | t ∈ T ⇔ t is a_i with i < 4, or b_j(x,y,z) with j < 4 and x, y, z ∈ T |
| `embX E` | s = v1, t = v0; under i: v2, v1; under j,x,y,z: v5, v4; under x′,y′,z′ (v2, v1, v0): s = v8, j = v6, x, y, z = v5, v4, v3 | (s,t) ∈ E ⇔ both are the same a_i; or t = b_j(x,y,z) and s ⊴ x or s ⊴ y or s ⊴ z or s = b_j(x′,y′,z′) with x′ ⊴ x, y′ ⊴ y, z′ ⊴ z |
| `funX G` | n = v1, x = v0; n, x, y = v2, v1, v0 | G is total and has one value |
| `ktX` | sets T, E, G = 2, 1, 0; n = v1, x = v0; i, j, x, y = v3…v0 | for all T, E, G: if they satisfy the clauses, and all values of G are in T, there are i < j with (G(i), G(j)) ∈ E |

This is KT(Σ). In `embX` the constant a_i has no bound i < 4 and s, t need not be trees; for values of G, which are trees, this makes no difference. T and E stand under "for all"; since exactly one of each satisfies the clauses (`treeX_iff`, `embX_iff`), "there are" gives the same (`Again.lean`).

**The other sentences**, with `tru_…`:

| Sentence | It says, in a model of RCA₀ | D's words |
|---|---|---|
| `srcSent` | no set F of the model is a function with F(n+1) < F(n) for all n, in the order of sources; F may have any numbers as values | right |
| `linSent` | `cLt` is irreflexive, transitive, total on `Cod` | right |
| `codSent` | the same, and no F with values in `Cod` descends | right |
| `covSent` | each F with values in the recognized tapes has i < j with F(i) covered by F(j) | right |
| `revSent`, `eqSent` | controls: order reversed; ≤ in place of <. Both are refuted in RCA₀ | right; `eqSent` is the weaker control, a constant sequence refutes it |

`linSent` and `codSent` leave out that the codes and the order are sets of the model (header of `LinCod`); this holds in every model.

**Restated independently** (`scratch/Again.lean`, compiles, three standard axioms) [Lean, scratch]. KT(Σ) written from PROOF.md in the pure language, without the language with pairing: clauses split by the form of the tree, ⊴ fixed on trees only, T and E under "there are". "Well-order" written as one formula in two formulas γ, l. `main_again`: for **any** γ, l that say "canonical code" and "before" in every model of RCA₀, RCA₀ derives KT ⟹ well-order. Proved from D's theorem. `kt_same`: RCA₀ derives that the two forms of KT(Σ) are equivalent.

## 4. What a sceptical reader must read

Computed by `scratch/Walk.lean`: all declarations of the project on which the *statement* of `rca_main` depends, cut at `ktSent`, `linSent`, `codSent`, whose meaning the statement gives. Functions are chosen from an existence theorem (`X_ex`); of these only the statement counts, since its clauses fix the function. In this order each notion comes after those it uses, with one exception: truth (`Eval`, `Tm.val`, `Sat`, `Tru` in `SynDef`) uses `Model`, two rows below. Docstrings are counted; parts made by Lean are not. Not listed: Mathlib's `ℕ`, `Fin`, `Set`, `List`, `LinearOrder`.

| File `RoadWeakBase…` | What | PROOF.md | Declarations: name, line (number of lines, if more than 1) | Lines | Second reader |
|---|---|---|---|---|---|
| `SynDef` | formulas, substitution, truth, bounded formulas, the axioms | — | cns 27 (2), nil 29, Tm 32 (3), Trm 36 (4), Eval 40 (5), Tm.sub 49 (3), Tm.val 52 (2), instTrmTm 63, instEvalTm 64, v0 66 (2), v1 68, X0 74 (2), Fml 83 (9), Fml.or 95, Fml.imp 96, Fml.iff 97, Fml.ex 98, Fml.exS 99, Fml.ball 100 (2), Fml.clN 103 (4), Fml.clS 107 (3), Fml.cl 110, Sat 122 (9), lft 173 (2), lftS 175, Fml.sub 176 (9), Fml.at 203 (2), Fml.next 205 (2), Fml.upS 207 (2), Bdd 221 (8), Sentence 371 (2), Tru 373 (2), basic 380 (10), indAx 391 (2), dcompAx 395 (2), RCA 398 (2) | 106 | audit-sentences (compared with Simpson, ch. I) |
| `DrvDef` | the calculus, `Prv` | — | Fml.upN 24 (2), Fml.atS 26 (2), Drv 29 (18), Prv 48 (2) | 24 | audit-sentences |
| `Model` | structures, `RCA0`, the order of the numbers | 1 | Model 24 (11), TermFn 40 (6), Sig0 47 (8), Sig1 56 (2), Pi1 58 (2), RCA0 61 (14), RCA0.instOrder 246 (10) | 53 | audit-models (`RCA0` ⇔ the axioms); equivalence with `RCA`: `rca_iff` |
| `Induct` | the pair (x+y)²+x | 1.1 | RCA0.pair 112 (2) | 2 | audit-models |
| `ClosSeq` | parts of a pair, remainder, finite sequences | 1.1 | fst 200 (2), snd 203 (2), div_ex 264 (2), rem 284 (2), len 434 (2), ent 436 (2), IsSeq 457 (2) | 14 | audit-models |
| `FinRec` | "F is a function of the model", x−1, the code of g(0),…,g(B−1) | 1.3 | Fn 52 (3), pd 176 (2), theOne 198 (2), mkS 200 (2) | 9 | audit-finite-1 |
| `FinTree` | lists, **trees and embedding** | 1.4 | cons 25, hd 26, tl 27, atom 55, node 56, lb 57 (2), t1 59, t2 60, t3 61, tr_ex 98 (2), Tr 114 (2), emb_ex 145 (3), Emb 169 (2) | 19 | audit-finite-1 |
| `FinNota` | notations below ε₀, +, ⊙ | 2.1 | om 23 (2), ex 25 (2), co 27, re 28, ins 85 (2), ad_ex 95, ad 103 (2), mp 108 (2) | 13 | audit-finite-1 |
| `FinCmp` | expressions, **the comparator** `cE` | 2.2, 2.3 | sel 24 (2), OFn 40 (3), cO 87 (2), cN_ex 92 (2), cN 106 (2), mv 115 (2), tm 117 (2), op 119 (2), xp 121, ato 122 (2), S3 156 (2), S2 159, S1 160, SE 162 (4), ST 167 (3), SC 171 (2), cmp_ex 189 (2), cE 202 (2) | 37 | audit-finite-1 |
| `FinScript` | list functions, sums, scripts, process, read | 2.4, 3.1 | app_ex 43, app 50 (2), nth_ex 57, nth 65 (2), leng_ex 73, leng 80 (2), son_ex 93, son 101 (2), sadd 108 (2), smul 114 (2), say 126, seq 127, loop 128, pa 129 (2), pb 131, scr 136 (2), lv_ex 190, lv 192 (2), sl_ex 204, sl 206 (2), sn 208 (2), cf_ex 223, cf 225 (2), items_ex 236, items 239 (2), stp 249 (3), fold_ex 255, fold 262 (2), proc 278 (2), rd_ex 296, rd 303 (2) | 49 | audit-finite-1 |
| `FinSource` | sum_E(s), sources, p⟨n⟩ (`cp`), order of sources | 3.2, 3.3 | sm_ex 24 (2), sm 28 (2), rai 69, mov 70, mp1 71 (2), mp2 73, mpk 74, mpw 75, src 88 (2), cp_ex 113 (2), cp 132 (2), sig4 190 (2), sLt 238 (2) | 21 | audit-finite-1 |
| `FinCanon` | words, digits, tidy, real, **canon** (`can`) | 4 | mns 36 (2), thr 64 (2), wsh_ex 67, whi_ex 70, wtg_ex 73, wsh 76 (2), whi 78 (2), wtg 80 (2), wjoin 97 (2), cps_ex 102, cps 109 (2), pwW_ex 116, pwW 123 (2), dig 130 (2), digs_ex 138, digs 145 (2), ldg 155 (2), clp 158 (3), tid_ex 164 (2), tid 179 (2), rais_ex 197, rais 204 (2), rea_ex 211 (3), rea 230 (2), can 245 (2) | 45 | audit-finite-1 |
| `FinBound` | first i entries, the rest | 1.1 | tak_ex 46, drp_ex 54, tak 61 (2), drp 63 | 5 | audit-finite-1 |
| `TapRow` | renamings, fixed rows, T_k, R_k, **print** (`prt`) | 5.1–5.3 | nu 25 (4), li 29 (4), row 33 (2), eact 52 (6), ract_ex 70, ract 71 (2), rrow 78 (2), act_ex 82, act 83 (2), trel 90 (2), tunr 92, tup 93 (2), tdn 95, nod 156 (2), stm 160 (2), fac 162 (2), slo 164 (2), Bl 168 (3), dbl 173 (2), T0 180 (2), Tn 182 (2), Tb_ex 188, Tb 195 (2), Lb 201 (2), tot_ex 209, tot 216 (2), snc 221 (2), dat 226 (2), pce 231 (4), wr_ex 238, wr 248 (2), frs 256 (2), mvR 260 (2), RR_ex 268 (2), RR 287 (2), prt 304 (2) | 76 | audit-finite-1 |
| `TapParse` | stream, moves, D, **the parser** (`prs`) | 5.4 | IsFir 25 (2), fir 27, elk 119 (2), ekd 121, std 122 (2), kfx 129 (2), kpc 131 (2), kun 133, evt 135 (7), wid 143 (2), nch 145 (2), ecn 177 (2), St_ex 184 (2), St 210 (2), pkK_ex 230, pkK 232 (2), pkW_ex 240, pkW 248 (2), pak 254 (2), plk 261 (2), fxd 263 (2), shf 265 (2), mdt 273 (2), fsh 278 (2), mvI 283 (4), mvO 291 (3), Mv 300 (2), dst 309 (3), DD_ex 313 (2), DD 323 (2), prs 329 (2) | 66 | audit-finite-1 |
| `TapLegal` | src(U), **canonical code, order** | 5.5 | srcT 250 (2), Cod 258 (2), cLt 261 (2) | 6 | audit-finite-1 |
| **Total** | | | 241 declarations | **545** | |

No file on this list has changed after its reading, except two comments in `SynDef`.

**What `RoadWeakBaseMain` saves.** Without it one reads in addition `KT`, `GoodPairs`, `Lin`, `WO`, `NoDescent`, `Less`, `relSet`, `IsFun`, `IsFun.val` (chosen). Without theorems on their meaning one would have to read the formulas themselves: 869 constants in place of 320 (`Walk.log`, parts made by Lean included). Most of the list, from `FinRec` on, is the definition of Mixed itself, which no theorem can shorten for all models.

## 5. The module `RoadWeakBaseMain` [Lean]

* **`rca_main`**: `Prv RCA linSent`, `Prv RCA (ktSent ⟹ codSent)`, and for every model of RCA₀ the meaning of the three sentences, written out.
* **`nat_main`**: in ℕ, `cd : Four → ℕ` and `ct : Pat → ℕ` are injective; x is a tree iff x = cd s for an s in `Four`; `Emb` is `Four.Emb`; u is a canonical code iff u = ct U for a U in `QiCode`; `cLt` is `before`.
* `nat_true`: the three sentences are true in ℕ (see remark 1 for the two equivalences there).

**On ℕ** a reader of `nat_main` needs, in place of the list above:

*New, 18 declarations, 70 lines:* `RoadWeakBaseFinSource`: sig4 190 (2); `RoadWeakBaseFinSourceStd`: Std.cw 68 (3); `RoadWeakBaseFinTree`: cons 25, atom 55, node 56, Std.cd 194 (4); `RoadWeakBaseInduct`: RCA0.pair 112 (2); `RoadWeakBaseModel`: Model 24 (11), TermFn 40 (6), Sig0 47 (8), Sig1 56 (2), Pi1 58 (2), RCA0 61 (14), standard 76 (4), instRCA0Standard 81 (2); `RoadWeakBaseTapStdRow`: Std.nn 20 (2), Std.cr 37 (2), Std.ct 39 (3).

*Of the library before, 118 declarations, 395 lines in 56 files:* `BOGainLimit`: BOGainLimit.rooted 19; `BOGainMultiplication`: BOGainMultiplication.stub 24; `BOPathAboveRelocate`: BOPath.Above.liftAt 24; `BOPathAboveSum`: BOPath.Above.leaf 48; `BOPathArityPointer`: readAt 39; `BOPathArityThread`: arityPair 42; `BOPathIndexFeedback`: capStep 65 (2); `BOPathIndexHigher`: pairAt 33; `BOPathIndexReplace`: placed 36 (2); `BOPathIndexReturn`: back 37; `BOPathIndexSubstitution`: epsStep 65; `BOPathPositionExtend`: extendBy 46 (2); `BOPathPositionFrames`: attach 51, writeAt 52, inscribe 53; `BOPathPositionLarge`: largeRows 47; `BOPathPositionLinked`: atBlock 87; `BOPathPositionSelf`: movePosition 46 (3); `BOPathProductDiagonal`: slot 34; `BOPathProductPlace`: jump 31, relabel 33; `BOPathProductRows`: stem 30; `BOPathProductSquare`: factorRows 28 (2); `BOPathWordRaise`: high 26, rise 28; `PointerCoverActions`: PointerCover.join 62; `PointerCoverCompare`: pow 24 (2), cnf 31 (5); `PointerCoverEliminate`: Script.process 26 (12), Script.read 72 (5); `PointerCoverExactCompare`: Expr 45 (6), Cnf 52 (3), Expr.wt 57 (3), cmpNONote 67 (3), cmpHead 71 (11), cnfIsNilOrd 83 (4), cmpExprFuel 92 (43), cmpExpr 162, cmpOptExp 164 (3), cnfAddOnto 168 (7), cnfAdd 176 (5), cnfMulPow 182 (5), scriptToCnf 188 (6), toExpr 195 (7), cmp 203 (2); `PointerCoverFour`: Four 21 (6), Four.Emb 35 (6); `PointerCoverIndex`: indexed 71 (2); `PointerCoverLayout`: cost 30 (4), width 35, addr 42, emit 44 (3), write 48 (3), body 52; `PointerCoverMixed`: Mixed 36 (6), rows 61 (5), tape 67; `PointerCoverNormalAmounts`: digits 29 (3); `PointerCoverNormalCollapse`: leading 24 (3), collapse 54 (5); `PointerCoverNormalImage`: canonical 47; `PointerCoverNormalLink`: target 71 (3), term 75; `PointerCoverNormalOrder`: Code 25 (2), unpack 28, before 73, QiCode 88 (2); `PointerCoverNormalRank`: form 30 (3); `PointerCoverNormalSource`: raises 24 (3), realize 41 (5); `PointerCoverNormalSum`: plus 29, copies 53 (3), powerWord 64 (3), digit 73; `PointerCoverNormalTape`: emitTape 25, rewriteTape 27, standard 29; `PointerCoverNormalTidy`: tidy 26 (3); `PointerCoverParseBase`: extendBase 21 (3); `PointerCoverParseLabels`: unshift 18, unjump 20, rename 30, Placement 40 (8), Placement.start 51 (6), Placement.child 58 (8); `PointerCoverParseLine`: readLine 21 (7); `PointerCoverParseMove`: finish 21 (4), readMove 26 (8); `PointerCoverParsePrint`: firstRows 55; `PointerCoverParseReader`: Reader 20, Placement.read 50 (12); `PointerCoverParseRows`: raiseBlock 22 (3), nextBase 26, descend 32 (7), readRows 97 (2); `PointerCoverParseStream`: readStream 21 (8); `PointerCoverParseTape`: decode 22 (4); `PointerCoverParseTrace`: Event 18 (6), Events 25, Event.child 37 (3), branch 41, spell 43 (4), pack 122 (2); `PointerCoverParseWqo`: source 20; `PointerCoverRecursive`: Diagram.fill 48 (2), Diagram.baseStep 59 (2), Diagram.following 62 (3); `PointerCoverScript`: Script 24 (8), Script.live 54 (5), Script.select 69 (6); `PointerCoverSegment`: build 43; `RawPointerWords`: RawPointerWords.Word 14; `RawBLP`: Row 33, Pat 35 (2), base 38 (2), sh 239 (2), nodeRow 296 (3); `RawTransfer`: mapRow 153 (2).

**What the comparison on ℕ does not say.** Nothing on other models. Two definitions can agree on ℕ and differ at a nonstandard number, also if both are primitive recursive: for instance, a definition of "canonical code" that also asks "and no number below U has P", where P is a test that holds for no standard number, but for some number of another model. On ℕ the addition changes nothing. So for all models the clauses in section 4 must be read; the comparison only guards against slips that already show at a standard number.

## 6. Checks

Official build of `RoadWeakBaseMain`: 5894 jobs, exit 0 (`scratch/build-summary.log`). Kernel replay: exit 0 (`scratch/kernel.log`). Axioms of `rca_main`, `nat_main`, `nat_true`: propext, Classical.choice, Quot.sound (`scratch/Walk.log`).

## 7. Suggested texts

Each old text occurs once in its file.

**`ROADMAP.md`**

Old:
> the three on tapes not audited; N:finite-linear]. The derivations exist by the completeness theorem; none is written down.

New:
> the three on tapes: second reader N:audit-final; N:finite-linear]. The derivations exist by the completeness theorem; none is written down. The result in one theorem, with the meaning of the sentences written out: `rca_main`; the list of the definitions a reader has to read: N:audit-final, section 4.

**`ROADMAP.md`**

Old:
> met by `kt_cod_prv` and `lin_prv`, once the sentences on tapes have a second reader (coding, parser and comparator are total in every model of RCA₀);

New:
> met by `kt_cod_prv` and `lin_prv` (coding, parser and comparator are total in every model of RCA₀);

**`ROADMAP.md`**

Old:
> that RCA₀ derives the theorem as one sentence; second reader pending)

New:
> that RCA₀ derives the theorem as one sentence; second reader N:audit-final, a session of the same model)

**`ROADMAP-DETAILS.md`**

Old:
> (`lanes/main/agents-2026-12-23/audit-method/NOTE.md`), the sentences on tapes have none.

New:
> (`lanes/main/agents-2026-12-23/audit-method/NOTE.md`), the sentences on tapes too (`lanes/main/agents-2026-12-23/audit-final/NOTE.md`). `rca_main` (`RoadWeakBaseMain`) joins `lin_prv` and `kt_cod_prv` with the meaning of the sentences in every model, written out; `nat_main` says that on ℕ trees, embedding, canonical codes and their order are those of the library. The second says nothing about other models; there the clauses of the definitions must be read (list in that note, section 4).

**`lanes/main/mixed/EXPOSITION.md`**

Old:
> [`kt_cod_prv`; `lin_prv` for the linear order; not audited]

New:
> [`rca_main`, which joins `kt_cod_prv` and `lin_prv`]
