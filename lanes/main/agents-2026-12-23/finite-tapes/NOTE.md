# finite-tapes: tapes, rows, print and the parser in every model of RCA₀

Target: the tape side of `finite-proof-second/PROOF.md` (section 2 "Print", "Tapes", "Parser", "Codes"; section 3, items 4 to 7 and 9; "Legality" in section 8), on top of the modules `RoadWeakBaseFin*` of `finite-models`. Words, tidy, real and the canonical source are done there.
State: six modules, 1745 lines, built officially, no `sorry`, only the three standard axioms (`scratch/Ax.log`), replayed in the kernel (`scratch/kernel.log`). Grade [Lean, definitions not audited].

## 0. Weak or missing

1. **The definitions have no second reader.** For standard tapes they are proved equal to those of the library (section 4). For nonstandard ones only their clauses speak for them: `St_def`, `DD_def`, `Tb_succ`, `RR_mov`, `wr_cons`. A reader should check these against section 2 of PROOF.md: `fir`, `evt`, `wid`, `nch`, `St`, `mvI`, `mvO`, `Mv`, `dst`, `DD`, `prs`, `Leg`, `Cod`, `cLt`, `Cov`.
2. **`parse (print p) = p` is not proved in the models** and is not needed (section 3). So it is also not shown here that every canonical legal source has a canonical code; in the model ℕ the canonical codes are exactly those of `QiCode`.
3. **Linearity of the order of codes is not finished.** `cod_eq` is its last step (same canonical source, same code). The step before it, from "incomparable" to "same canonical source", needs (8) of PROOF.md and belongs to `finite-models`. The chain of section 10 also stays there.
4. `cov_std` and `clt_std` speak of codes of tapes. A number that is not the code of a tape can still be given to `prs`; for canonical codes this does no harm, since U = print(src U) is always such a code (`cod_std` is for every number u).
5. `RoadWeakBaseTapText` is not new: it is the tape part of the check file of the third reader (`finite-proof-third/scratch/Third.lean`), taken over so that a module can import it.

## 1. The answer on induction and nonstandard lengths

**No argument of section 3 on tapes needs more than Σ⁰₁ induction, and none fails for nonstandard lengths** [Lean]. All functions of this part are functions of the model (graph a bounded formula with sets of the model as parameters), for all arguments, and all inductions are on formulas of this kind or Π⁰₁.

* *The parser (items 5 and 9).* The least certain step was that the parser calls itself on pieces that are computed during the run. It works, and more simply than on paper: **undoing a renaming does not raise the code of a tape** (`tunr_le` (`TapRow`:143), `tdn_le` (`TapRow`:148)), and neither does cutting. So every piece has a code ≤ P, and the finite table of D(m−1,k,Q) for all Q ≤ P is enough (`DD_def` (`TapParse`:327)). The set C(U) of item 5 is not needed.
* *The order of the choices.* "The first i < B with g i defined" is a function of the model for every bound B, standard or not (`Fn.fir` (`TapParse`:65)); this uses only the least number principle for bounded formulas.
* *The stream (item 9).* It needs no fuel: each event uses at least one row (`wid_ne` (`TapParse`:214)) and a possible one at most those that are there (`wid_le` (`TapParse`:163)). Its clause `St_def` (`TapParse`:222) is as in the text. This confirms the correction by the third reader; the list xs needs no bound on its length beyond a number computed from (xs, V).
* *Rows (items 4 and 7).* T_k(j) and R_k(p) satisfy their clauses for all k, j, p, also nonstandard: `Tb_succ` (`TapRow`:199), `RR_rai` (`TapRow`:297), `RR_mov` (`TapRow`:298).

## 2. Theorems in every model of RCA₀

* `fn_prt` (`TapRow`:306): print is a function of the model; `prt_congr` (`TapRow`:308): it depends only on the canonical source.
* **`fn_prs` (`TapParse`:332): the parser is a function of the model.**
* **`prs_leg` (`TapLegal`:242): what the parser returns is legal**; `srcT_leg` (`TapLegal`:254): src U is legal for every number U. The induction is on the fuel, for all k and P (`DD_leg` (`TapLegal`:221)); inside it one on the code of the rest V, for all xs (`St_ok` (`TapLegal`:112)). Both formulas are Π⁰₁.
* `cod_mem` (`TapLegal`:269), `clt_mem` (`TapLegal`:270): the canonical codes and their order are sets of the model. `cLt_trans` (`TapLegal`:272), `cLt_irrefl` (`TapLegal`:273), `cod_eq` (`TapLegal`:275).

Definitions, in short. The value 0 is "undefined", x+1 is "the value x". `Leg p`: p = 0 (the seed), or p = `rai t` with t legal, or p = `mov p q K w` with p, q and all entries of K legal, K and w lists, and w_i < |K| + i for all i < |w|. `Cod U`: `prs U ≠ 0 ∧ prt (srcT U) = U`. `cLt U V`: `sLt (can (srcT U)) (can (srcT V))`. `Cov U V`: both recognized and `Emb (sh (srcT U)) (sh (srcT V))`.

## 3. Which law of print the proof uses

Reading sections 8 and 9: only "U = print(src U) for a canonical code", which is part of its definition, and "canon p = canon q ⇒ print p = print q", which holds by definition. Together they are `cod_eq`. No law that says what the parser does on a printed tape is used.

## 4. Agreement on ℕ

`ct U` is the code of the tape U, `cm p` the code of the source p (`FinSourceStd`).
* `RR_std` (`TapStdRow`:190): the rows; **`prt_std` (`TapStdRow`:203): `prt (cm p) = ct (emitTape (epsStep 5) p)`.**
* `St_std` (`TapStdParse`:167): the stream; any fuel n ≥ |U| of the library gives the value without fuel. `DD_std` (`TapStdParse`:284). **`prs_std` (`TapStdParse`:315): `prs (ct U)` is the code of `decode (epsStep 5) U`, and 0 if that is `none`.**
* `leg_std` (`TapStdParse`:343): x is legal in the model ℕ iff it is the code of a legal `Mixed`.
* **`cod_std` (`TapStdParse`:395): u is a canonical code in the model ℕ iff u is the code of a tape in `QiCode`; `clt_std` (`TapStdParse`:412): the order is `before`; `cov_std` (`TapStdParse`:415): covering is `Covers`.** So the objects of the formal chain on ℕ are the ones of the library, not only similar ones.

## 5. Suggested text (nothing changed by me)

**ROADMAP.md**, row FINITE PROOF. Replace

> Models of RCA₀ are defined and the frame holds in them [Lean, audit C2, N:weak-base]; the larger part is open.

by

> Models of RCA₀ are defined and the frame holds in them [Lean, audit C2, N:weak-base]; tapes, print and the parser are functions of every such model and the parser returns only legal sources [Lean, `prs_leg`, definitions not audited, N:finite-tapes]; the lemmas on the comparator and the chain itself are open there.

**ROADMAP-DETAILS.md**, "Toward a proof in Lean". Replace

> Finite sequences and primitive recursion inside a model are proved since 24 December (`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean, not audited]; trees of unbounded depth as codes are not.

by

> Finite sequences and primitive recursion inside a model are proved since 24 December (`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean, not audited]. Trees, expressions and sources as codes: `RoadWeakBaseFin*` (`lanes/main/agents-2026-12-23/finite-models/NOTE.md`). Tapes, the bases T_k, the rows R_k, print and the parser: `RoadWeakBaseTap*` (`lanes/main/agents-2026-12-23/finite-tapes/NOTE.md`): in every model of RCA₀, nonstandard lengths included, they are functions of the model (`fn_prt`, `fn_prs`), the parser returns only legal sources (`prs_leg`), the canonical codes and their order are sets (`cod_mem`, `clt_mem`), and two canonical codes with the same canonical source are equal (`cod_eq`); on ℕ they are `emitTape`, `decode`, `QiCode`, `before` and `Covers` (`prt_std`, `prs_std`, `cod_std`, `clt_std`, `cov_std`) [Lean, definitions not audited]. Only Σ⁰₁ induction is used. This was the part of the totality argument with the least certainty.

The first quotation occurs once in ROADMAP.md, the second once in ROADMAP-DETAILS.md (checked by script). If `finite-models` proposes text for the same places, its text goes first.

## 6. Possible next steps

1. A second reader for the definitions of point 1 in section 0, together with those of `RoadWeakBaseFin*`.
2. After sections 6 to 8 are done in `finite-models`: linearity and the chain of section 10 for `Cod`, `cLt`, `Cov`.

## 7. Plan (written before the modules)

**Objects.** A tape is a list of rows, a row is `cons xs m` with a list xs. Each number is read as a tape; there is no condition "is a code". A partial function has the value 0 for "undefined" and x+1 for "the value x".

**Recursions.** (a) A renaming is one recursion on the list of rows. (b) T_k(j): on k, j fixed. (c) The rows for a word: the list xs of the lengths so far changes, but it is computed before the call, so `rec_size` with the length of the word as size is enough. (d) R_k(p): `rec_shift`. (e) The stream: argument (xs, V), size the code of V; the next arguments are `(xs ++ [c], V without its first c rows)`, and they lie below a bound computed from (xs, V). (f) The parser: `rec_fuel`; the step gets the finite table of D(m,k,·) on all codes ≤ P.

**The order of the choices.** One operator: `fir B g`, the first value ≠ 0 among g 0, …, g (B−1). It is a function of the model, for any B, standard or not. The links and the kids of the stream are one list of choices, links first.

**What is expected to need care.** That every piece given to the parser has a code ≤ P (undoing a renaming does not raise entries); that the stream has no fuel, while the library has one.

**Which law about print is needed.** Reading sections 8 and 9: only U = print(src U) for a canonical code, which is part of its definition, and that print p depends only on canon p. `parse (print p) = p` is not used.

| Module | Content | Lines (estimate) |
|---|---|---|
| `TapRow` | rows, renamings, bases, R_k, print | 350 |
| `TapParse` | `fir`, stream, moves, parser, their clauses | 350 |
| `TapLegal` | legal sources, soundness, canonical codes and their order | 250 |
| `TapStdRow` | on ℕ: rows and print | 300 |
| `TapStdParse` | on ℕ: parser, `QiCode`, `before` | 400 |

About 1650 lines. Estimate for the time: half an hour to an hour of my own work, most of it for the last module.

What became of it: 1547 lines in the five planned modules, and `TapText` (198 lines) in addition. The two points marked as needing care are the first and third item of section 1.
