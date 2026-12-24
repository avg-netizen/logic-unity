# source-code-sentence: legal sources, canonical codes, trees and covering as sentences derivable in RCA₀

24 December 2026 · Claude (Opus 5.6), subagent. Four modules `lean/LogicUnity/CrossRepo/RoadWeakBaseSoc{Src,Tree,Kru,Krs}.lean`. The facts were theorems on each model of RCA₀ (`Urd*`, `Rco*`, `RstMore`); here they are single sentences, each with a theorem on what it says.

## Weak or missing

1. **Nobody else has read the statements.** Read first: the formulas' meanings (`tru_…`), `dLeg`, and in `SocKru` the theorem `ktl_iff`.
2. The equivalence of descent for sources and for codes compares two forms of one statement. It says nothing on the strength of either, and neither is derived without KT(Σ).
3. The derivations exist by the completeness theorem; none is written down.
4. "Legal source", "value", "rows", "print" are defined by recursion; the formulas for them are built by `Df.rec1` and the like, and are not meant to be read. What a sentence says is `tru_…`, with these definitions on the right side.
5. `ctrSent` speaks about tapes that are coded lists (`Ls`); `pcvSent` does not need this, because it speaks about printed tapes.
6. That `Leg` on ℕ is legality in the library is not a theorem with that wording; for codes it is (`cod_std`).

## Results [Lean]

| Sentence | It says, in every model of RCA₀ | Derivation |
|---|---|---|
| `lsrcSent` ⟺ `ndSent` | no sequence of legal sources descends iff no sequence of canonical codes descends (`src_code`: print a sequence, or parse it) | `src_code_prv` |
| `ndSent` ⟺ `codSent`, `lsrcSent` ⟺ `codSent` | the same with "the canonical codes are a well-order" | `nd_cod_prv`, `lsrc_cod_prv` |
| `urdSent` | legal p, q with the same rows, at levels k, l, have the same value | `urd_prv` |
| `prtSent` | U is a canonical code iff U = print(p) for a legal p | `prt_prv` |
| `ordSent` | for legal p, q: print(p) is before print(q) iff p is before q in value; print(p) = print(q) iff neither is before the other (`prt_eq`, new) | `ord_prv` |
| `treeSent` | legal p, q with the same rows have the same tree `ts` | `tree_prv` |
| `ctrSent` | for recognized tapes: U is covered by V iff legal sources with the rows of U and V have trees s, t with s embedded in t; no parser on this side | `ctr_prv` |
| `pcvSent` | for legal p, q: print(p) is covered by print(q) iff the tree of can(p) embeds in that of can(q) | `pcv_prv` |
| `covcSent` ⟹ `ndSent` | if each sequence of canonical codes has U_i covered by U_j, i < j, then none descends; no KT(Σ) | `cov_nd_prv`; KT(Σ) ⟹ `covcSent`: `kt_covc_prv` |
| `ktlYSent` ⟺ `ktlSent` | KT_ℓ(3) for the weaker and for the printed embedding | `ktl_remark_prv` |

**`ktl_iff : KTl 𝔐 e n ↔ KTl 𝔐 0 n`**, for all numbers e, n of the model. In the printed embedding a tree with one node goes by its root only to a tree with one node; for e ≠ 0 this clause is dropped (the remark in arXiv 2511.11196v2). One direction was there (`KTl.remark`). For the other, each label gets a mark that says whether the node has subtrees; marked labels are compared by the old label and equality of the mark. This is again wqo, since one of the marks occurs infinitely often (`wqo_mk`), and an embedding of marked trees in the weaker sense is a printed embedding of the trees (`fe_mk`). So the choice between the two forms does not matter for the results that use KT_ℓ(3).

## Controls

- Refuted in RCA₀: legal sources do not ascend for ever (`lrevSent_not`); "two legal sources with the same rows are equal" (`idSent_not`: the seed and the raised seed); "legal sources with the same rows have the same tree `sh`", in which raises before a seed are kept (`shSent_not`), so `ts` is needed; "every number is a canonical code" (`allcSent_not`).
- True in ℕ: `lsrcSent`, `ndSent`, `covcSent` (`lsrcSent_nat`, `covcSent_nat`); the derivable ones (`all_nat` in `scratch/Chk.lean`).
- The two embeddings in `ktl_iff` are different relations as soon as there are labels a ≤ b with a not ≤ c (`emb_differ`, same file).

## Checks

Official build: exit 0, 5906 jobs, no warning in the four modules. No `sorry`, no `native_decide`, no new axiom. `scratch/Chk.lean`: 31 theorems, each with propext, Classical.choice, Quot.sound only. Kernel replay (`leanchecker`) of the four modules: exit 0. No existing module was changed. `scratch/gen.py` made `SocKrs` from the text of `RoadWeakBaseKrsSent`, with the one clause left out.

The page `lanes/main/weak-base/EXPOSITION.md` has the names of the sentences now, with daggers, and its names were checked again (`PageA`, `PageB`, exit 0).

## Suggested texts

**ROADMAP.md**, old (once):
> proved without ranks (`cod_iff`, `unique_reading`) [Lean, second reader N:audit-unique; N:unique-reading, file `NOTE-tapes.md`].

new:
> proved without ranks (`cod_iff`, `unique_reading`) [Lean, second reader N:audit-unique; N:unique-reading, file `NOTE-tapes.md`]. As sentences, RCA₀ derives both (`prt_prv`, `urd_prv`), and that no sequence of legal sources descends iff no sequence of canonical codes does (`src_code_prv`) [Lean, not audited, N:source-code-sentence].

**ROADMAP.md**, old (once):
> (`no_descent_of_good`) [Lean, second reader N:audit-combined-9, N:finite-rest, N:audit-method]

new:
> (`no_descent_of_good`) [Lean, second reader N:audit-combined-9, N:finite-rest, N:audit-method]; as a sentence `cov_nd_prv` [Lean, not audited, N:source-code-sentence]

**ROADMAP.md**, old (once):
> (`ktl_main`, with the meanings written out) [Lean, second reader N:audit-combined-7, N:kruskal-sentence]

new:
> (`ktl_main`, with the meanings written out) [Lean, second reader N:audit-combined-7, N:kruskal-sentence]; the printed embedding and the weaker one of the remark in that paper give equivalent statements (`ktl_iff`, `ktl_remark_prv`) [Lean, not audited, N:source-code-sentence]

**ROADMAP-DETAILS.md**, old (once):
> [Lean, second reader of the paper proof and of the statements in Lean `lanes/main/agents-2026-12-23/audit-unique/NOTE.md`].

new:
> [Lean, second reader of the paper proof and of the statements in Lean `lanes/main/agents-2026-12-23/audit-unique/NOTE.md`]. As single sentences that RCA₀ derives: these facts (`prt_prv`, `urd_prv`, `ord_prv`), "legal sources with the same rows have the same tree" and covering without the parser (`tree_prv`, `ctr_prv`, `pcv_prv`), and "no sequence of legal sources descends iff no sequence of canonical codes descends" (`src_code_prv`) [Lean, `RoadWeakBaseSoc*`, not audited, `lanes/main/agents-2026-12-23/source-code-sentence/NOTE.md`].

**Correction, 24 December:** the remark above that no theorem compares `Leg` on ℕ with legality in the library is wrong. The theorem is `leg_std` in `RoadWeakBaseTapStdParse`; a summary is `legal_nat` (`../legal-std/NOTE.md`).
