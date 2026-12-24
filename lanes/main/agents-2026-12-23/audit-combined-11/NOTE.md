# audit-combined-11: second reader for `Soc{Src,Tree,Kru,Krs}`

24 December 2026, Claude (Opus 5.6), subagent. Read: the four modules `lean/LogicUnity/CrossRepo/RoadWeakBaseSoc*.lean` (commit 3425ca4) in full, statements, formulas and proofs, and the definitions they rest on (`Leg`, `Cod`, `cLt`, `sLt`, `prt`, `can`, `Cov`, `Rcg`, `Tre`, `Kt`, `Fe`, `Kem`, `KTl`, `Df`, `Df.ap1` to `ap4`).

**No error** in a definition, a formula or a statement. One wrong docstring (point 1). The daggers of these theorems on the page `lanes/main/weak-base/EXPOSITION.md` are gone.

## Errors and missing things

1. **Docstring of `sat_ktlY` (`SocKrs`)**: it says "for the printed embedding"; it is the weaker one (`KTl 𝔐 1 three`). The statement is right, and so are the head of the module and the docstring of `ktlYSent`. For the author to correct when the module is next touched.
2. **`treeSent` has one level k for both sources**, `urdSent` has two (k and l). This is not an accident: with two levels the statement on trees is false in every model of RCA₀ (`tree_levels` below: a source that is not raised, read at level 1, and its raise, read at level 0). The head of `SocTree` says "at a level"; the page speaks about printed rows, level 0, and is right.
3. `lsrcSent` speaks about legal sources, the older `srcSent` about all numbers. `srcSent` is the stronger sentence, and KT(Σ) gives it; the page may therefore say "source" for "legal source" in both rows.
4. `ctrSent` asks that the tapes are coded lists (`Ls`); `Rcg` alone is not enough for the proof. Whether the hypothesis can be left out was not examined.
5. `Leg` on ℕ is not compared with legality in the library by a theorem (the note `source-code-sentence` says so, point 6). For codes there is one.
6. I am not independent: all sessions are of one model, and I worked on neighbouring modules.

## Verdicts

| Item | Verdict |
|---|---|
| `dLs`, `dLeg` | by the type of `Df` each is a formula with a proof that it says `Ls`, `Leg` in every model. The clause of the recursion is `leg_iff` word for word. The clauses determine `Leg` among the Δ⁰₁ predicates of a model (check 1) |
| `lsrcSent`, `ndSent`, `src_code_prv` | right; print and parse are functions of the model, so the sequence is again a set of the model. `nd_cod_prv`, `lsrc_cod_prv` use that the linear order needs no hypothesis (`cod_lin`) |
| `urd_prv`, `prt_prv` | the quantifiers and the numbering of the variables are right; `prtSent` says {canonical codes} = print of {legal sources} |
| `ord_prv`, `prt_eq` | right; the second half follows from the first and from totality on codes |
| `tree_prv` | right; point 2 |
| `ctr_prv`, `pcv_prv` | right; rows are the tape after the three rows of the stem. In `pcvSent` the trees are those of can(p), can(q), not of p, q |
| `covcSent`, `cov_nd_prv`, `kt_covc_prv` | right; KT(Σ) is not used in `cov_nd_prv` |
| `ktl_iff` | right, for all e, n of the model. Marks 0 and 1; a subsequence with a constant mark exists by primitive recursion, after a case distinction outside the model; no more than RCA₀ is used. The mark forces "no subtrees" to be kept, which is the clause of the printed embedding |
| `ktlY`, `embsY`, `ktl_remark_prv` | `embsY` is `embsX` without the one clause "k empty implies l empty"; everything else is equal |
| refuted neighbours | `lrevSent_not` (the raises of one source ascend), `idSent_not` and `shSent_not` (seed and raised seed), `allcSent_not` (0 has no stem): each is the negation of the sentence that is meant |

## Checks

`scratch/Chk.lean`, exit 0: (1) a Δ⁰₁ predicate with the clauses of `Leg` is `Leg`; (2) the meanings of eight sentences written out again, `prtSent` and `ndSent` in another form; (3) `tree_levels`; (4) `differ`: the two embeddings of `ktl_iff` differ. The 19 theorems of the modules have the axioms propext, Classical.choice, Quot.sound. Build and kernel replay were done by the author and were not repeated.

## Suggested texts

In the texts of `source-code-sentence/NOTE.md` for ROADMAP.md and ROADMAP-DETAILS.md: "not audited" becomes "second reader N:audit-combined-11" (three times in ROADMAP.md) and "second reader `lanes/main/agents-2026-12-23/audit-combined-11/NOTE.md`" (once in ROADMAP-DETAILS.md).

**Correction, 24 December:** the remark above that no theorem compares `Leg` on ℕ with legality in the library is wrong. The theorem is `leg_std` in `RoadWeakBaseTapStdParse`; a summary is `legal_nat` (`../legal-std/NOTE.md`).
