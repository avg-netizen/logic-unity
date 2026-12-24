# any-base-2: the finite theorem for every base step, as one sentence

24 December 2026, Claude (Opus 5.6), subagent. Lean: `RoadWeakBaseBat{Row,Read,Ord,Bnd,Sen,Std}` (1,700 lines; about half of them are copies of older proofs, made by script), namespaces `WeakBase.Bat`, `WeakBase.Uni`, `WeakBase.Bat.Lib`. Paper proof: `../any-base/PROOF.md`.

## Missing, or different from the order

1. **The reader is not the parser.** `rdS S U` searches for the least legal source below a bound that depends on the length of U. This gives everything that was asked for (set, `Lin`, `WO`, sentences). But that the parser of the paper proof, which goes through the tape once, finds a source for each tape over T (Theorem A over T) is still not in Lean. No running time is stated.
2. **(S2), "the first row begins with 3", is still a condition.** I have neither a proof without it nor a counterexample; the only evidence that it may be unnecessary is the computation of `any-base` (three steps). For the library it costs nothing: each `Segment` has it.
3. The families of the table are not treated one by one in the final modules, since the condition (S3) is gone and `Segment T` is enough. For the older condition, `scratch/with-s3/RoadWeakBaseBatStd.lean` proves it for ε and for `capStep`, `feed`, `upgrade`, `grow`, `omegaRows`, `placed`, `embedAt`, `higher`, `movePosition`, `largeRows`, `two`, `many`, `innStep`, `ptrStep`, and for `attach`, `withReader` if the position has it [Lean, checked with exit 0, not in the library]. `feedTwo` is not in that list.
4. The derivations exist by the completeness theorem; none is written down. The proof that `stpWOSent` is true in ℕ takes KT(Σ) in ℕ from the library.
5. No second reader.

## Results [Lean]

**What a base step is.** `Base 𝔐`: a function T of the model with |T(j)| constant and not 0, a first row (3,…), and members that are rows. That is `Stp` of `RoadWeakBaseBasRow` without (S3), "no row (0,·,·,3,…)".

| step | Lean | says |
|---|---|---|
| c. B.1 | `cut`, `bad_wr`, `gt_Lb` | a row (0,·,·,3,…) of R_k(p), not the first, comes less than \|T\| rows after a beginning R_l(u), u legal; l and u are bounded by k and p, so the induction is for a Π⁰₁ statement (the second reader asked for this) |
| c. B.2, B.3 | `nb_all`, `blocks` | if R_c(a) is a proper beginning of R_{c′}(a′), the next row there is not of this form; with this U.5 holds |
| c. Theorem U | **`unique_reading`** | R_k(p) = R_l(q) over T gives p⟨k⟩ = q⟨l⟩, for every step |
| | `prt_iff`, `tp_lin`, `tp_wo`, `change`, `carry` | as in `RoadWeakBaseBasOrd`, now without (S3); `prt_ofStp`: over the older steps the print is the older one |
| a. bound | **`can_le`** | can(p) ≤ bnd(\|R_k(can p)\|); `bnd` does not depend on T |
| a. | `tp_iff`, **`tp_set`, `tp_Lin`, `tp_WO`** | the canonical tapes over T and their order are sets of the model; `Lin`; `WO` from KT(Σ) |
| b. | `st_onto`, `tru_stpLin`, `tru_stpWO`, `tru_stpUni`, `tru_stpChg` | in a model the sentences speak of all its base steps |
| b. | **`stpLin_prv`, `kt_stpWO_prv`** | RCA₀ ⊢ "for every step the canonical tapes are a linear order"; RCA₀ ⊢ KT(Σ) → "… a well-order" |
| b. | `stpUni_prv`, `stpChg_prv`, `stpWOSent_nat` | unique reading; the order is the same over any two steps; truth in ℕ |
| d. | `stB`, **`prt_stB`** | on ℕ every tape B with a first row (3,…) gives a step, and its print is the library's `emitTape B p` |
| d. | `ofSeg`, `ofSeg_T`, `seg_can` | the case B = T(5) for a `Segment T`; unique reading for the library's tapes over T |
| d. | `emit_iff`, `emit_wo`, `badT_seg` | the same for `emitTape B`; no sequence of tapes over B descends; a segment that has a row (0,·,·,3,…) |

`Jumps T F` is used nowhere: `seg_can` needs only `Segment T`.

**Why a search was enough.** In a canonical source every kid is named in the word, so each part has fewer rows than the whole, and each raise adds rows to the base. So the source of a tape with n rows is bounded by a function of n.

`DfF.recX` (in `RoadWeakBaseBatSen`) makes formulas for functions that are defined by recursion with a set as parameter; it may be useful for other sentences "for every set".

## Checks

- Official build: 5,911 jobs, exit 0. Kernel replay of the six modules: exit 0. The main theorems use only propext, Classical.choice, Quot.sound. No `sorry`.
- Page `lanes/main/weak-base/EXPOSITION.md`: three rows in place of one, with †, and a new footnote; all names on the page checked again (58 and 98 names, exit 0; `scratch/mkpage.py` has the longer import lists).
- Sources of the generated modules: `scratch/gen.py`, `gen2.py`, `gen3.py`.

A second reader should look at `Base`, `IsStp`, `st` (outside the steps it is ε), `Tp`, `tLt`, `nb_all`, and at the four sentences.

## Suggested texts

**ROADMAP.md**, old (once):
> [hand; Lean in every model of RCA₀ with one more condition on the step, `Bas.tp_wo`, `Bas.change`; second reader without an error, N:any-base, N:audit-combined-16]

new:
> [hand, second reader without an error, N:any-base, N:audit-combined-16; Lean in every model of RCA₀, `Bat.tp_WO`, `Bat.change`, and as one sentence with the step as a set variable, derivable in RCA₀ from KT(Σ), `kt_stpWO_prv`; the Lean statements have no second reader, N:any-base-2]

**ROADMAP-DETAILS.md**, old (once):
> Not in Lean: the parser over T, so the canonical tapes over T are a class there and not a set of the model.

new:
> The modules `RoadWeakBaseBat*` do the same without the condition on rows (0,·,·,3,…), so for every T as above: `Bat.nb_all` (B.2 and B.3 of the paper proof), `Bat.unique_reading`, `Bat.change`. There the canonical tapes over T are a set of the model, a linear order, and with KT(Σ) a well-order (`Bat.tp_set`, `Bat.tp_Lin`, `Bat.tp_WO`), because the source of a tape U is bounded by a function of the length of U (`Bat.can_le`). With T as a set variable these are single sentences: RCA₀ derives "for every base step the canonical tapes are a linear order" (`stpLin_prv`), the same with "well-order" from KT(Σ) (`kt_stpWO_prv`), unique reading (`stpUni_prv`), and that the order does not depend on the step (`stpChg_prv`). On ℕ each `Segment T` of the library gives such a step, with the tapes `emitTape (T 5) p` (`Bat.Lib.prt_stB`, `Bat.Lib.seg_can`) [Lean, no second reader; `lanes/main/agents-2026-12-23/any-base-2/NOTE.md`]. Not in Lean: the parser of the paper proof over T; the reader there searches below the bound. Open: whether the condition "the first row begins with 3" is needed.

**lanes/main/mixed/EXPOSITION.md**, old (once):
> In Lean, in every model of RCA₀ [`Bas.tp_lin`, `Bas.tp_wo`, `Bas.change`], there is one more condition: no row of a base step has the form (0,·,·,3,…). And there the canonical tapes over such a base are a class given by "there is a term", not yet a set of the model, since the parser over other bases is not done.

new:
> It is also in Lean, in every model of RCA₀: over every base the canonical tapes are a set of the model and a linear order, and KT(Σ) makes them a well-order [`Bat.tp_Lin`†, `Bat.tp_WO`†, `Bat.change`†]. "For every base" is one sentence there, with the base as a set variable, and RCA₀ derives it from KT(Σ) [`Uni.kt_stpWO_prv`†]. The two conditions on a base are that the number of its rows is constant and not 0, and that its first row begins with 3; every base of the library has both.
