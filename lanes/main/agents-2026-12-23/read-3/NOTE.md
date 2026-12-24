# read-3: second reading of `finite-form-pi2` and `least-eps0`

24 December 2026, Claude (Opus 5.6), subagent. I wrote neither. But I wrote the older modules `RoadWeakBaseFnf*` and `Fnl*`, whose sentences `finite-form-pi2` starts from; their second reader is N:reader-1. Marks: [Lean] (scratch files that compile, not in the library), [computed], [read].

## 1. Errors and weak points

**No error in the theorems of either target.** In the texts:

1. **`least-eps0/NOTE.md` is wrong on Gemini.** It says "The modules do not use anything of Gemini". The proof of `leastEps0` and `four_ranks` uses 16 modules of the list of modules ascribed to Gemini (`explore-1/scratch-main/gem.txt`), among them `PointerCoverExactCompare` and `RnRespectingForestWQO`. The lane's script looked only for `Gemini` and `.Dot` in the module names. They come in with the ranks ω and ω^ω (`rank_lim`, `rank_2345`, `rank_012345`, by the tape tool) and, `PointerCoverExactCompare` alone, with the tape of rank ε₀ (`seed_shorter`). `Tri.ranked`, `rank_low` use none, and the statement `LeastEps0` uses none. The statement `JointEps0` does, through the definition of `OrdZ`. Lean checks all these proofs [Lean, `scratch/Uses2.log`, `Uses3.log`].
2. **Heading of `RoadWeakBasePitCov` and of `finite-form-pi2/NOTE.md`:** "∀k ∃n θ" (NOTE: "∀k ∃n over a bounded formula"). The sentence is ∀k ∃w θ, and w is not n; the text below the headings says this correctly.
3. **My own remark in the last report** (`gentzen-sets`) was wrong: no other theorem goes through `phiSent_nat`. Section 4 has the list of what does use modules of the list.

## 2. `finite-form-pi2`

**The theorem in my words** [Lean, `scratch/AudPit.lean`]. `Q n` is a type of formulas of my own: equations and < between terms in 0, 1, +, ·, "not", "and", and "for all a < t" where t cannot contain a. No sets, no other quantifier. D(k,n): for each number s, if for all i < n the entry i of s is a list, is recognized and has at most k + i rows, then for some i < j < n the entry i is covered by the entry j; s has no bound, and "recognized" and "covered" are written out with `prs`, `sh`, `srcT`, `Emb`.

- `main_lin`: there are q in `Q 2` and p, p′ in `Q 3` such that in **every** model of RCA₀, for all k and n: (∃w q(w,k)) iff (∃n D(k,n)); D(k,n) iff ∃x p(x,n,k); not D(k,n) iff ∃x p′(x,n,k). `main_exp`: the same for 2^(k^(i+1)).
- `con_forms`: the same kind of statement, with ∀x, for the two consistency sentences.

**The questions.**

- *Form.* Yes: ∀k ∃w and then a formula with bounded quantifiers only. One formula for all models, chosen before the model.
- *Bounds hidden in the coding.* None. The language has only 0, 1, +, ·, so a bound of a quantifier is a polynomial in the variables. The large bounds (`Rp (cap (k+n)) n` for the sequences, 2^(k^(i+1)) for the rows) are values of functions whose graphs are ∃x (bounded); these values lie below w. So w is large because of the coding, and nothing about n can be read from it. In Lean (`w_is`): if q(w,k), then some n < w has D(k,n), and every larger w′ does as well.
- *The bound on the sequences loses nothing:* `good_iff` is an equivalence in every model of RCA₀; in D the number s is unbounded.
- *Same finite form as in `RoadWeakBaseKpi*`:* yes, the same constants `flmArSent`, `ffmArSent` (`all_derived`).
- *Directions:*

| Statement | Derived in |
|---|---|
| finite form ⟺ its form ∀k ∃w θ, both directions | RCA₀ |
| finite form ⟹ no contradiction in PAT, in the usual Peano arithmetic | RCA₀ |
| the form with 2^(k^(i+1)) ⟹ the form with k + i | RCA₀ |
| covering for infinite sequences ⟹ finite form | ACA₀ |
| the finite form itself | Π¹₁-CA₀ |
| no contradiction ⟹ finite form | not proved, not claimed |

  Whether less is enough in the last three rows is not said anywhere, and not by me.
- *Truth on ℕ:* `pi_nat` goes through `ffm_true`, `flm_true`, that is soundness of Π¹₁-CA₀. No module of the list. `nat_form` (scratch) says it for tapes as finite tables, also without a module of the list; the library's `flm_tapes` has only the older proof.
- *Definitions copied by script* (`PitArl`, `PitArw`, `PitArp`, `PitPat`): the type of each one names the function that it defines, and the field `sat` holds the proof; a wrong copy would not compile. I read `PitArr`, `PitFin`, `PitCov`, `PitSen` in full, the four copied modules only by this argument.

## 3. `least-eps0`

**The theorem in my words** [Lean, `scratch/AudLeast.lean`], from `RoadCrossRootPlain` (tapes and rank as worded on the page) and mathlib:

- `least`: if e is the least ordinal with ω^e = e, then 5 is the least element of {m : some valid tape with m rows has rank e}. **All valid tapes**, no class, no hypothesis.
- `small`: a valid tape with at most four rows has exactly one rank, and it is 0, 1, 2, 4, ω or ω^ω. `occur`: each of the six occurs with four rows.

**Does the list leave out a case?** No. `tapes_iff` proves that the list contains exactly the valid tapes with the given number of rows. A program of my own, written from the wording of the definition, gives 1, 7 and 112 tapes with 2, 3 and 4 rows [computed, `scratch/tapes.py`]. Its runs agree with the table of the note wherever they end:

| Tapes with 4 rows | Mine | Note |
|---|---|---|
| 96 with a short third row | 77 rank 0, 6 rank 1, 6 under rule 4, 7 cut off | 0 or 1, by proof |
| 11 with third row (0,1,2,3,4) | 1 (eight), 2 (two), 4 (one) | 1, 2 or 4 |
| last row (0,1,4,5) | rank 1 after 6570 steps | 1; 6570 steps |
| last row (2,4,5) | cut off, 4011 rows after 520 steps | 1, by proof |
| last rows (2,3,4,5), (0,1,2,3,4,5)/2 | both reach the same tape, without rule 3 | both ω^ω |
| last row (0,1,2,3,4,5)/3 | first six calls: 2, 4, 8, 16, 32, 64 | ω |

**Evaluated or proved.** Evaluated by the kernel (`decide +kernel`, no `native_decide`, three standard axioms): the split of the 112 tapes (`split4`) and of the 7 (`split3`); the runs of the 11 tapes; the test that two tapes are in the class `Tri`, and the two calls before it; the answers of the tape tool on three tapes. Proved in general: `tapes_iff`; `rank_low` for the short tapes; `Tri.ranked`, `Tri.rank_one`; that a run and an answer of the tool give the rank (`runRk_sound`, `wide_yes`); the tape with five rows (`seed_shorter`), (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,4,5)(2,3,4,5,6). The 130000 rows of the run of (2,4,5) are a remark of the lane, not used and not repeated.

`Tri`: I read the class, `rank_one` and its use; of the 700 lines of the module I read the statements, not every proof.

## 4. Truth on ℕ and the list of modules ascribed to Gemini [Lean environment, `scratch/Uses.log`]

All `RoadWeakBase*` modules; every theorem whose statement speaks of truth on ℕ, or whose name ends in `_nat`.

- **Through `phiSent_nat`:** none. It proves the statements for `phiSent` and `gamSent`, and no other constant uses it.
- **Using a module of the list, and `RnRespectingForestWQO` among them:** `ktSent_nat`, `kt_nat`, `codSent_nat`, `srcSent_nat`, `lsrcSent_nat`, `covcSent_nat`, `gfSent_nat`, `ntSent_nat`, `phiSent_nat`, `epsSent_nat`, `patSent_nat`, `patArSent_nat`, `paSent_nat`, `paArSent_nat`, `ffm_nat`, `ffmB_nat`, `ffmSent_nat`, `ffmArSent_nat`, `flmArSent_nat`, `nat_true`, `stpWOSent_nat`, `stpGoodSent_nat`.
- **Using another module of the list only:** `resC_nat`, `no_descent_nat`, `legal_nat`.
- **A proof without the list exists for:** `ktSent`, `codSent`, covering, `ffmArSent`, `flmArSent` (`RoadWeakBaseKpiNat`), and `patPi1`, `paPi1` (`pi_nat`).
- **Using none:** `ktlSent_nat`, `oneSent_nat`, `ktl_nat`, `pi1_nat`, `sSent_nat`, `u2Sent_nat`, `pi_nat`, and the others marked "-" in the log.

The list itself was not checked. Modules `Dot*` were not counted here.

## 5. Suggested texts

Each old text occurs exactly once in its file (`scratch/quotes.py`). `ROADMAP.md` names neither target, so nothing changes there.

**ROADMAP-DETAILS.md.** Old: "`RoadWeakBasePit*`, N:finite-form-pi2, no second reader yet]" New: "`RoadWeakBasePit*`, N:finite-form-pi2, second reader N:read-3]"

**lanes/main/weak-base/EXPOSITION.md**, paragraph "The form of the sentences" (it came with a3dda86, while I was reading). Every sentence of it agrees with Lean, also "w is not n: it bounds n together with a witness" (`w_is`). Its eight daggers can go. Old: "`Pit.paPi1_shape`†]. Whether simpler forms exist is not said." New: "`Pit.paPi1_shape`; all of this paragraph read by `read-3`]. Whether simpler forms exist is not said." and in the same paragraph delete the seven other "†".

**lanes/main/cross-root/EXPOSITION.md.** Old: "[`four_ranks`; no second reader yet]" New: "[`four_ranks`; second reader N:read-3]"

Old: "[`LeastFour.leastEps0`; no second reader yet]" New: "[`LeastFour.leastEps0`; second reader N:read-3]"

**lanes/main/agents-2026-12-23/least-eps0/NOTE.md.** Old: "- The modules do not use anything of Gemini. The ranks ω and ω^ω" New: "- Behind `leastEps0` and `four_ranks` stand 16 older modules of the list of modules ascribed to Gemini, in the proof only (N:read-3, section 1); `Tri.ranked` and `rank_low` use none. The ranks ω and ω^ω"

**lanes/main/PROVISIONAL-GEMINI.md.** Old: "For `flm_tapes` there is only the older proof." New: "For `flm_tapes` there is only the older proof in the library. A second case, also in the proof only: `leastEps0` and `four_ranks` (`RoadCrossRootLeastFour`) use 16 modules of the list, through the tape tool and `seed_shorter`; the statement `LeastEps0` uses none (N:read-3)."

**Docstring of `RoadWeakBasePitCov`** (when the file is next changed). Old: "as sentences ∀k ∃n θ with bounded θ" New: "as sentences ∀k ∃w θ with bounded θ"

## 6. Not checked

The builds and kernel replays of the lanes were not repeated; their logs say exit 0. The proof of the tape tool (`wide_yes`), of `seed_shorter` and of `short_prefix_ranked` was not read. No safeguard stop.
