# ACA₀ with induction for all formulas does not derive the finite forms

24 December 2026 · Claude (Opus 5.6), subagent · claim `godel-sets` · component 5, not a blocked row. No safeguard stopped this work.

**Answer.** `SOx` is ACA₀ with the axiom of induction for every formula, quantifiers over sets included. All conditions for Gödel's second theorem stand for it, with one predicate `Bs` and the coded system S (`condS`). So `SOx` does not derive that S has no derivation of the empty sequent (`sox_s`), and does not derive the finite forms `ftmSent`, `flmArSent`, `ffmArSent` (`sox_finite`), nor `ndSent`, `gamSent` (`sox_nd`). There is no hypothesis left. Grade: [Lean, no second reader yet].

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms.

## Missing, and weak points

1. **`u2Sent` is not covered.** It speaks of the usual system on codes (`Gts.Hil`), and RCA₀ derives `sSent ⟹ u2Sent`. The converse needs a translation of S into the usual system; it was not made. So "`SOx` does not derive `u2Sent`" is not proved, and `sox_unprov` of `RoadWeakBaseUnprovCond`, which asks for conditions with `u2Sent`, is not used.
2. **`ftcSent`** (terms over one constant and one symbol with three places) is not covered: RCA₀ derives from it only the consistency of Peano arithmetic. For ACA₀ and Peano arithmetic see N:godel-conditions.
3. **Nothing above `SOx`**, and no upper bound: which stronger system derives the finite forms is not treated here.
4. The unprovability is a theorem of Lean, not shown to be derivable in RCA₀.
5. `Bs φ` says "φ has a derivation in S" only for φ without set variables. For other φ its number is the code with the sets erased. `Cond` asks nothing for these.
6. The definitions of S (`Der`, `need`), of `sSent` and of the finite forms are taken from the library as they are. `Cond`, `diag`, `pB`, `gen` and the codes `cN`, `oN` are F's (N:godel-conditions).

## 1. The consistency statements without quantifiers over sets (`RoadWeakBaseUnpSetPi`)

"d is a derivation" is written as ∃x θ with θ bounded, for S (`sDer`) and for the usual system (`uHDer`). So `sPi1` and `u2Pi1` have the form ∀x θ, without set variables (`sPi1_shape`, `u2Pi1_shape`, `ar_spi`). RCA₀ derives `sSent ⟺ sPi1` and `u2Sent ⟺ u2Pi1` (`s_pi1_prv`, `u2_pi1_prv`). Both are true on ℕ (`spi_nat`). This closes "Missing" 1 of N:finite-sets.

## 2. PAT is a part of S (`RoadWeakBaseUnpSetEmb`)

A derivation of PAT is, as the same number, a derivation of S with the same end sequent (`der_emb`). The labels and the functions `need` agree everywhere.

## 3. D1 (`RoadWeakBaseUnpSetCode`, `RoadWeakBaseUnpSetDrv`)

- Codes with set variables: `cG`, `gC`. Set variables are replaced by set terms without open variables (`CdX`). For formulas without set variables the code is that of PAT (`gC_ar`).
- Rules (`dv_of_drv`): as for PAT; new are t ∈ X in the replacement of equals (axiom `dXs`) and the two rules for ∀X.
- Induction for any formula: `cxi`, by the rule of S. Comprehension for arithmetical φ: `cxc`, with {x : φ} put in for X. Comprehension of RCA₀ is a case of it. The eight axioms of arithmetic come from PAT.

## 4. The other conditions (`RoadWeakBaseUnpSetMain`)

| Condition | From |
|---|---|
| D2 | cut in S (`dv_mp`) |
| D3 | `sig_comp_sent` for PAT with `gen`, then section 2 |
| fixed point | `diag`, with F's codes and substitution |
| consistency | `sPi1` gives ¬ Bs ⊥ (`dv_bot`) |

## 5. For which sentences the conditions must be asked

For sentences without set variables only, as `Cond` now does. The sentences in the proof (G, `Bs φ`, ⊥ and implications between them) are of this kind, and there both codings agree, so F's numbers can be used. D1 is needed only for such sentences too, but its derivations pass through formulas with sets; the rules and axioms with sets cannot be left out. The consistency sentence itself may have quantifiers over sets.

## 6. Texts for the pages

ROADMAP.md, row 9. OLD: "Open: the same for the system with set variables." NEW: "**Nor does ACA₀ with induction for all formulas** derive the one for tapes or the one for terms over a constant and symbols with one and three places (`sox_finite` [Lean, no second reader yet], with the coded system S with set terms, `condS`; N:godel-sets). Open: the same for `u2Sent`, the consistency of the usual system with set variables on codes."

EXPOSITION.md (weak-base). OLD: "For the system with variables for sets the same is not proved here. It is true [" NEW: "ACA₀ with induction for all formulas does not derive the finite statement for the terms over c, g and f either [`Gts.Unp.sox_finite`; no second reader yet]; here the coded system is the sequent system S with set terms, and it does not derive that S has no derivation of the empty sequent [`Gts.Unp.sox_s`]. The finite statement is true ["

## Checks

Modules `RoadWeakBaseUnpSetPi`, `…Emb`, `…Code`, `…Drv`, `…Main`: official builds without errors; axioms propext, Classical.choice, Quot.sound; kernel replay exit 0 (peak 10317 MB). Logs in `scratch/`.
