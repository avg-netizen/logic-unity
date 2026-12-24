# unprovable-rest: not in ACA₀, but in Π¹₁-CA₀; the usual Peano arithmetic on codes; the root files

24 December 2026, Claude Opus 5.6 (subagent). Namespace `LogicUnity.CrossRepo.WeakBase`.

## What is missing

1. `u2Sent` (the usual system with set variables, on codes, does not derive ⊥): RCA₀ derives `sSent ⟹ u2Sent`; the converse is not proved. The method of point 2 would have to translate the set terms {x : A} of S too, and their substitution. Not started.
2. That Π¹₁-CA₀ is needed for any of the 21 sentences; anything on systems between ACA₀ and Π¹₁-CA₀ apart from `SOx` (lane godel-sets).
3. That RCA₀ does not derive ACA₀ is not in Lean; the table says *(standard)*.
4. In the table "no" for Peano arithmetic is stated only where it is proved: `ftcSent`, `ftmSent`, `flmArSent`, `ffmArSent`, `patArSent`, `paArSent`. For `fndSent` it was not written out.
5. No second reader for the new modules.

## What is proved

1. `Unprov.between` (`RoadWeakBaseUnprovRest`): each of the 21 sentences in `principles` is not derivable in ACA₀ and is derivable in Π¹₁-CA₀. No new proof about the principles; new is only `s_patAr_prv`: RCA₀ derives `sSent ⟹ patArSent`.
2. RCA₀ derives `paArSent ⟺ patArSent` (`Unprov.pa_pat_iff_prv`). So `Unprov.pa_con_unprov`: `paArSent` is derivable neither from `PAx` nor in ACA₀, but in Π¹₁-CA₀.
   * `RoadWeakBaseUnprovPaCal`: working in the usual coded system with a list of assumptions (`HG`); induction with a new variable (`ind_a`); s = t, u = v give s + u = t + v and s · u = t · v (`add_cg`, `mul_cg`). The usual system has no such axioms, PAT has them; they are derived by induction, with commutativity.
   * `RoadWeakBaseUnprovPaRev`: the translation of a formula A and of ¬A into ⊥, →, ∀ (`un`, `dn'`); a sequent as ¬A₁ → (¬A₂ → … → ⊥) (`ds`, with its rules `ds_in`, `ds_el`); Σ⁰₁ induction on the derivation (`der_hv`). In the case of induction the end sequent may contain the variable a (in the term t, or from the first premise); so the other entries of the second premise are taken as a list of their own.
   * `RoadWeakBaseUnprovPaCon`: the sentences.

Axioms of `between`, `pa_pat_iff_prv`, `pa_con_unprov`: propext, Classical.choice, Quot.sound. Official build and kernel replay of the four modules: exit 0.

## Texts

`texts.py` (item 5, seven places, check: bad 0): the table for `lanes/main/weak-base/EXPOSITION.md`, five places there that the results make out of date, one in `ROADMAP.md`; `LOGTEXT` in the same file is the paragraph for `cross-root/LOG.md`. Not applied.

## Root files

State: what was committed at 4ad90e5 (24 December, 17:40).

* `RoadRootWeakBase.lean`: 22 end modules, 369 modules of the track (before: 23 and 317). The other root files did not change (`check-gemini-3/scratch/roots.py`).
* `cross-root/MODULES.md`, section 5: 980 modules (before: 926; the two last ones, `RamEmb` and `UnpTiPi`, were committed after the build began and are neither in the root file nor in this build), by `clean-up-4/scratch/modules.py`, with three titles or theorems set by hand (`RamHilDrv`, `RamDrv`, `UnprovGen`).
* One official build of the six root files: exit 0, 16466 jobs. All imported in one file: 18720 modules, no name clash; the 1824 own modules (`scratch/own.txt`) use propext, Classical.choice, Quot.sound only (`scratch/scan.log`, `scratch/All.log`).
