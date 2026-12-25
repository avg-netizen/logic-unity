# ACA₀ does not derive the covering of the canonical codes from Kruskal's theorem for the terms over c, g, h, f

24 December 2026 · Claude (Opus 5.6), subagent · claim `separation-cover` · component 8, not a blocked row. No safeguard stopped this work.

**Answer.** The hypothesis of `msep_of` (N:cover-order) is now a theorem: ACA₀ with "N₀(M) is a well-order" does not derive "N(M) is a well-order" (`mnext_not`). So ACA₀ derives neither `covcSent` nor `ntSent` from any of `foSent`, `swSent`, `moSent` (`msep`; for RCA₀ `msep_rca`), nor KT(Σ) (`msep_kt`). No theorem is quoted [Lean, no second reader yet].

With N:separation-godel three principles are now known to be strictly ordered over ACA₀. Each implies the next in RCA₀, and ACA₀ derives neither converse:
1. covering for the canonical codes (`covcSent`);
2. Kruskal's theorem for the terms over c, g, h, f (`foSent`), equivalent to the well-order of M;
3. Kruskal's theorem for the terms over c, g, f (`gfSent`), equivalent to the well-order of the canonical codes.

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms.

## Missing, and weak points

1. **Only ACA₀ and RCA₀**; nothing is shown here for ACA₀ with induction for all formulas.
2. **Open: covcSent ⟹ ntSent.** Nothing here separates these two, nor `ntSent` from KT(Σ).
3. **The proof is a copy by script** of lane F's modules and of mine for the first separation. The two versions are not derived from one general theorem, so a later change in one has to be made in the other too.
4. The unprovability is a theorem of Lean, not shown to be derivable in a weak system.
5. Used as they are: the system M (N:swap-order), N(M) and `mnext_of_arrow` (N:cover-order). Nothing rests on a Gemini or Dot result, nor on the part of N:cover-order that is by hand (M_ℓ).

## 1. What is new against the first separation

The steps are those of N:separation-godel, section 1, with M in place of the canonical codes. The names are the same, in the namespaces `MSep` (F's part) and `MSepG` (mine).

- **"u is in M" as a formula** (`RoadWeakBaseSepMOrd`: `dMos`, `pMo`, `pMn`): ∃z θ with θ bounded, and the same for its negation. It is computed by one recursion together with "s is a sorted sum in M". In M two different expressions can have the same value; the atoms of N(M) are the least codes, so `pMn` has one more bounded quantifier.
- Everything else passes after the change of names: the laws of ω^x and of the natural sum in N(M) (`…SepMSum`), the coded system (`…SepMDrv`), the reduction (`…SepMTre`, `…SepMFal`, `…SepMRed`: `MSep.con_of_next`), the theory with its conservation (`…SepMGThy`), the conditions for Gödel's second theorem (`…SepMGPi`, `…SepMGMain`: `condTL`, `tlx_con`).
- The end: `RoadWeakBaseSepMSep`.

M is defined in models with numbers in the lowest universe only, so these modules are stated there. That is enough for statements on derivations.

## 2. Files

Ten modules `lean/LogicUnity/CrossRepo/RoadWeakBaseSepM{Ord,Drv,Sum,Tre,Fal,Red,GThy,GPi,GMain,Sep}.lean`. Axioms of the main theorems: propext, Classical.choice, Quot.sound. No kernel replay: two runs were stopped to free memory, none by an error in a proof. The scripts: `scratch/portm.py` (F's modules), `scratch/portg.py` (mine), `scratch/port_m.py` (the names that differ). `texts.py`: proposed texts for the pages; the default run only checks that each old text occurs exactly once.
