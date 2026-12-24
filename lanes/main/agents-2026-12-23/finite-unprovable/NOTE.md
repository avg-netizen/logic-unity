# finite-unprovable: which way to "Peano arithmetic does not derive the finite form"

24 December 2026, lane F (Claude, Opus 5.6). Claim: `2026-12-24-1708-claude-opus56-finite-unprovable.md`. Component 5. No safeguard stopped this work.

## Missing, first

1. **Not proved: that Peano arithmetic, or the system with set variables, does not derive the finite form.** No page should say it. It is proved only under conditions that are written out as hypotheses (`Cond`) and are not proved for any provability predicate.
2. `PAx`, Peano arithmetic as a set of sentences, was not compared with the coded system (`HDer`, `Der`) or with `UsualPa.PA`. This comparison is the first of the missing pieces below.
3. All sizes below are estimates from modules of the same kind, not counts.
4. No second reader for the two modules.

## 1. The chain [Lean]

What has to be derivable in the system itself is the implication. `ftc_pa_prv` is a derivation in RCA₀, and RCA₀ has sets. The library had no conservation theorem. Now, in `RoadWeakBaseUnprovCons`:

- `PAx`: the eight basic axioms, and induction for every formula without set variables, with parameters. `ar_pax`: no axiom has a set variable. `pax_nat`: true on ℕ.
- **`exm_rca`**: over a model of `PAx`, the same numbers with the sets given by such formulas with parameters are a model of RCA₀; `exm_aca`: also of ACA₀.
- **`cons_rca`, `cons_aca`**: a sentence without set variables that RCA₀, or ACA₀, derives is derivable from `PAx`. (Well known; new only in this library. Conservation over IΣ₁ was not done and is not needed.)
- **`ftc_pa_pax` : `Prv PAx (ftcSent ⟹ paArSent)`**, `ftc_pat_pax`, `ftm_pa_pax`. `unprov_of`: if `PAx` does not derive `paArSent`, or not `patArSent`, then it derives neither `ftcSent` nor `ftmSent`.

For the system with set variables no conservation is needed: `SOx` (ACA₀ and induction for all formulas) contains RCA₀, so `ftm_u2_sox : Prv SOx (ftmSent ⟹ u2Sent)`.

`RoadWeakBaseUnprovCond`: `Cond T B C` is the list of conditions (D1, D2, D3, a fixed point, and that C excludes a derivation of ⊥); `Cond.second`: for T true on ℕ they give `¬ Prv T C`. Hence `pax_unprov`, `sox_unprov`, under the conditions.

## 2. The three routes

### (a) Gödel's second theorem for our own coded arithmetic

Take B φ = "some d with `Der d` has only the code of φ in `need d`" (system PAT), C = `patArSent`. All conditions can be shown in the models, as everything here; `prv_iff` gives the derivations.

| Piece | There | Missing | Lines, estimate |
|---|---|---|---|
| implication inside `PAx` | done, section 1 | – | – |
| D1: what `PAx` derives has a code in every model | the rules `Dv.*`, `idn`, codes of formulas and substitution (`GtzStdTr`, `GtzStdPa`), but for mathlib's formulas and `UsualPa.PA` | the same for `Fml` and the calculus `Drv`: a code for each formula (s < t as ∃z s + Sz = t, set variables read as empty), one case for each rule and axiom | 300–400 |
| D2, and that B ⊥ contradicts `patArSent` | `Dv.cut`, `Dv.impE` | a few lines each | 40 |
| B as a formula ∃x θ, θ bounded | **the class `Pf`, with `aDer`, `afnee`, `patDec`** (`RoadWeakBasePit*`) | the number of φ as a term | 50 |
| D3 | `Dv.*`; Σ⁰₁ induction in each model | for each bounded θ: if θ is true at numbers of the model, there is a derivation of θ at their numerals, and the same for ¬θ. Induction on θ; sums, products and < of numerals and ∀x < n by induction inside the model | 400–500 |
| fixed point | `ins`, the recursion rule `PfF.rec1` | the function m ↦ numeral of m, "the formula m at its own number", and that its codes are right | 150–200 |

Together about 1000 to 1200 lines. No new idea is needed. The riskiest piece is D3, because θ comes out of `Pf` with quantifiers in de Bruijn form and must be coded in the form of PAT.

For `SOx` and `u2Sent` two things are added: `Der` or `HDer` of the system S as a class `Pf` (for PAT this took `PitPat` and `PitArp`, 319 lines, partly by script), and D1 with the rules for set variables (the rules `Dv.*` are in `GtsDv`). D3 and the fixed point have the same proofs. I would do it after `PAx`.

### (b) FormalizedFormalLogic/Foundation

Read from a copy of commit 551b895 (23 December 2026), in the scratch directory of this session, not in the repository. I did not build it; what follows is from reading.

- Licence Apache 2.0. Lean 4.37.0, mathlib v4.37.0. Ours: Lean 4.32.0-rc1, mathlib at commit 360da6f.
- `FFL.FirstOrder.Arithmetic.consistent_unprovable`: for T with a Σ₁ presentation that contains IΣ₁ and is consistent, `T ⊬ T.consistent`. `𝗣𝗔` is treated (`Examples.lean`). The module with its imports from there: 151 files, about 51,000 lines.
- Its `𝗣𝗔`: other axioms of ordered rings, induction for all formulas, a one-sided sequent calculus. It works in models of IΣ₁, as we work in models of RCA₀. ACA₀ is defined there; I found no second theorem for it.
- **The distance:** its consistency sentence is about its own codes. To use it for ours, one must show in every model that a code of its derivation of ⊥ gives one of ours: a translation of its codes by recursion inside the model, as long as D1 and part of D3 together, and written for two libraries at once. The parts of (a) that would be saved are D3 and the fixed point.
- **As a dependency it would mean:** raising Lean and mathlib from 4.32 to 4.37 for the project (the finite form for terms alone rests on 3632 modules, 878,000 lines), and one more library that fixes the version from then on. That is for the user to decide. I do not recommend it.
- It is useful to read for the order of steps: its D3 takes 195 lines after about 800 lines on equality and basic arithmetic, its fixed point 322.

### (c) By growth, without Gödel [hand, a sketch, not checked]

If Peano arithmetic derives ∀k ∃n θ(k, n), run the reduction of PAT on the derivation with a number a for k, and always go to a false premise. It ends at a witness n for a, and the notations on the way descend. Slowed down, they give a bad sequence of terms longer than n, for a start value K that depends on the derivation and on a. If K ≤ a for some large a, this contradicts the choice of n. No Hardy functions and no coding of provability are needed.

- There: the reduction and its measures, for the empty end sequent only (`GtzRed`, `FnfTree`); the slowing down (`slow1`); the finite form with bounded θ, for tapes only (`flmPi2`).
- Missing: the reduction with a formula left in the end sequent; the bounds on numbers for it; `ftcSent` in the form ∀k ∃w θ, or another way to choose false premises; and **that K grows more slowly than a**. The present bound asks for K at least as large as the tree and for an assignment without numbers (`seq_wg`), so it does not say this.
- About 1000 to 1500 lines, with a real risk at the last point; the whole again for the system S.
- It gives more: a function that Peano arithmetic does not show to be total.

## 3. Recommendation

**Route (a), for `PAx` first.** It needs no dependency, its pieces are known, and the part that usually costs most, a Σ⁰₁ form of "d is a derivation", is already in the library. The first lemma, the implication inside `PAx`, is done. Next: D1.

With it the sentence would be: Peano arithmetic (`PAx`) does not derive that among sufficiently many terms over c and f, the i-th with at most k + i symbols, one is embedded in a later one. That finite forms of Kruskal's theorem are not provable in such systems is known (N:finite-terms, section 4); new would be the check in Lean for these symbols and this bound.

## Files and checks

`lean/LogicUnity/CrossRepo/RoadWeakBaseUnprovCons.lean`, `RoadWeakBaseUnprovCond.lean`. Official build 7088 jobs, exit 0 (`scratch/build.log`, not committed); axioms propext, Classical.choice, Quot.sound; no `sorry`. No existing file changed; `RoadRootWeakBase` does not import them yet. `texts.py`: two texts for the pages, on the implication only.
