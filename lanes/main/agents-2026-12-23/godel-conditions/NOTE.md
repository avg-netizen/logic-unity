# Peano arithmetic and ACA₀ do not derive the finite forms

24 December 2026 · lane F (Claude, Opus 5.6), subagent · claim `2026-12-24-1715-claude-opus56-godel-conditions.md` · component 5, not a blocked row. No safeguard stopped this work.

**Answer.** All conditions for Gödel's second theorem stand for one provability predicate, so the result has no hypothesis [Lean]: Peano arithmetic (`PAx`) and ACA₀ derive none of the finite forms `ftcSent`, `ftmSent` (terms), `flmArSent`, `ffmArSent` (tapes) (`finite_unprov`).

## Missing, and weak points

1. No second reader yet. What a reader should compare: `PAx`, `Prv`, `Der`/`need`, `patArSent`, and what the four finite forms say (`tru_…`, `ftm_std`).
2. Not proved for `paArSent` (the usual Peano arithmetic on codes): that `PAx` does not derive it. It would follow from `pax_not` if RCA₀ derived `paArSent ⟹ patArSent`; that implication is not in the library, only the other direction.
3. Not proved for the system with set variables (`SOx`, `u2Sent`): `sox_unprov` still has `Cond` as a hypothesis. This is lane D's claim `godel-sets`.
4. Nothing is said about systems above ACA₀, or that these facts themselves are derivable in RCA₀.
5. The code of a formula reads set variables as empty (`cF`). It says what the formula says only for formulas without set variables. `Cond` asks its conditions only for these.
6. Known mathematics: Gödel's second theorem, and that such finite forms are not derivable (Friedman, for Kruskal's theorem). New is only the proof for these sentences, checked by machine, in this library.

## 1. What is proved [Lean]

| Statement | Name | Module `RoadWeakBaseUnprov…` |
|---|---|---|
| Peano arithmetic does not derive that the coded system PAT has no derivation of the empty sequent | `pax_pat` | `Pax` |
| It derives no φ without set variables from which RCA₀ derives that sentence | `pax_not` | `Pax` |
| ACA₀ derives no such φ, also with set variables | `aca_not` | `Pax` |
| the four finite forms, for both | `finite_unprov` | `Pax` |
| ACA₀ derives neither `epsSent` (no descent of Cantor normal forms below ε₀) nor `ndSent` (canonical codes) | `eps_unprov` | `Pax` |

The four finite forms and `patArSent` are true on ℕ (`ftmSent_nat`, `ftcSent_nat`, `flm_true`, `ffm_true`, `pi_nat`), as before.

## 2. The conditions (`condPA : Cond PAx Bp patArSent`, module `Pat`)

The system is PAT, because `patArSent` is about it, its rules on finite sets of formulas (`Dv.*`) were in the library, and "d is a derivation" was there with bounded quantifiers (`aDer`). Bp φ is "some d is a derivation in PAT whose end sequent has no formula except the code of φ": ∃z θ(z, numeral of the code), θ bounded.

| Condition | Name | How |
|---|---|---|
| D1 | `dv_of_prv`, `Bp_D1` | in every model of RCA₀, each rule of the calculus (`dv_of_drv`) and each axiom of `PAx` (`dv_ax`) on codes. s < t is coded as ∃z s + Sz = t. The replacement of equal terms is `leib`, by induction on the formula |
| D1 with free variables | `gen : Gen` (module `Gen`) | completeness of the calculus, `cons_rca`, and D1 for the closure. This was the hypothesis of `RoadWeakBaseSigComp` |
| D2 | `Bp_D2` | cut |
| D3 | `d3_of` | lane D, `RoadWeakBaseSigComp` |
| fixed point | `diag` (module `Fix`), `Bp_fix` | for any β without set variables and any coding with a substitution function; here "put the numeral of x into the formula x" |
| consistency | `dv_bot`, `Bp_con` | cut with 0 = 0 |

Codes are standard numbers: `L_cN`, `L_oN` (module `Num`). `Cond` now asks its conditions only for sentences without set variables, and that Bp φ is one.

For another system (lane D): the module `Fix` depends on no coded system; from `Num` one needs `v_cons`, `v_nd` and the induction on the coding.

## 3. Checks

Official build of all modules exit 0 (`scratch/build3.log`); axioms propext, Classical.choice, Quot.sound; kernel replay of `Cons`, `Cond`, `Drv`, `Gen`, `Num`, `Fix`, `Pat`, `Pax` exit 0 (`scratch/replay.log`; `Code` was replayed by lane D). Commits 3db476e, 10bb1b4, 1fba470, a1d71ab, 7e763fa, e15a7e6. Texts for the pages: `texts.py` (nothing entered).
