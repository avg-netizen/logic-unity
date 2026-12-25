# The first separation for ACA₀ with induction for all formulas: the theory and Gödel's second theorem

24 December 2026 · Claude (Opus 5.6), subagent · claim `separation-full` (second half; the reduction is lane F's) · component 8, not a blocked row. No safeguard stopped this work.

**Answer.** ACA₀ with induction for all formulas derives none of the implications from `gfSent`, `ndSent`, `codSent` to `moSent`, `swSent`, `foSent`, `covcSent`, `ntSent`, `ktSent` (`Gts.SepFG.full`) [Lean, no hypothesis left, no theorem quoted; no second reader yet].

Let `TCo` be ACA₀ with induction for all formulas and, for every formula φ, set variables and quantifiers over sets included, transfinite induction along all canonical codes:
∀x(∀y(y before x → φ(y)) → φ(x)) → ∀x φ(x).
- `TCo` derives `ndSent`, so also `gfSent` and `codSent` (`tco_nd`, `tco_gf`).
- `TCo` does not derive `tcPi1`, the consistency of the coded system: S with one rule for transfinite induction along the canonical codes (`condTC`, `tco_con`).
- F's reduction: in every model of RCA₀, if no sequence in the system M descends, then this coded system has no derivation of the empty sequent (`Gts.SepF.con_of_mo`).
- So `TCo` does not derive `moSent`. If ACA₀ with induction for all formulas derived, for example, gfSent ⟹ swSent, then `TCo` would derive `swSent`, and with it `moSent`.

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms.

## Missing, and weak points

1. **The second separation** (from `foSent` to `covcSent`) for full induction is in `../separation-full-2/NOTE.md`.
2. **The unprovability is a theorem of Lean**, not shown to be derivable in a weak system.
3. The reduction, the system `Gts.SepF` and the map of the canonical codes into M are F's; this note does not describe them.
4. `Bc φ` says "φ has a derivation in the coded system" only for φ without set variables. `Cond` asks for no others.
5. Used as they are: the coded system S, the codes of formulas with set variables and what `SOx` derives on them (`Gts.Unp`), `Cond`, `diag`, `pB`, `gen`. Nothing rests on a Gemini or Dot result.

## 1. How `TCo` derives `ndSent` (`RoadWeakBaseSepFGThy`)

Let f be a descending sequence of canonical codes. Take for φ(x) "x is no value of f". If φ(y) holds for all y before x, then φ(x): if x = f(n), then f(n+1) is before x and is a value of f. So no x is a value of f, against f(0). The formula has one set variable, for f. This is the place where transfinite induction for formulas with set variables is needed.

`TCo` is true on ℕ (`tco_nat`), since `ndSent` is.

## 2. The conditions (`RoadWeakBaseSepFGPi`, `RoadWeakBaseSepFGMain`)

| Condition | From |
|---|---|
| D1 | `dt_of_prv`: the axioms of `SOx` by the result for S; each axiom of transfinite induction by one use of the rule (`dt_tiF`) and the closure over numbers and sets (`dt_cl`); then modus ponens on codes |
| D2 | cut (`dt_mp`) |
| D3 | `sig_comp_sent` for PAT; a derivation of PAT is one of S (`Gts.dv_emb`), and one of S is one of this system, as the same number (F, `der_s`) |
| fixed point | `diag` |
| consistency | `tcPi1`, a sentence ∀z θ with θ bounded; a derivation of ⊥ gives one of the empty sequent, by a cut with 0 = 0 |

## 3. Files

`lean/LogicUnity/CrossRepo/RoadWeakBaseSepFG{Thy,Pi,Main,End}.lean` (`Main`: `full_red`, with the reduction as hypothesis; `End`: without it). Axioms of the main theorems: propext, Classical.choice, Quot.sound. No kernel replay. Sources: `scratch-godel/`. `texts-godel.py`: proposed texts for the pages; the default run only checks that each old text occurs exactly once.
