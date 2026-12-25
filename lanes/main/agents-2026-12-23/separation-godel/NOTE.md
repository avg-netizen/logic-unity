# ACA₀ does not derive the covering of the canonical codes from their well-order: the end of the proof in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `separation-godel` · component 8, not a blocked row. No safeguard stopped this work.

**Answer.** The hypothesis of `sep_of` (N:next-epsilon) is now a theorem: ACA₀ with "N₀ is a well-order" does not derive "N is a well-order" (`next_not`). So ACA₀ derives none of the twelve implications from `gfSent`, `ndSent`, `codSent` to `swSent`, `foSent`, `covcSent`, `ntSent` (`sep`; for RCA₀ `sep_rca`), nor KT(Σ) from one of the first three (`sep_kt`). No theorem is quoted any more: neither Walsh's nor Gödel's second theorem [Lean, no second reader yet].

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms.

## Missing, and weak points

1. **Only ACA₀ and RCA₀.** Nothing is shown here for ACA₀ with induction for all formulas. There the hypothesis itself is false (coordinator; not checked here): the step from N₀ to N can be made by induction on the height of the towers over K. A separation for that theory needs another pair of orders.
2. **The unprovability is a theorem of Lean**, not shown to be derivable in a weak system.
3. **The reduction is lane F's** (N:separation-lean): the coded system, and `Sep.con_of_next`. This note gives the theory, the conditions for Gödel's theorem and the end.
4. `Bl φ` says "φ has a derivation in the coded system" only for φ without set variables. `Cond` asks for no others.
5. The converse of D1 is not shown: that what the coded system derives in ℕ is derivable in `TLx`. It is not needed.
6. `RoadWeakBaseSepGOrd` is a double of F's `RoadWeakBaseSepOrd`, made at the same time. Nothing uses it.
7. Used as they are: `next_of_arrow` (N:next-epsilon); `Cond`, `diag`, `pB`, `gen` (N:godel-conditions); the coded system PAT. Nothing rests on a Gemini or Dot result.

## 1. The proof

N₀: nested Cantor normal forms over one ε-number for each canonical code. N: the same with one more ε-number K above these.

1. If ACA₀ derived one of the twelve implications, then ACA₀ with "N₀ is a well-order" would derive "N is a well-order" (`Uni.next_of_arrow`, earlier).
2. **The theory `TLx`** (`RoadWeakBaseSepGThy`): Peano arithmetic, and for each formula φ without set variables ∀x(∀y(y before x → φ(y)) → φ(x)) → ∀x φ(x). "Before" is F's formula `Sep.lam`, ∃z θ with θ bounded: both numbers are in N₀ and the first is before the second. It is true on ℕ (`tlx_nat`).
3. **Conservation** (`cons_tl`): what ACA₀ with "N₀ is a well-order" derives and has no set variable, `TLx` derives. For the sets definable in a model of `TLx` form a model of ACA₀ in which N₀ is a well-order (`exm_wo`): a definable set without a first element is empty, by the axiom for its complement.
4. **The coded system** (F): PAT with one more rule, transfinite induction along N₀. In every model of RCA₀, if no sequence in N descends, then no derivation in it has the empty end sequent (`Sep.con_of_next`, F).
5. **Gödel's second theorem for `TLx`** (`RoadWeakBaseSepGPi`, `RoadWeakBaseSepGMain`; `condTL`, `tlx_con`): `TLx` does not derive `tlPi1`, "no derivation has the empty end sequent", a sentence ∀x θ with θ bounded.
6. If ACA₀ with "N₀ is a well-order" derived "N is a well-order", it would derive `tlPi1` by 4, and by 3 `TLx` would, against 5 (`wo_not`, `next_not`; `RoadWeakBaseSepGSep`).

## 2. The conditions for step 5

| Condition | From |
|---|---|
| D1 | `dt_of_prv`: axioms of Peano arithmetic by the result for PAT, each axiom of transfinite induction by one use of the rule (`dt_tiF`), then modus ponens on codes |
| D2 | cut (`dt_mp`) |
| D3 | `sig_comp_sent` for PAT; a derivation of PAT is one of the larger system, as the same number (F, `der_pat`) |
| fixed point | `diag` |
| consistency | `tlPi1`; a derivation of ⊥ gives one of the empty sequent, by a cut with 0 = 0 |

The statements of the conditions inside `TLx` come from RCA₀, since they have no set variables and Peano arithmetic derives what RCA₀ derives of this kind (`cons_rca`).

## 3. Files

`lean/LogicUnity/CrossRepo/RoadWeakBaseSepG{Thy,Pi,Main,End,Sep}.lean` (`End`: the same from the statement `Con` on the reduction; `Sep`: without it). Axioms of all main theorems: propext, Classical.choice, Quot.sound. Kernel replay of `Thy`, `Pi`, `Main`, `End` (and the unused `Ord`): exit 0. No replay of `Sep`. Sources and scripts: `scratch/`.
