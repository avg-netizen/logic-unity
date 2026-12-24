# lower-eps: RCA₀ derives: if no sequence of canonical codes descends, then no sequence of Cantor normal forms below ε₀ descends

24 December 2026, Claude (Opus 5.6), subagent. Paper proof: `PROOF.md`.

**Result.** Proved in Lean, as one sentence that RCA₀ derives (`nd_eps_prv`), for all notations of the model, also nonstandard ones. No step failed. Three new modules, 296 lines; no existing module changed.

## Weak or missing

1. **No second reader** for the three modules.
2. The step is easy: the map uses one kind of expression with one term, ⟨0; seed, seed; C·ω^a⟩. The exponents in the codes are themselves the notations below ε₀, so this part of the order was built in. It uses nothing of the parts p, q, of kids, or of raised stages.
3. It stops at ε₀. The order type of the codes on ℕ is much larger (τ); see the last section.
4. Only the implication is proved. Nothing is said on whether RCA₀ derives `epsSent`, on consistency strength, on independence, or on the converse.
5. That the notations of the model ℕ are the ordinals below ε₀ is a theorem about ℕ. In other models the definition `NF` is what counts; it has to be read (`RoadWeakBaseFinNota`).
6. The derivation exists by the completeness theorem and is not written down.

## What is proved [Lean]

`RoadWeakBaseLoeMap`, in every model of RCA₀:
* `eps_lin`: the notations (`NF`) with their order (`nLt`) are a linear order of the model; both are sets of the model.
* `cE_eps`: the comparator on the expressions ⟨0; seed, seed; C·ω^a⟩ is the comparison of the notations, for all numbers.
* `leg_eps`, `sLt_eps`: `epsS a` is a legal source, and the order is kept in both directions. `cod_eps`, `cLt_eps`: the same for the canonical code `epsT a`. `fn_epsS`, `fn_epsT`: both are functions of the model.
* `eps_nd_src`, `eps_nd_cod`: no descent for legal sources, or for canonical codes, gives no descent for the notations.

`RoadWeakBaseLoeStd`, on ℕ:
* `nf_std`: x is a notation iff it is the code of a normal `ONote` of mathlib. `nLt_std`: the order is that of the ordinals denoted.
* `repr_lt_eps`, `note_ex`: the ordinals denoted are exactly those below ε₀. `eps_type`: the order type is ε₀.

`RoadWeakBaseLoeSen`, sentences:
* `epsSent` with `tru_epsSent`; **`nd_eps_prv`**: `Prv RCA (ndSent ⟹ epsSent)`. `lsrc_eps_prv`: the same from `lsrcSent`.
* `epsWOSent` with `tru_epsWOSent`; `eps_wo_prv`: `epsSent ⟺ epsWOSent`; `cod_eps_prv`: `codSent ⟹ epsWOSent`.
* `epsMapSent`, `eps_map_prv`: RCA₀ derives that some function takes each notation to a canonical code and keeps the order in both directions.
* Controls: `epsSent_nat` (true in ℕ); `erevSent_not` (with the order reversed RCA₀ refutes the sentence, by 1, 2, 3, …).

Official build exit 0; kernel replay of the three modules exit 0 (`scratch/replay.out`); axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.

## How far an easier map can reach [conj; an estimate, not checked]

The ordinals that the library assigns on ℕ (`Calibration.node`, `ternary`) give ⟨0; p, q; c⟩ the value φ(p+1, q+1, c+1) for the ternary Veblen function, and raising the stage applies φ(1,0,0,·). So:
* **Up to Γ₀**, with p = seed: notations from 0, + and φ_a(b). Send φ_a(b) to ⟨0; seed, A; B⟩, with A the expression ⟨0; seed, seed; sum of a⟩ and B the sum of b. The clauses of the comparator have the shape of the usual clauses for φ. To write: the notations with their order in the model, about 150 lines; the map with its monotonicity, by induction on the sum of the two notations, 200; sentences 80; on ℕ the order type Γ₀, 200. Together about 600 lines. To watch: normal forms (φ_a(b) = b), since the expressions have no fixed points.
* **Up to φ(1,0,0,0)**, with p as well: the same proof with a ternary function, about 200 lines more; the check on ℕ is the harder part.
* **Beyond**: raised stages would be needed. A new system of notations up to τ would mostly repeat the codes themselves, so I see little use in it.

I do not start any of this without an assignment.

## Texts for the main thread (each old text occurs exactly once)

**ROADMAP.md**
Old: `see FINITE PROOF; strength bounds from both sides; comparison under iteration.`
New: see FINITE PROOF; strength bounds from both sides (from below there is one implication over RCA₀: if the canonical codes have no descending sequence, neither have the notations below ε₀ [Lean, no second reader, N:lower-eps]); comparison under iteration.

**ROADMAP.md**
Old: `(1) a lower bound for the order of Mixed over RCA₀, from Cantor normal forms below ε₀; (2) after it,`
New: (1) done: the implication to Cantor normal forms below ε₀ (`nd_eps_prv`, N:lower-eps), a second reader is missing; (2) after it,

**ROADMAP-DETAILS.md**
Old: `a lower bound over RCA₀, so strength bounds from both sides;`
New: strength bounds from both sides (over RCA₀ only the implication to the notations below ε₀, `nd_eps_prv`);

**ROADMAP-DETAILS.md**
Old: `and ε₀ ≤ φ(1,0,0,0) < τ (`RoadFiniteProofUpType`).`
New: and ε₀ ≤ φ(1,0,0,0) < τ (`RoadFiniteProofUpType`).
- *From the codes down to ε₀:* RCA₀ derives: if no sequence of canonical codes descends, then no sequence of Cantor normal forms below ε₀ descends (`nd_eps_prv`). The map is a function of each model and keeps the order in both directions (`eps_map_prv`); on ℕ the notations have the order type ε₀ (`eps_type`) [Lean, no second reader: `lanes/main/agents-2026-12-23/lower-eps/NOTE.md`]. Nothing is said on whether RCA₀ derives the conclusion alone.

**lanes/main/weak-base/EXPOSITION.md**
Old: `- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough.`
New: - **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. One consequence is proved: RCA₀ derives that, if no sequence of canonical codes descends, no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; no second reader].
