# audit-combined-29: second reading of `lower-eps` (commit d49edd6)

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadWeakBaseLoe{Map,Std,Sen}.lean`, `PROOF.md`, the note, and the texts that cite them.

## Limits of this reading

1. **I am the author of `RoadWeakBaseFin*`**, so also of `NF`, `cN`, `cE` and `rea`, on which the three modules stand. For `NF` and `cN` I therefore proved what they must satisfy (below) instead of relying on my reading. Another reader should still look at them. The definitions of legal source and canonical code were not read again.
2. `RoadWeakBaseLop*` (`lower-phi`) was not committed on 24 December, 07:39 CST; not read.
3. The kernel replay was not repeated; the log in `lower-eps/scratch/replay.out` shows exit 0 for the three modules.

## Result: no error in statements or proofs

**On ℕ.** `NF` with `nLt` is exactly the Cantor normal forms below ε₀: `nf_std` (codes of the normal `ONote` of mathlib, both directions), `nLt_std` (order of the ordinals denoted), `note_ex` (each ordinal below ε₀ occurs), `eps_type` (order type ε₀).

**In other models** [Lean, `scratch/AudLoe.lean`]:
* `nf_unique`: every bounded property that satisfies the clause "x = 0, or x = ω^e·(n+1) + r with normal e and r, and the first exponent of r below e" is `NF`. So the choice in the definition of `NF` does no harm.
* `lt_om`: between normal forms the order compares the exponent, then the coefficient, then the rest. `zero_lt`: 0 is first.
* `tower`, `below_tower`: the towers 0, 1, ω, ω^ω, … are a function of the model, defined for all its numbers; each is a notation, they increase, and each notation x is below the tower of height x + 1. So "below ε₀" is right in each model, with heights, coefficients and lengths taken from the model. In a nonstandard model there are nonstandard notations, and `epsSent` speaks of them too.

**The map.** `cE_eps` holds for all numbers, normal or not: equal stages, equal parts, one term with the same atom, so only the exponents are compared. `leg_eps`, `cod_eps` need `NF a`; `sLt_eps`, `cLt_eps` need it for both; they are equivalences.

**The sentences** say in each model of RCA₀ what the texts say (`tru_*`): "no sequence" means no function that is a set of the model. `epsWOSent` contains the linear order, which is provable (`eps_lin`), so `eps_wo_prv` is right. `cod_eps_prv` goes from the well-order of the codes to that of the notations. `eps_map_prv` states one function for all notations.

**Controls.** `erevSent_not` is a real control: with the order reversed the sentence is refuted by the notations 1, 2, 3, …. `epsSent_nat` is true in ℕ.

Axioms of the ten theorems listed at the end of `AudLoe.lean`: propext, Classical.choice, Quot.sound.

## One wording changed

RCA₀ page, section 6: "One consequence is proved" stood after "The strength of KT(Σ)" and read like a consequence of KT(Σ). The theorem starts from the canonical codes. New text on the page, with the reader; the reader is also entered on the Mixed page.

## Texts for the main thread (each old text occurs once)

**ROADMAP.md**
Old: `[Lean, no second reader, N:lower-eps]`
New: [Lean, N:lower-eps, read by N:audit-combined-29]

**ROADMAP.md**
Old: `(`nd_eps_prv`, N:lower-eps), a second reader is missing;`
New: (`nd_eps_prv`, N:lower-eps, read by N:audit-combined-29);

**ROADMAP-DETAILS.md**
Old: `[Lean, no second reader: `lanes/main/agents-2026-12-23/lower-eps/NOTE.md`]`
New: [Lean: `lanes/main/agents-2026-12-23/lower-eps/NOTE.md`; read by `audit-combined-29`]
