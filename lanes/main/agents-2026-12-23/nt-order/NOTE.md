# The top step of the ladder: the well-order of `ntSent`, and whether the covering of the canonical codes gives it

24 December 2026, Claude Opus 5.6 (subagent), claim `nt-order`. Component 8, not a blocked row. No safeguard stopped this work. Proof: `PROOF.md`.

**Answer.** `ntSent` (equivalent over RCA₀ to the covering of all recognized tapes) belongs to a longer well-order than the covering of the canonical codes: M_Γ, which is M_ℓ with Γ = ⟨0; G([]), 0; []⟩ (it stands for Γ₀) in place of ℓ (it stands for φ(ω,0)). So covcSent ⟹ ntSent is expected not to be derivable in ACA₀, also with induction for all formulas. This is not proved yet.

## What is missing

1. **The separation is not carried out.** The next step is section "Next step" below. Two statements must be kept apart:
   (a) ACA₀ with induction for all formulas does not derive **mlSent ⟹ ntSent**: needs `nt_mg` (done) and the port;
   (b) it does not derive **covcSent ⟹ ntSent**: needs (a) and mlSent ⟹ covcSent, which is by hand (N:cover-order; Lean in work, `cover-upper`).
2. **mgSent ⟹ ntSent is by hand**, tested by program. So "exactly M_Γ" is Lean from one side only.
3. The readings Γ₀, φ(1,1,Γ₀+1,0) are not proved and not used.
4. No second reader. No kernel replay.

## What is proved

| Statement | Grade |
|---|---|
| **RCA₀ derives ntSent ⟹ mgSent** (no sequence in M_Γ descends): `Uni.nt_mg` | Lean |
| RCA₀ derives mgSent ⟹ mlSent (`Uni.mg_ml_prv`); mgSent is true on ℕ (`Std.mgSent_nat`) | Lean |
| M_ℓ is an initial part of M_Γ, and κ = ⟨2;0,G([ℓ,0]);[]⟩ in M_Γ is above all of it (`Ntg.ml_initial`, `ml_kap`, `mg_kap`) | Lean |
| mgSent ⟹ ntSent | by hand; program |

Modules: `lean/LogicUnity/CrossRepo/RoadWeakBaseNtOrd{Sys,Map}.lean` (851 lines). Axioms: propext, Classical.choice, Quot.sound. Official build: exit 0 (`scratch/log/b1.log`). Commits 0bf36d0, c065907. Most of the two modules is made by script (`scratch/sys.py`, `map.py`) from `RoadWeakBaseCovLowSys{Def,Sen}` and `RoadWeakBaseCovLowMap`; by hand are the comparison with Γ and the labels.

## Programs (`scratch/`)

| Program | Result | Control |
|---|---|---|
| `lower_g.py 60 100`, labels | 304,194 pairs, 71,204 embedded, 0 false | one binary symbol for the labels: 5,873 false |
| `lower_g.py 60 100`, terms | 411,278 pairs, 56,937 embedded, 0 false | all labels equal: 23,731 false |
| `sys_g.py 150 100`, labels ranked below Γ | 724 steps, all down; 29,026 elements, none lost; 141,200 pairs, order right | none |
| `upper_g.py 150 100 6`, names for sets of terms | 900 steps, all down, all in M_Γ; 71,547 allowed terms, none lost | none |

## Next step

Port `separation-full-2` once more, with M_ℓ for M and M_Γ for M_ℓ:
- the coded system with the rule of transfinite induction along M_ℓ (from `RoadWeakBaseSepMOrd`, `SepHDrv`: `Cml.Ml` for `Swo.Mo` in Λ);
- the heights in M_Γ (from `SepHSum`): `KK` = the atom κ = `Ntg.kap`; `ml_kap` for `mo_top`, `ml_mg` for `mo_ml`;
- `SepHTre`, `SepHFal`, `SepHRed`, `SepHG*` by script (`../separation-full-2/scratch/porth.py`, `portred.py`);
- end: `nt_mg` for `covc_ml`. The theory derives `mlSent` and not `mgSent`, so not `ntSent`. That is (a).

## For the pages

No text is entered by me. Safe to say now: "RCA₀ derives ntSent ⟹ mgSent, 'no sequence in M_Γ descends' (`nt_mg`) [Lean, no second reader yet]; the converse is by hand, tested by program. Whether covcSent ⟹ ntSent is derivable is open; it is expected not to be, since M_ℓ lies below one member of M_Γ (`ml_kap`)." In `ROADMAP-DETAILS.md` the sentence "The converse covcSent ⟹ ntSent is open." stays true.
