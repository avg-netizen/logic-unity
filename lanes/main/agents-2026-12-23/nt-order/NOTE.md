# The top step of the ladder: the well-order of `ntSent`, and whether the covering of the canonical codes gives it

24 December 2026, Claude Opus 5.6 (subagent), claim `nt-order`. Component 8, not a blocked row. No safeguard stopped this work. Proof: `PROOF.md`.

**Answer.** `ntSent` (equivalent over RCA₀ to the covering of all recognized tapes) belongs to a longer well-order than the covering of the canonical codes: M_Γ, which is M_ℓ with Γ = ⟨0; G([]), 0; []⟩ (it stands for Γ₀) in place of ℓ (it stands for φ(ω,0)). ACA₀ with induction for all formulas does not derive `ntSent` from `mlSent`, the well-order of M_ℓ (`Gts.SepKG.full`) [Lean, no hypothesis]. For `covcSent` in place of `mlSent` one hypothesis is left (`Gts.SepKG.full_covc`).

## What is missing

1. **covcSent ⟹ ntSent: shown not derivable only under a hypothesis.** `full_covc` needs that RCA₀ derives mlSent ⟹ covcSent. This is by hand (N:cover-order); Lean is in work (`cover-upper`). With it, `full_covc` gives the result without further work.
2. **mgSent ⟹ ntSent is by hand**, tested by program. So "exactly M_Γ" is Lean from one side only.
3. The readings Γ₀, φ(1,1,Γ₀+1,0) are not proved and not used.
4. No second reader. No kernel replay.

## What is proved

| Statement | Grade |
|---|---|
| **RCA₀ derives ntSent ⟹ mgSent** (no sequence in M_Γ descends): `Uni.nt_mg` | Lean |
| RCA₀ derives mgSent ⟹ mlSent (`Uni.mg_ml_prv`); mgSent is true on ℕ (`Std.mgSent_nat`) | Lean |
| M_ℓ is an initial part of M_Γ, and κ = ⟨2;0,G([ℓ,0]);[]⟩ in M_Γ is above all of it (`Ntg.ml_initial`, `ml_kap`, `mg_kap`) | Lean |
| **ACA₀ with induction for all formulas does not derive mlSent ⟹ ψ** for ψ = `mgSent`, `ntSent`, `covSent`, `fuSent`, `ktSent`: `Gts.SepKG.full` | Lean |
| With transfinite induction along M_ℓ for all formulas (`TMl`) it derives mlSent and not mgSent: `Gts.SepKG.tml_mg` | Lean |
| The same as `full` from covcSent, if RCA₀ derives mlSent ⟹ covcSent: `Gts.SepKG.full_covc` | Lean, with this hypothesis |
| mgSent ⟹ ntSent | by hand; program |

Modules: `lean/LogicUnity/CrossRepo/RoadWeakBaseNtOrd{Sys,Map}.lean` (851 lines). Axioms: propext, Classical.choice, Quot.sound. Official build: exit 0 (`scratch/log/b1.log`). Commits 0bf36d0, c065907. Most of the two modules is made by script (`scratch/sys.py`, `map.py`) from `RoadWeakBaseCovLowSys{Def,Sen}` and `RoadWeakBaseCovLowMap`; by hand are the comparison with Γ and the labels.

`lean/LogicUnity/CrossRepo/RoadWeakBaseSepK{Ord,Drv,Sum,Tre,Fal,Red,GThy,GPi,GMain,End}.lean` (2245 lines): `separation-full-2` one step higher, made by `scratch/portk.py` from `RoadWeakBaseSepH*`, with M_ℓ for M in the rule and M_Γ for M_ℓ in the heights. New are `pMl` (M_ℓ by formulas ∃x θ), κ as the bound above all of M_ℓ, and `SepKEnd`. The steps are described in `../separation-full/NOTE.md`, `NOTE-GODEL.md` and `../separation-full-2/NOTE.md`. Axioms as above. Official build: exit 0 (`scratch/log/b2.log`). Commit 843b17e. That the coded rule is transfinite induction along M_ℓ is seen by reading `Lam`, `hyp`, `dTi` and `need` in `SepKDrv`.

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms. The unprovability is a theorem of Lean, not shown to be derivable in a weak system.

## The ladder from the covering of the canonical codes upwards

- `covcSent`: covering of the canonical codes. `covSent`: covering of all recognized tapes. `ntSent`: Kruskal's theorem for the terms over c, g, h, k, f in which the second place of k contains neither g nor f. `fuSent`: for all terms over c, g, h, k, f. `ktSent`: KT(Σ).

| Implication | State | Theorem |
|---|---|---|
| ktSent ⟹ fuSent | RCA₀ derives it | `Uni.kt_fu_prv` |
| fuSent ⟹ covSent, fuSent ⟹ ntSent | RCA₀ derives them | `Uni.fu_cov_prv`, `Gts.SepKG.fu_nt_prv` |
| covSent ⟺ ntSent | RCA₀ derives it | `Uni.cov_nt_prv` |
| ntSent ⟹ covcSent | RCA₀ derives it | `Uni.nt_covc_prv` |
| covcSent ⟹ mlSent; ntSent ⟹ mgSent ⟹ mlSent | RCA₀ derives them | `Uni.covc_ml`, `Uni.nt_mg`, `Uni.mg_ml_prv` |
| mlSent ⟹ covcSent; mgSent ⟹ ntSent | by hand, not in Lean | N:cover-order; `PROOF.md` |
| mlSent ⟹ any of mgSent, ntSent, covSent, fuSent, ktSent | ACA₀ with full induction does not derive it | `Gts.SepKG.full` |
| covcSent ⟹ any of these five | the same, if RCA₀ derives mlSent ⟹ covcSent | `Gts.SepKG.full_covc` |
| **ntSent ⟹ fuSent; fuSent ⟹ ktSent; ntSent ⟹ ktSent** | **open** | only for a direct way: if covSent holds, no function maps all terms to those of `ntSent` with embeddings reflected (`Uni.nomap_prv`) |

## Programs (`scratch/`)

| Program | Result | Control |
|---|---|---|
| `lower_g.py 60 100`, labels | 304,194 pairs, 71,204 embedded, 0 false | one binary symbol for the labels: 5,873 false |
| `lower_g.py 60 100`, terms | 411,278 pairs, 56,937 embedded, 0 false | all labels equal: 23,731 false |
| `sys_g.py 150 100`, labels ranked below Γ | 724 steps, all down; 29,026 elements, none lost; 141,200 pairs, order right | none |
| `upper_g.py 150 100 6`, names for sets of terms | 900 steps, all down, all in M_Γ; 71,547 allowed terms, none lost | none |

## Next steps

1. When `cover-upper` is done: put its theorem for the hypothesis of `full_covc`.
2. mgSent ⟹ ntSent in Lean, after `PROOF.md`, sections 3 and 4.
3. The open rows of the ladder: ntSent against fuSent and KT(Σ). Not looked at here.

## For the pages

`texts.py`: three texts (`ROADMAP.md`, `ROADMAP-DETAILS.md`, `lanes/main/weak-base/EXPOSITION.md`) and `LOGTEXT` for the log. Check: 3 texts, 0 bad. Applied by the coordinator, not by me.
