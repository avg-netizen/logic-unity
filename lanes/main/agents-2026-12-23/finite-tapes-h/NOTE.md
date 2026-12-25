# The finite form of covering for tapes is stronger than the finite form of Kruskal's theorem for terms with h

Lane `finite-tapes-h`, 24 December 2026. Grade [Lean] for all numbered results. No second reader.

**Result.** RCA₀ derives `flmArSent ⟹ fouSent`. ACA₀ with induction for all formulas does not derive `fouSent ⟹ flmArSent` (`FinTap.flm_sep`).

## What the two sentences say

- `flmArSent` (`Fnl.Flm`): for every k there is n such that among any n **recognized** tapes, the i-th with at most k + i rows, an earlier one is covered by a later one. It belongs to `covSent` (all recognized tapes), so to `ntSent` (terms over c, g, h, k, f with labels), and not to `covcSent` or `ndSent` (canonical tapes).
- `fouSent`: the same for the terms over c, g, h, f and embedding, with k + i symbols. It belongs to `foSent`.
- `smlSent` (new): for every k there is n such that no n members of the system M_ℓ descend, the i-th with at most k + i symbols. No set variable (`ar_sml`).

## Proved [Lean]

1. RCA₀ derives `flmArSent ⟹ fouSent ⟹ ftmSent` (`flm_fou_prv`, `tape_chain`) and `flmArSent ⟹ smlSent` (`flm_sml_prv`).
2. RCA₀ derives: `smlSent` implies that S with transfinite induction along M, for all formulas, derives no contradiction (`sml_tc_prv`).
3. `TMo` (ACA₀, induction and transfinite induction along M for all formulas) derives `fouSent` (`tmo_fou`), but neither `smlSent` (`tmo_sml`) nor `flmArSent` (`tmo_flm`).
4. **ACA₀ with induction for all formulas does not derive `fouSent ⟹ flmArSent`** (`flm_sep`), nor `fouSent ⟹ ffmArSent` (`ffm_sep`), nor `fouSent ⟹ smlSent` (`fou_sml`), nor `flmArSent` from `foSent`, `moSent` or `swSent` (`flm_sep_inf`).
5. Peano arithmetic derives `flmArSent ⟹ fouSent` and not the converse (`flm_sep_pa`).
6. Earlier: the same for `ftmSent`, `fndSent`, `gfSent`, `ndSent` in place of `fouSent` (`tape_sep`, `tape_sep_inf`, `tape_sep_ffm`, `tape_sep_pa`); it follows by the shorter system of canonical codes.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many axioms.

## How `flmArSent ⟹ smlSent` goes

`Qn` maps M_ℓ to the terms in `Nt`; if Qn u is embedded in Qn v, then u ≤ v (`Qn_refl`). The tape of Qn u has at most 2^(k'^(i+1)) rows if u has at most k + i symbols (`rows_Qn`). Tapes with so many rows are slowed down to k + i rows by padding (`pad_slow`).

## Not covered

No exact strength of `flmArSent`; whether `smlSent` implies `flmArSent`; no finite form for canonical tapes under covering.

## Checks and files

Official single builds, exit 0: `RoadWeakBaseFinTapMain` with all its imports (7329 jobs, 22:18). Axioms of the end theorems, `rows_Qn`, `Qn_refl`, `pad_slow` and `Ftp.Tib.sep_con`: propext, Classical.choice, Quot.sound. No kernel replay, no full build.
Modules `RoadWeakBaseFinTap{Map,Sep,Pad,Qn,Size,Main}`; the calculus `{Sum … Up}` and `Desc` are made by `scratch/mk.py` and `desc.py`, `Pad` by `slow.py`. `draft/` holds the first versions of `Size` and `Main`, which had errors; the modules in `lean/` replace them. Page texts: `texts.py`. Build logs are not committed.
