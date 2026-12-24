# lower-phi: from the canonical codes to the notations below Γ₀ and below φ(1,0,0,0), over RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Paper proof: `PROOF.md`.

**Result.** Both bounds are proved in Lean, as sentences that RCA₀ derives (`nd_gam_prv`, `nd_phi_prv`). One system of notations and one map serve both; the notations below Γ₀ are those whose first arguments are all 0. On ℕ the order types are exactly Γ₀ and φ(1,0,0,0). Three new modules, 865 lines; no existing module changed.

## Weak or missing

1. **No second reader.**
2. The type τ of the codes on ℕ is larger than φ(1,0,0,0). The map uses only stage 0; raised stages are not used.
3. Only implications are proved. Nothing is said on whether RCA₀ derives `phiSent` or `gamSent`, on consistency strength, on independence, or on a converse.
4. The order types are theorems about ℕ. In other models the definitions count and have to be read: `CV` (the clauses of the comparison), `NFV`, `Z1`.
5. `NFV` also asks that the first argument a is below the term φ(a,b,c). On ℕ this holds for every term [hand]; it is not proved in Lean, and nothing uses it.
6. The derivations exist by the completeness theorem and are not written down.

## Fixed points

The point I had marked as a risk is none. The comparison answers "=" for φ_a(b) against b if b is a fixed point, and so does the comparator of the codes on the images. So `cC_sV` holds for all numbers, without normal forms. Normal forms are needed only where "=" has to mean equality.

## What is proved [Lean]

`RoadWeakBaseLopNot`, in every model of RCA₀:
* `cV_def`: the comparison by its clauses, a recursion on x + y. `nfv_iff`, `zo_iff`: normal forms; first arguments 0.
* `cC_sV`: on the sums `sV x` the comparator of the codes is `cV`.
* `eq_of_cV`; `nfv_lin`, `gam_lin`: linear orders of the model.
* `leg_ph`, `sLt_ph`, `cod_ph`, `cLt_ph`: a legal source and a canonical code for each notation, with the order kept in both directions. `phi_nd_src`, `phi_nd_cod`.

`RoadWeakBaseLopStd`, on ℕ (namespace `Std.Lop`):
* `cmp_tri`: the clauses compare the values of φ(a,b,c). `tri_veblen`: φ(0,b,c) is `veblen b c` of mathlib. `tri_ex`: each power of ω below φ(1,0,0,0) is φ(a,b,c) with smaller a, b, c.
* `cV_ev`, `ev_lt_top`, `ev_ex`; `ev_lt_gam`, `zo_of_lt`. **`phi_type`**, **`gam_type`**: the order types.

`RoadWeakBaseLopSen`, sentences:
* `phiSent`, `gamSent` with `tru_…`; **`nd_phi_prv`**, **`nd_gam_prv`**; `lsrc_phi_prv`, `phi_gam_prv`; as well-orders `cod_phi_prv`, `cod_gam_prv`.
* `phi_map_prv`: the map, as a sentence that RCA₀ derives.
* Controls: `phiSent_nat` (both true in ℕ); `prevSent_not` (with the order reversed RCA₀ refutes the sentence, by 0, 1, 2, …).

Official build exit 0; kernel replay in `scratch/replay.out`; axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.

## Texts for the main thread (each old text occurs exactly once)

**ROADMAP.md**
Old: `if the canonical codes have no descending sequence, neither have the notations below ε₀ [Lean, second reader N:audit-combined-29; N:lower-eps])`
New: if the canonical codes have no descending sequence, neither have the notations below ε₀ [Lean, second reader N:audit-combined-29; N:lower-eps], below Γ₀, and below φ(1,0,0,0) [Lean, no second reader, N:lower-phi])

**ROADMAP-DETAILS.md**
Old: `(over RCA₀ only the implication to the notations below ε₀, `nd_eps_prv`);`
New: (over RCA₀ only the implications to the notations below ε₀, Γ₀ and φ(1,0,0,0): `nd_eps_prv`, `nd_gam_prv`, `nd_phi_prv`);

**ROADMAP-DETAILS.md**
Old: `Nothing is said on whether RCA₀ derives the conclusion alone.`
New: Nothing is said on whether RCA₀ derives the conclusion alone.
- *Down to φ(1,0,0,0):* the same implication for the notations with the ternary Veblen function (`nd_phi_prv`), and for those with the binary function (`nd_gam_prv`). One map serves both (`phi_map_prv`); on ℕ the order types are φ(1,0,0,0) and Γ₀ (`Lop.phi_type`, `Lop.gam_type`). The type τ of the codes is larger; the map uses no raised stage [Lean, no second reader: `lanes/main/agents-2026-12-23/lower-phi/NOTE.md`].

**lanes/main/weak-base/EXPOSITION.md**
Old: `no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; read by `audit-combined-29`].`
New: no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; read by `audit-combined-29`]; and the same for notations with the Veblen function below Γ₀ and below φ(1,0,0,0) [`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; no second reader].
