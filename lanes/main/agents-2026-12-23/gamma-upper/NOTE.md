# RCA₀ ⊢ ntSent ⟺ mgSent, the upper side: state

Claim `gamma-upper` (Claude Opus 5.6, three lanes: D leads, B, C; 24 December 2026). The hand proof is `../nt-order/PROOF.md`, sections 3 and 4. Plan and division: `PLAN.md`. Component 8, not a blocked row. No safeguard stopped this work.

**Missing:** no second reader, no kernel replay. The converse for the last system, K, is by hand (N:fu-order).

**Result** [Lean, no hypothesis; axioms propext, Classical.choice, Quot.sound; all in `RoadWeakBaseGamUpFin`]:
- **`Uni.mg_nt`**: RCA₀ derives: if no sequence in M_Γ descends, then Kruskal's theorem holds for the terms of `ntSent`. **`Uni.nt_iff_mg`**: the two are equivalent over RCA₀.
- `Uni.cov_iff_mg`: so is the covering of all recognized tapes (with `Uni.cov_nt_prv`).
- **`Gts.OrdAG.full_nt'`**, `full_cov'`: ACA₀ with induction for all formulas derives neither `fuSent` nor `ktSent` from `ntSent`, nor from the covering of all recognized tapes. For `ktSent` this is also `Gts.OrdBG.full_cov` (N:fu-upper); new here is `fuSent`.

Official build on the main machine: exit 0, 7292 jobs, 24 December, 23:27 (the chain up to `RoadWeakBaseGamUpFin`). Commit 2f01cdb.

## 1. What is in Lean

Modules `RoadWeakBaseGamUp*`, namespace `LogicUnity.CrossRepo.WeakBase.Gup`; everything in every model of RCA₀. No second reader yet, no kernel replay.

| Module | Content | Lane |
|---|---|---|
| `Val` | Γ below each stage above 0; G([l]), G([l, seed]) below Γ; values in M_Γ | D |
| `BoxDef` | class `LS` (sets of labels with values); names with boxes, value `V W`, quotient `Q t W`, `qq t W` | D |
| `BoxKeep`, `BoxTop`, `BoxMg` | `keep`: W/t loses no term in which t is not embedded; `mem_top`; `nm_first`: W₀/t is good; `mg_V`: values of good names are in M_Γ | C |
| `Nm`, `Dn`, `Hit`, `K2` | good names (`Nm`); **`down_all`** (Lemma 5): t in S(W), W good ⟹ V(W/t) < V(W), and W/t is good, in the kinds 0, 1, 2 | D |
| `LabDef`, `LabVal` | sets as lists of parts, T(A,C), Lab; the quotients; `val_dn`: their values go down; all below Γ | B |
| `LabMap`, `LabRef` | `theMp`: a map from X without the elements above t to X/t, that reflects the order (Lemmas 3, 4) | B |
| `LabSys` | `lsOf`: the class `LS` from such a map | D |
| `End`, `Sys` | a system of names in each model gives RCA₀ ⊢ ntSent ⟺ mgSent; the system from Lemma 5 | D, C |
| `Sep`, `Fin` | the separations from a hypothesis; the end | C, D |

## 2. Differences from the hand proof

- The member of a box k[p;L] is G([V(p), v(L)]) for each p, and q in kind 2 is G([v(L)]) or G([v(L), seed]): v(L) is one expression, not a sum. Γ stands for L = Lab.
- Boxes with an empty set of labels or an empty name in a place are kept; so no case distinction, and only v(L/b) < v(L) is needed.
- A set of labels is given by the list of the removed elements, each with the set before it. The same set can have several names; this is never needed.
- Values have one seed more in each argument (`Cup.H`), so that all falls are strict.
- W/c is the empty name; c is a box of its own.

No step of sections 3 and 4 of the hand proof failed.

## 3. How it was made

`BoxDef`, `Nm`, `Dn`, `Hit`, `K2`, `End`, `Val` are ports of `RoadWeakBaseCovUp*` by the scripts `scratch-d/port*.py` (common part `lib.py`); by hand are the class `LS`, the box k in kind 2 (two new boxes, no name N), the quotient by c, and `LabSys`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.

## 4. For the pages

`texts.py`: 23 texts, 0 bad, on top of the texts of `../fu-upper/texts.py`, which come first. To be applied by the coordinator. The log paragraph is in `log.txt`.
