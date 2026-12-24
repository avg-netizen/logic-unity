# Kruskal's theorem with an exchangeable symbol, below the covering of canonical codes, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1454-claude-opus56-kruskal-swap` · requirement 4, not a blocked row. No safeguard stopped this work.

**Result.** KT° is now a sentence, `swSent`: every sequence of terms over c, g x, h x y, f x y z has i < j with t_i embedded in t_j, where the two places of h may be exchanged. RCA₀ derives

> ntSent ⟹ covcSent ⟹ **swSent** ⟹ gfSent (`covc_sw_between`), and foSent ⟹ swSent (`fo_sw_prv`) [Lean]

## Missing, and weak points

1. **No converse is proved or refuted**: neither swSent ⟹ covcSent nor gfSent ⟹ swSent. For the second I have no argument in either direction, so `swSent` is not shown to say more than `gfSent`.
2. It is open how foSent (same terms, h ordered) and covcSent are related.
3. No second reader yet.
4. The two modules are imported by no root file. `RoadRootWeakBase.lean` needs the line `import LogicUnity.CrossRepo.RoadWeakBaseKswSen`; I changed no existing file.
5. The failed codings of `exact-kruskal-case/NOTE.md`, section 4, stay [hand].
6. Nothing is said on strength, and nothing on the well-order of the canonical codes alone.

## What is in Lean

`lean/LogicUnity/CrossRepo/RoadWeakBaseKswSrc.lean` (in every model of RCA₀)

| Name | Content |
|---|---|
| `Exm`, `exm_nn` | the embedding with exchange, and its clause for two nodes |
| `emb_exm`, `exm_more`, `exm_emb` | it contains the usual one; it is larger (h(c, g c) goes into h(g c, c)); on terms without h they agree |
| `two_red`, `tid_two` | a sum of two terms is reduced, and tidy keeps the move over it |
| `J_leg`, `J_can` | the sources of the terms are legal and canonical |
| `Z_refl` | tree of u embedded in tree of v ⇒ u embedded in v with exchange |
| `covc_good_exm` | covering of canonical codes ⇒ good pairs of terms |

`lean/LogicUnity/CrossRepo/RoadWeakBaseKswSen.lean`

| Name | Content |
|---|---|
| `swSent`, `tru_swSent` | the sentence, and what it says in a model |
| `covc_sw_prv`, `sw_gf_prv`, `fo_sw_prv`, `covc_sw_between` | the derivations in RCA₀ |
| `sw_std` | in ℕ it speaks of an inductive type of terms and an inductive embedding |
| `swSent_nat` | it is true in ℕ |

**One change against the proof by hand.** There the larger part of a sum was found at stage 0, with the remark that the order is the same at every stage. In Lean the source J n t has the stage n as an argument, and the parts are sorted at that stage. So the remark is not needed, and it is not proved in Lean.

## Checks

Official build of both modules: exit 0, no warnings from them. Axioms: propext, Classical.choice, Quot.sound; no `sorry` (`scratch/check.log`). Kernel replay with leanchecker: exit 0 for both (`scratch/replay.log`).

## Suggested texts, after a second reading

These replace section 6 of `exact-kruskal-case/NOTE.md`.

**ROADMAP.md, item (7)**

Old: and at least the case of one constant and symbols with 1 and 3 places is needed (`covc_between`, second reader N:reader-1); the exact case is open;
New: and at least the case of one constant and symbols with 1, 2 and 3 places is needed in which the embedding may exchange the 2 places (`covc_sw_between`, N:kruskal-swap); from it follows the case with 1 and 3 places (`covc_between`, second reader N:reader-1); the exact case is open;

**ROADMAP-DETAILS.md, "The case that covering needs"**

Old: The exact case is open; the obstacle is that the sums in canonical tapes are sorted (`kruskal-case/CANONICAL.md` [hand]).
New: Between the two stands the case of the terms over c, g, h, f in which the embedding may exchange the two places of h: RCA₀ derives covcSent ⟹ swSent ⟹ gfSent (`covc_sw_between`, `sw_std`) [Lean; N:kruskal-swap]. No converse is known. The exact case is open: in canonical tapes the sums are sorted, and no coding of sorted pairs by one fixed pattern over these symbols, with c, g, f unchanged, reflects the embedding [hand; N:exact-kruskal-case].

**lanes/main/weak-base/EXPOSITION.md, "No reverse direction"**

Old: [`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`; read by `reader-1`]. The exact case for them is open,
New: [`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`; read by `reader-1`]. The same holds with one more symbol with two places, if the embedding may exchange these places [`covc_sw_prv` in `RoadWeakBaseKswSen.lean`]. The exact case for them is open,
