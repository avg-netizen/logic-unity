# rows-cover-2: the covering of canonical Mixed tapes by a map of row positions, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · Not audited. Canonical Mixed codes and their syntactic order ≺ only, on ℕ; nothing on ranks, strength, independence or novelty.

## What is missing or weak

1. **On ℕ only.** The version over RCA₀ (each model, good pairs from KT(Σ)) stays [hand] (`../rows-cover/PROOF.md`). See "The lift" below.
2. **Canonical codes only.** On other recognized tapes the relation is wrong (`../rows-cover/PROOF.md` 6, pair 3). `RCov U V` is defined for all lists of rows, but the theorems speak about canonical codes.
3. **No second reader.** What a reader should check by hand is the definition (`RoadMixedRowsDef`, 105 lines) and the statements; the rest is checked by Lean.
4. The definition in Lean has another wording for "kid row" and for the final section than `PROOF.md` 1 (see `PROOF.md` 8). That both are the same on all canonical tapes is tested (6369 tapes), not proved; Lemma S is proved for the wording in Lean.
5. The program is slow: the comparison of all pairs was run in Lean for 260 tapes only.

## Results [Lean]

Modules `lean/LogicUnity/CrossRepo/RoadMixedRows{Def,Forest,Value,Kruskal,Map,Run,Label,Copy,Main,Prog}`, namespace `LogicUnity.CrossRepo.MixedRows`. No hypothesis is left in any of them.

| Statement | Name |
|---|---|
| The relation U ⊑ V on lists of rows: a map of the positions of `read U` that is increasing, keeps labels, keeps "in the section of" in both directions, and keeps the parent of direct rows. It is reflexive and transitive. | `RCov`, `IsMap`, `RCov.refl`, `RCov.trans` |
| Lemma S: what `read` finds in a canonical code is the forest of its expression | `read_code` |
| ⊑ on canonical codes is the inclusion of these forests | `rcov_iff` (from `map_iff`) |
| **Theorem 1**: U ⊑ V excludes V ≺ U; so U = V or U ≺ V, and ⊑ is antisymmetric | `not_before`, `le_of_rcov`, `rcov_antisymm` |
| **Theorem 2**: the canonical codes are well-quasi-ordered by ⊑ (from `Four.wqo`) | `rcov_wqo` |
| No sequence of canonical codes descends (known before; here from the two theorems) | `no_descent` |
| A program decides ⊑ on canonical codes | `rcovB`, `rcovB_iff` |

Checks: official build (exit 0, `scratch/build.log`), kernel replay of the ten modules, one per run (exit 0, `scratch/replay.out`), axioms propext, Classical.choice, Quot.sound (`scratch/stmts.lean`).

## Computations

* `read` in Lean and `skel.py` give the same kept rows, depths and labels on all 6369 canonical tapes (`scratch/runtest.sh`).
* `rcovB` and `incl2.cpp` give the same list of covered pairs on 260 tapes with at most 170 rows, drawn at random: 1332 pairs, equal hash of the list, none against the order (`scratch/runpairs.sh`, `sub/`).

## The second look at the hand proof

No error in Lemma S (c) and Lemma M. The proof in Lean is shorter: Lemma L is not needed, and Lemma E needs no order of the exponents. Details in `../rows-cover/PROOF.md`, section 8.

## The lift to every model of RCA₀

Not cheap; not begun. What would have to be done again: `read`, `ct` and `Inc` as coded functions with their recursion equations; the inductions of `Run`, `Label`, `Copy` (about 1000 lines here) for coded rows; the ordinals in `nt` replaced by the comparison of notations; `Four.wqo` replaced by the hypothesis KT(Σ). The proofs themselves use only induction over numbers and bounded search. Estimate: two to three times the 2658 lines here. The order laws and the embedding of trees are there already in `RoadWeakBase*`.

## Files

`scratch/chk.sh`, `replay.sh`, `stmts.lean`; `dump.py`, `Test.lean`, `TestMain.lean`, `runtest.sh` (reader against `skel.py`); `Pairs.lean`, `PairsMain.lean`, `runpairs.sh`, `sub/inclh.cpp` (program against C++); `corr.py` (suggested text for ROADMAP). The tape lists and logs are not committed.
