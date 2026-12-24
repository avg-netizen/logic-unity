# Which case of Kruskal's theorem belongs to the well-order of the canonical codes?

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1625-claude-opus56-wo-kruskal` · component 8, requirement 4, not a blocked row. No safeguard stopped this work.

## Missing, and weak points

1. **The converse, `ndSent ⟹ gfSent`, is neither proved nor refuted.** Lane `wo-kruskal-back` (E) works on it. So it is not shown that `gfSent` is needed for the well-order.
2. That the sizes agree (section 4) is E's result, partly from a paper that I did not open, partly by hand.
3. No second reader yet.
4. The two modules are imported by no root file. `RoadRootWeakBase.lean` needs `import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalSen`; I changed no existing file.
5. Nothing is said on strength, independence or novelty.

## 1. Result [Lean]

RCA₀ derives: if each sequence of terms over one constant c, g (one place) and f (three places) has i < j with t_i embedded in t_j, then no sequence of canonical codes descends.

> ntSent ⟹ covcSent ⟹ swSent ⟹ **gfSent ⟹ ndSent** (`wo_between`; the last arrow is new, `gf_nd_prv`)

Also `gf_cod_prv` (the canonical codes are a well-order), `gf_lsrc_prv` (legal sources), `gf_eps_prv` (notations below ε₀). Before, `ntSent` was the smallest case known to be enough for terms, and `covcSent` for tapes. The statement did not follow from anything in the library: every earlier derivation of `ndSent` starts from KT(Σ), `ntSent`, `covcSent` or an equivalent form of `ndSent`.

## 2. The map

D's idea (N:next-needs-3) is right, and it can be made simpler: the mark f(c,c,c) and the extra node for each term of a sum are not needed. For an expression u and a stage i:

| Object | Term |
|---|---|
| the seed | g c |
| u = ⟨n;p,q;s⟩ | g…g f(Q_n p, Q_n q, S_n s), with n − i symbols g |
| the empty sum | c |
| the sum with first term (o,e) and rest r | f(Q_n o, E e, S_n r) |
| the notation 0 | c |
| the notation ω^e·(k+1)+r | f(N k, E e, E r); N 0 = c, N(k+1) = f(N k, c, c) |

**`QQ_refl`: if Q_i u is embedded in Q_j v and i ≤ j, then u ≤ v**, for u printable at i, v at j, both hereditarily sorted. In every model of RCA₀.

*Why it holds.* Each Q u contains g, and no E e does. So a move and a term of a sum, both written with f, cannot be confused: the second place of the one contains g, that of the other does not. Induction on v alone, for four statements together (`Rf`): expression or sum, in expression or sum. The order facts used are the old ones: a move is monotone in its places (`mv_mono`), its parts are not above it (`parts`), sums are sorted. The stages count relative to the expression around; with absolute stages the map is false. That the codes are reduced is not used.

## 3. Tests before the proof [computation]

`scratch/qmap.py` (D's map), `qmap2.py` (the simpler map): all 2,250,000 pairs of 1,500 small expressions, 692,224 pairs with many exponents, 216,000 pairs of larger expressions that differ in a small part. About 197,000 embedded pairs for the simpler map, none false. Controls that fail as they should: seed ↦ c; absolute stages; a sum written like a move.

## 4. The converse (claim b): what it would need

- **The sizes agree** [message from E, not checked by me]. The largest order type of the terms over c, g, f is at most ϑ(Ω³+Ω) (Van der Meeren, Rathjen, Weiermann, "Well-partial-orderings and the big Veblen number", Theorem 6). By hand, E finds that this is the least ξ with φ(1,0,0,ξ) = ξ, and that is the type of the canonical codes (`qi_type`). So the map of section 2 has no room to spare. For c and f alone the bound is ϑ(Ω³) = φ(1,0,0,0), which is smaller; so for `cfSent` no map of this kind exists. That does not exclude another proof from `cfSent`.
- **The usual way** [recalled]: give each finite sequence of terms without a good pair a canonical code, so that each longer sequence gets a smaller code. A sequence of terms without a good pair would then give descending codes.
- **What this needs:** for a term t, a description of all terms in which t is not embedded, as terms of a smaller kind, built by recursion on t; a code for the size of each such description; and the proof that the code goes down when one more term is added. All of it as functions of a model, with inductions that RCA₀ has. The library has the order and its laws (`mv_mono`, `parts`), but no sums and products of codes that are strictly monotone in both arguments; these would come first.
- The known upper bound does not replace this: it is a statement on order types, not a derivation in RCA₀.

## 5. Checks

Official build of both modules: 5930 jobs, exit 0, no warnings from them. Axioms: propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide` (`scratch/build-summary.log`). leanchecker: exit 0 (`scratch/replay.log`).

Modules: `RoadWeakBaseWoKruskalMap` (the map, `EE_refl`, `rf_step`, `QQ_refl`, `Qs_refl`), `RoadWeakBaseWoKruskalSen` (the sentences).

## 6. Suggested texts (each old text occurs once in its file)

**ROADMAP.md, target 8.** Old: `open, claimed 24 December (`wo-kruskal`; N:next-needs-3, target 1): is `gfSent` enough, is it needed?`
New: `half done: `gfSent` is enough (`gf_nd_prv`, `wo_between` [Lean, no second reader yet]; N:wo-kruskal); whether it is needed is open (`wo-kruskal-back`)`

**ROADMAP-DETAILS.md, "The case that covering needs".** Old: `On the well-order of the canonical codes alone nothing is claimed.`
New: `For the well-order of the canonical codes alone the case of the terms over c, g, f is enough: RCA₀ derives gfSent ⟹ ndSent (`gf_nd_prv`; all arrows: `wo_between`) [Lean, no second reader yet; N:wo-kruskal]; whether it is needed is open.`

**lanes/main/weak-base/EXPOSITION.md, "No reverse direction".** Old: `The exact case for them is open, and on the well-order alone nothing is claimed.`
New: `The exact case for them is open. For the well-order of the canonical tapes alone the terms over one constant and symbols with one and three places are enough [`gf_nd_prv` in `RoadWeakBaseWoKruskalSen.lean`; no second reader yet]; whether they are needed is open.`

**lanes/main/mixed/EXPOSITION.md.** Old: `the exact case is open. On the well-order alone nothing is claimed.`
New: `the exact case is open. For the well-order alone the smaller one is enough [`gf_nd_prv` in `RoadWeakBaseWoKruskalSen.lean`]; whether it is needed is open.`
