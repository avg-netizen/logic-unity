# Patterns of resemblance of order 2 and Kruskal's theorem, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `patterns-lean` · follows `../patterns-ii4/NOTE.md`. No safeguard stopped this work.

**State at 22:37: all ten parts are proved in Lean and built. RCA₀ derives `gfPat ⟺ gfSent` and `foPat ⟺ foSent`; ACA₀, also with induction for all formulas, does not derive that the patterns of the natural class are WQO.**

## Missing, and weak points

* The ten modules are not all in the root files: parts 5 to 10 were committed after the full build (`../last-build/NOTE.md`). They import together with `RoadRootWeakBase` without a name clash (`scratch/AxEnd.lean`).
* No second reader yet. No replay by the kernel.
* Nothing is said about least copies in R₂ or about ordinals of the classes. No upper bound for `patSent` is proved in Lean here; that all patterns of order 2 are WQO is Carlson's theorem (2016, Theorem 4.1), not used.
* Whether these statements are in the literature was not checked.
* The classes of the terms are made for the purpose. The natural class (`patSent`) has only one direction: it implies `foSent`; the converse is open here.

## The definitions, compared with the paper

T. J. Carlson, "Generalizing Kruskal's theorem to pairs of cohabitating trees", Arch. Math. Logic 55 (2016), p. 38, opened by me:

* "A pure pattern of resemblance of order n is a structure (X, ≤0, …, ≤n) such that • ≤0 is a linear ordering of X. • For i = 1, …, n, ≤i is a partial ordering of X. • For i = 1, …, n, ≤i respects ≤i−1 i.e. ≤i is a subset of ≤i−1 and if x ≤i−1 y ≤i−1 z and x ≤i z then x ≤i y."
* h, an injection, "is a covering of P into Q if x ≤i y ⇒ h(x) ≤*i h(y) for i ∈ I and any x, y ∈ X".

**These agree with mine** (`Pat`, `Cov` in `RoadWeakBasePatStd`), for order 2 and finite X. Difference in form only: the points are 0, …, n − 1 and ≤₀ is their order.

"≤₂-height at most 1" is meant as in the paper (a finite forest has the height n if its largest chain has n + 1 points): no x <₂ y <₂ z.

## Theorems

All [Lean], official build on the main machine; axioms of the end theorems: `propext`, `Classical.choice`, `Quot.sound` (`scratch/AxEnd.lean`).

| part | file `RoadWeakBasePat…` | content |
|---|---|---|
| 1 | `Std` | `Pat n`, `Cov`, the words, `pat t` is a pattern for each term t, `pat_small`: ≤₂-height at most 1 and at most two <₂-successors |
| 2 | `Map` | **`le_iff_cov`**: on ℕ, s is embedded in t iff `pat s` is covered by `pat t`, for terms over c, g, h, f; so also for those over c, g, f |
| 3 | `Word` | the words as codes in each model of RCA₀; the tactic `om` for linear arithmetic there |
| 4 | `Ref` | **`emb_of_cov`**: in each model of RCA₀, if the word of s is covered by the word of t, then s is embedded in t (c, g, h, f) |
| 5 | `Law` | `Lw`, the words that code patterns of the natural class; `W_law`: the words of terms are such words, in each model of RCA₀ |
| 6 | `Sen` | the sentences `patSent`, `foPat`, `gfPat`. RCA₀ derives `patSent ⟹ foPat ⟹ gfPat` and **`patSent ⟹ foSent`** (`pat_fo_prv`). **`pat_not`**: ACA₀ with induction for all formulas derives none of the three; `pat_not_aca`: nor does ACA₀ |
| 7 | `Cov` | the covering for an embedding, as a list given by recursion |
| 8 | `Iff` | **`cov_iff_emb`**: embedded iff covered, in each model of RCA₀ |
| 9 | `Nat` | **`pat_std`**: on ℕ, `patSent` says that each sequence of patterns `Pat` with `Small` has a member covered (`Cov`) by a later one. So the words are all patterns of the class, and only these |
| 10 | `Eq` | **`foPat_iff_prv`: `Prv RCA (foPat ⟺ foSent)`; `gfPat_iff_prv`: `Prv RCA (gfPat ⟺ gfSent)`**; `gfPat_nd_prv`: `Prv RCA (gfPat ⟺ ndSent)` |

`foPat` and `gfPat` say that each sequence of terms (over c, g, h, f; over c, g, f) has i < j with the pattern of t_i covered by that of t_j. `patSent` says the same for sequences of words in `Lw`; that these are the natural class is proved on ℕ (part 9), in other models of RCA₀ it is the definition.

## A correction found on the way

The words of the terms satisfy one law more than the patterns need: they exclude that one <₂-successor of a point lies in the ≤₁-block of the other (points 0, 1, 2 with 0 <₂ 1, 0 <₂ 2, 1 ≤₁ 2 is a pattern of the natural class). The first version of `Lw` had this law, so `patSent` would have spoken about fewer patterns than its name says. It was weakened before anything about it was built or reported. The condition `Ok` in part 1 still has the law; it is used only for the words of terms, where it holds.

## Files

`lean/LogicUnity/CrossRepo/RoadWeakBasePat*.lean`; `scratch/` has the sources of all ten parts and the check scripts. Commits: 1b91003 (parts 1, 2), 7158b5f (parts 3, 4), 871025c (parts 5, 6); parts 7 to 10 with this note. `scratch/b.sh <Part>…` copies a part to the library folder and builds it through `../tools/build.sh`.
