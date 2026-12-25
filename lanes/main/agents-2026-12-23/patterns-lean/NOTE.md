# Patterns of resemblance of order 2 and Kruskal's theorem, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `patterns-lean` · follows `../patterns-ii4/NOTE.md`. No safeguard stopped this work.

**State at 21:25: part of the task is proved in Lean and built (parts 1–4); the sentences in RCA₀ and what ACA₀ does not derive are drafts that no Lean run has checked (parts 6–10). Work stopped because of the load on the machine, not because of an error.**

## Missing, and weak points

* **Not in Lean yet: the sentences.** `Prv RCA (gfPat ⟺ gfSent)`, `Prv RCA (foPat ⟺ foSent)`, `patSent ⟹ foSent`, and that ACA₀, also with induction for all formulas, does not derive that the natural class is WQO. These remain [hand] (`../patterns-ii4/NOTE.md`). The part that needs an argument, "covered gives embedded" in each model of RCA₀, is in Lean (part 4).
* "Embedded gives covered" in the models of RCA₀ is a draft (parts 7, 8). On ℕ it is proved (part 2).
* Axioms were printed for parts 1 and 2 only.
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

| part | file `RoadWeakBasePat…` | content | state |
|---|---|---|---|
| 1 | `Std` | `Pat n`, `Cov`, the words, `pat t` is a pattern for each term t, `pat_small`: ≤₂-height at most 1 and at most two <₂-successors | [Lean], built |
| 2 | `Map` | **`le_iff_cov`**: on ℕ, s is embedded in t iff `pat s` is covered by `pat t`, for terms over c, g, h, f; so also for those over c, g, f | [Lean], built; axioms propext, Classical.choice, Quot.sound |
| 3 | `Word` | the words as codes in each model of RCA₀; the tactic `om` for linear arithmetic there | [Lean], built |
| 4 | `Ref` | **`emb_of_cov`**: in each model of RCA₀, if the word of s is covered by the word of t, then s is embedded in t (c, g, h, f) | [Lean], built |
| 5 | `Law` | `Lw`, the words that code patterns of the natural class; `W_law`: the words of terms are such words, in each model of RCA₀ | checked in the scratch folder (exit 0), not built, not in the library folder |
| 6 | `Sen` | sentences `patSent`, `foPat`, `gfPat`; `pat_fo_prv`, `gfPat_gf_prv`; `pat_not`, `pat_not_aca` | **draft, never checked** |
| 7 | `Cov` | the covering for an embedding, as a list given by recursion | **draft, never checked** |
| 8 | `Iff` | `cov_iff_emb`: embedded iff covered in each model of RCA₀ | **draft, never checked** |
| 9 | `Nat` | `pat_std`: on ℕ `patSent` speaks about all `Pat` with `Small`, and `Cov` | **draft, never checked** |
| 10 | `Eq` | `foPat_iff_prv`, `gfPat_iff_prv`, `gfPat_nd_prv` | **draft, never checked** |

Reading of the drafts: `foPat` says that each sequence of terms has i < j with the pattern of t_i covered by that of t_j. `patSent` says the same for sequences of words in `Lw`.

## Next steps

1. When Lean may run again (`../tools/PAUSE` gone): in `scratch/`, one after another, `P=RoadWeakBasePat bash runs.sh Sen Nat Cov Iff Eq`. It stops at the first failure. `Law` is checked already; its olean is in the scratch folder of olean files, otherwise put `Law` first. `chk.sh` waits for 10 GB itself, but it does not look at `PAUSE`.
2. `Sen` comes first because it gives the consequence for ACA₀ and needs only parts 4 and 5. Not derivable: `sox_nd` through `gfSent ⟹ ndSent`.
3. `bash inst.sh RoadWeakBasePatLaw …` copies to the library folder, `bash b1.sh build-3 "LogicUnity.CrossRepo.RoadWeakBasePatEq"` builds; then print the axioms and commit.
4. The new modules are not in the root files; `../last-build/scratch/prep.sh` takes them in.

## A correction found on the way

The words of the terms satisfy one law more than the patterns need: they exclude that one <₂-successor of a point lies in the ≤₁-block of the other (points 0, 1, 2 with 0 <₂ 1, 0 <₂ 2, 1 ≤₁ 2 is a pattern of the natural class). The first version of `Lw` had this law, so `patSent` would have spoken about fewer patterns than its name says. It was weakened before anything about it was built or reported. The condition `Ok` in part 1 still has the law; it is used only for the words of terms, where it holds.

## Files

`lean/LogicUnity/CrossRepo/RoadWeakBasePat*.lean`; `scratch/` has the sources of all ten parts and the check scripts. Commits: 1b91003 (parts 1, 2), 7158b5f (parts 3, 4).
