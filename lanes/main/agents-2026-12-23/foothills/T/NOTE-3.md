# Foothills T, third climb: the place against lane D's collapse and lane B's word

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-t3`. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Base with marks, blocks, `v a x`, `w a`, `z a x d`, `n a`, `Q`: as in `NOTE-2.md`. *Place* = the least block ζ > 0 whose power v ζ 0 reaches everything; for rules over the ordinals the least α ≤₁ ∞.

## Result

| | Grade |
|---|---|
| Place of the base with marks ≥ order type of F nested twice over two points = rank of the word 0 3 | [Lean] `marked_place`, `marked_rank`, `exists_place` |
| The same for rule M over the ordinals, and for every rule y + lab x with codes for larger and larger labels | [Lean] `rank_M`, `rank_label` |
| The place is the least ζ > 0 that is a limit of chains of every finite length | [Lean] `full_iff` |
| Complete list of the places of a first loss: a label, the mark w, a free point of the first gap, or the start of a next block | [Lean] `loss_at` |
| The last two kinds occur; so not every loss has the form Ω·e + s with a label s | [Lean] `loss_w`, `loss_n` |
| For every system D: a well-order is at most as long as the collapse of D iff its points have names in D | [Lean] `type_le_iff` |
| Place = rank of 0 3 iff the blocks below the place have names; iff that rank κ is itself a limit of long chains | [Lean] `place_eq_iff`, `place_eq_iff_chain` |
| Place ≤ rank of 0 3 | **not proved** for the base with marks; for M over the ordinals only [hand], `../L/NOTE-7.md` 3.4. Sketch in section 4 |

So one inequality of the bridge is in Lean, without ordinal notations and without literature. **The equality is not proved**, but it is reduced to one statement about the base (section 4). Modules: `RoadFoothillBaseSize`, `-Place`, `-Chain`, `-Loss`, `-Name`.

## 1. F nested twice in the closed terms (`size`)

E₁ is the collapse of F over E₀, and E₀ is generated from two points by ϑ(q), q in E₁. Lane B's `Val` gives each q an ordinal in which each point e of E₀ in q is an ε-number. Reading ω^(eps e) as ω^(g e) and ω^(Λ+b) as ω^(Ω·ω^(Ω·b)) turns this ordinal into a closed sum t(q) (`Tr`, `tr_lt`: smaller ordinals have smaller terms). The map is

 g(ϑ(q)) = ϑ(Ω·t(q) + s), s = g(the greatest point in q).

It is strictly increasing for `CLt`. The summand s is used so that all points in q lie below ϑ(q); so nothing has to be shown about which points survive in t(q).

With `marked_collapse` this gives values in the base. `marked_blocks` adds that these values are powers, so that their block numbers increase strictly: the count is one of blocks, not of points. (`closed_lim` repeats the proof of `closed_loc` with this remark.)

**For `../L/NOTE-7.md`, 3.5.** There the lower bound for M is by hand, and as written it is not right: v(ϑ(β)) is the least power that reaches the name of β, but if a power g itself reaches g + s, no power loses at g + s. So for some neighbouring β the least powers are equal, and v is not strictly increasing. So the indices in 3.3 are indices of names, but not every one of them belongs to a loss. The statement "at least" is not affected: `rank_M` proves it in another way (a sum goes on after the reach of a summand, not from the summand itself). The upper bound (3.4) uses only that the names of losses are ordered as stated.

## 2. Chains (`full_iff`)

A chain of length k: blocks b₁ < … < b_k, the power of each reaches the end n of each later one, and its own. **v ζ 0 reaches everything iff for each p < ζ and each k there is a chain of length k between p and ζ.**

*Proof.* "Only if": copy k powers that reach everything. "If": a finite set of names below y is sent to a chain, all labels ≥ ζ along with the blocks. This keeps ≤₁ in one direction only. `least_cov` (that is `least`, started from any such map) with the exchange of the second climb gives an exact copy below it. ∎

So labels and free points disappear from the description of the place. They are still needed to find out where chains occur.

## 3. The mismatch

The order for this climb expected that each loss is a term Ω·e + s with s below the point. This is true for losses among the values (`loss_label`), but there are other losses. Here is the complete list.

> **`loss_at`.** Let u be the first point that v c 0 does not reach. Then u is a value v a x with 0 < x < a, or a mark w a, or a free point z a 0 d of the first gap, or the start v (b+1) 0 of a next block.

*Proof.* A first loss has a point immediately before it (`loss_pred`). Codes and the end n a have none (`free_lim`), and a power v a 0 has one only if a is a successor. The later free points z a x d with x > 0 lie above the code z a 1 ⊥, and who reaches a code reaches n a (`past_gap`). ∎

> **`loss_mark`.** Let ζ > 0 be least such that v ζ 0 reaches the mark w ζ of its own block. Then it reaches nothing beyond w ζ. The same for n ζ.

*Proof.* A point beyond the mark would give a copy ζ′ < ζ with its mark: marks are copied to marks. ∎

So a power that reaches exactly w ζ loses at z ζ 0 ⊥, and one that reaches exactly n ζ loses at v (ζ+1) 0.

**Where it comes from.** After all labels of a block there are still the mark w, the first gap, and the start of the next block. So a block gives not Ω places for a loss, but Ω + δ, where δ is a constant: at most 1 + the type of G + 1. For the base of `exists_gap`, G has the type of the least point that reaches everything in the order alone. This is the "τ = Ω + δ" of `../L/NOTE-7.md`, 3.3, and now the list behind it is in Lean. I expect that it does not change the order type of the place, because these are countable constants [conj for this base]. The base was not changed.

## 4. The other inequality: what is left

> **`type_le_iff`.** Let D be a system and E a well-founded collapse of D over X. A well-order O is at most as long as E iff each point o of O can be given a point of X or a term S(o) over O, such that the points of X come first and in their order, the arguments of S(o) lie below o, and for o < o′: S(o) < S(o′), or o ≤ some argument of S(o′).

*Proof.* The value of a name in E is defined by recursion and is increasing by the rule of the collapse. Conversely O is an initial segment of E, and each point of E is a term. ∎

So the collapse is the longest well-order whose points have names. This holds for all systems and does not speak of the base. For the base it gives `place_eq_iff`. The other form, `place_eq_iff_chain`, speaks of one ordinal only: **the bridge is an equality iff κ, the rank of the word 0 3, is a limit of chains of all finite lengths.**

*A way to try* [sketch; I have not checked the steps in detail, and none of it is in Lean].
1. Give each finite set of points over a power c a *cost*, an ordinal below ε_{Ω+1} with labels as coefficients. The positions of the first block cost their number (section 3); a later power that has to reach a set of cost r adds a power of ω with an exponent built from r.
2. Show by induction on the cost: if c is a limit of powers that realize all smaller costs with labels below them, c realizes this cost. By `least_cov` a map that keeps ≤₁ in one direction is enough.
3. Then S(ζ) = the least cost with labels below ζ that ζ does not realize, together with a bound p(ζ) < ζ from which on all earlier powers have smaller values, is a naming.

The difficult part is 2. Exact costs do not fit: to reach the end of a later block costs the same, whether or not the power of that block reaches some of its own labels. One must work with inequalities.

## What could be wrong

- In the Lean part: whether the statements are the wanted ones. `marked_place` counts blocks ζ, not points. `Fn 1` is F nested once more, so a collapse with two levels, and the word is `start 1` = 0 3.
- "Rank of 0 3" is the general system of lane B, one row, changed at the end only, no bound on the reach (`RoadFootRankAll.start_eq`).
- Section 3: the list of places is in Lean, their number (Ω + δ) by hand. Section 4: the reduction is in Lean, the way to try is only a sketch.
- `Naming` asks for names in `Fn 1` over two points, as in lane D's `Col`. It is not shown that the names of `../L/NOTE-7.md` form one for the base with marks.

## For the log

- 09:09–09:43. **At least the rank of the word 0 3** [Lean]: rule M, every rule y + lab x with codes, and the base with marks have no α ≤₁ ∞ (no such block) below the order type of F nested twice over two points, which is the rank of the word 0 3 in lane B's copying system. **The place is the first limit of arbitrarily long chains** [Lean] for the base with marks. **Mismatch** [Lean]: complete list of the places of a first loss; besides the labels there are the mark, the first gap and the start of the next block, so "Ω·e + s with a label s" does not name all losses. **Collapse = longest well-order whose points have names** [Lean], for every system. With it: the bridge is an equality iff the blocks below the place have names, iff the rank of 0 3 is a limit of long chains. This, the upper bound, is open for the base with marks.
- Correction to `../L/NOTE-7.md`, 3.5 (section 1 here). The result there stands.
- No safeguard stop, nothing refused. Lane D was not asked: the modules `RoadFoothillPath`, `RoadFoothillNest`, `RoadFoothillIter` answered all questions about the interface.
- Dead end: to name a block by the index of the next power (`../L/NOTE-7.md`, 3.3). The index sees more than what is needed below the loss, so exact values shift.
