# Foothills T, fourth climb: the place of the base with marks is the rank of the word 0 3

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-t4`. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Notation as in `NOTE-2.md` and `NOTE-3.md`: *place* = the least block ζ > 0 whose power v ζ 0 reaches everything; G = the order of the places in the gaps, S = ≤₁ on G alone.

## Result

| | Grade |
|---|---|
| If G is at most as long as ε₀ (a strictly increasing map from G to the ordinals below ε₀): **place = rank of the word 0 3** in lane B's copying system = order type of F nested twice over two points | [Lean] `Cov.place_eq` |
| The ordinals below ε₀ with ≤₁ over the order alone are such a G; so a base with marks whose place is this rank exists | [Lean] `gap_eps`, `exists_place_eq` |
| For such G: below this rank, beyond each block, there are chains of every finite length | [Lean] `chains_below` |
| The step: a limit of blocks that have all smaller costs reaches the end of a way with this cost | [Lean] `Cov.real_reach` |
| First blocks for chains of length 1 | [hand], as an upper bound (section 2) |
| The same equality for rule M over the ordinals | "≥" [Lean] `rank_M`; "≤" still [hand], `../L/NOTE-7.md` 3.4 |

So the statement that was missing after the third climb holds. The base was changed in one respect only: G is taken as the ordinals below ε₀, not as the ordinals below the least point that reaches everything in the order alone (`exists_gap`). For a longer G nothing is claimed here. Modules: `RoadFoothillBaseCover`, `-Cost`, `-Code`, `-Upper`, `-Value`, `-Eq`, `-Rank`; no `sorry`, axioms propext, Classical.choice, Quot.sound.

## 1. The cost of a finite set over a power

A **way** says how to get from a power to a later point:
- `o`: stay;
- `pos t π`: after t, go to the position π of the block in which one is: a label x > 0, the mark w, a place d of the first gap, or the end e;
- `ext t r`: after t, go to a later power b that reaches the end of its own way r.

Its **cost** V is an ordinal. Let Λ be above all labels in question and above 1 + rk d for all places d (rk: any strictly increasing numbering).

 V(o) = 0, V(pos t π) = V(t) + ω^(ex π), V(ext t r) = V(t) + ω^(Λ·2 + 1 + V(r)),

 ex(label x) = x, ex(w) = Λ, ex(d) = Λ + 1 + rk d, ex(e) = Λ·2.

In a way a place d has to be *pinned*: some finite set of places ≤ d cannot be moved below d by any map that keeps < and S in one direction. Then:

> **`mn`.** If the way t leads from c to y, and V(s) ≤ V(t), labels of s below c, then s leads from c to some y′ ≤ y, and y′ < y if V(s) < V(t).

> **`code`.** Each finite set of names over the power of c, with last point γ, has a way t from c to a point ≤ γ, and wherever t leads from a power c′ to a point y′, the finite set has a covering between c′ and y′. Labels ≥ c may be lowered before.

*Proof of `code`* (induction on γ and on the number of blocks above c). If a power x > c of the set reaches γ, take the least such x, let γ₀ be the last point before v x 0, and t = ext(t(c, γ₀), t(x, γ)). Otherwise let γ₁ be the last point that is v c 0 or is reached by a later power, and t = pos(t(c, γ₁), π), with π the code of γ. For a place in the first gap π is the least place that is enough for a covering of the new places; being least, it is pinned. ∎

**The first cases.** A chain of length k from c is the end of the way ch k, with ch 1 = pos o e and ch (k+1) = ext o (ch k):

| Length | Way | Cost |
|---|---|---|
| 1 | pos o e | ω^(Λ·2) |
| 2 | ext o (pos o e) | ω^(Λ·2 + 1 + ω^(Λ·2)) = ω^ω^(Λ·2) |
| 3 | ext o (ext o (pos o e)) | ω^ω^ω^(Λ·2) |

(In Lean the way ch is numbered from 0.) The costs grow strictly, `ch_lt`, because a cost is always smaller than ω^(Λ·2 + 1 + V), `V_lt`.

## 2. The step

"c is a limit of blocks that realize all smaller costs" is put into a definition that does not speak of reaching:

 Real c t :⇔ for each way s with V(s) < V(t) and labels below c, and each p < c, there is c′ with p < c′ < c, labels of s below c′, and Real c′ s.

> **`real_reach`.** If Real c t, 0 < c, labels of t below c, then v c 0 reaches the end of a way t.

*Proof.* Induction on V(t). Let y be the least end of a way t from c, and suppose v c 0 has a first loss u ≤ y. Take a finite set below u, with last point γ. Lower its labels ≥ c below c. By `code` it has a way s from c to a point ≤ γ < y; so V(s) < V(t) by `mn`. So there are c′ < c, beyond all parameters, with Real c′ s. By induction v c′ 0 reaches the end y′ of a way s. If y′ lies below v c 0, `code` gives a covering below c; coverings are enough (`reach_of_cover`), so v c 0 reaches u, a contradiction. If for cofinally many c′ the point y′ lies beyond v c 0, these v c′ 0 reach v c 0, so c is a limit of long chains and reaches everything (`full_of_chain`). ∎

`full_of_real`: if Real c t for all t with labels below c, then v c 0 reaches everything: use the ways ch k.

**Blocks for the chain of length 1** [hand; from `real_reach`, so each is an upper bound for the first block; that they are the first ones is not proved]. The only ways cheaper than ω^(Λ·2) are o, a label, w, and pinned places.
- Label x: c a multiple of ω^x, c > x.
- The mark w: c a multiple of ω^x for all x < c, that is, c = ω^c. The first one is ε₀.
- The first place: a limit of such c, first ε_ω; the k-th pinned place: ε_i with i a multiple of ω^(1+k).
- The end n c: i a multiple of ω^(1+k) for all k that occur, that is at most i = ε₀. So there is a block ≤ ε_{ε₀} whose power reaches the end of its own block.

For lengths 2 and 3 I have only the costs, not the blocks in a usual notation. The proof below does not need them.

## 3. From the step to the rank

For each block c with 0 < c < place some way is not realized (`full_of_real`). Let T(c) be one of least cost. Then there are p(c) < c and a cheaper way s that is realized by no c′ between p(c) and c; so V(T(c′)) < V(T(c)) for these c′. So (T(c), p(c)) is a name in the sense of `NOTE-3.md`, section 4, as soon as costs are read as elements of a collapse.

This is done directly in a collapse of F over the order "Iic e₀, then the blocks", where e₀ is a point of the collapse K of F nested twice (`Cd`, `cd_lt`, `name_cd`). Labels are the points for the blocks; w, the places d and the end are fixed terms over points below e₀; a sum a + ω^ε goes to ϑ(ε̂, …) with the element for a as an argument. `type_le_vals`: such values for blocks give a naming of "Iic e₀, then the blocks" in F nested twice, so this order is at most as long as K. `eps_below`: K has a point e₀ with at least ε₀ points below it; that is why G may be as long as ε₀. The other inequality is `marked_place`. ∎

`gap_eps` uses lane F's rule for ≤₁ below ε₀ (`RoadFoothillsRule.rule`, [Lean]): chains of every length occur below ε₀ and every point > 0 loses below ε₀.

## 4. What was expected and what is true

- The Ω + δ of `NOTE-3.md`, section 3 (mark, first gap, next block) does not change the place, if G is not longer than ε₀. Marks and free points are fixed exponents between the labels and the strengths of later powers. This was [conj] there; for this G it is now [Lean].
- Exact costs are not needed: `mn` and `code` work with inequalities.
- Real ⇒ reaches; the converse is not proved and not used.

## What could be wrong

- In the Lean part: whether the statements are the wanted ones. `exists_place_eq` speaks of blocks, not of points; the word is `start 1` = 0 3 in the general system of lane B (one row, changed at the end only, no bound on the reach); R is ≤₁ over the marked base (`ResP PM R`).
- The result is about this base, not about rule M over the ordinals and not about ordinals with addition. For M the upper bound stays [hand].
- Section 2, the list of blocks for length 1, is by hand and gives upper bounds.

## For the log

- 09:43–10:02 and 11:11–11:35 (between them stopped by a usage limit). **The place of the base with marks is exactly the rank of the word 0 3** [Lean], if the places in the gaps are at most as many as ε₀; such a base exists. So both halves of the bridge between lanes L/T, D and B are in Lean for this base, and below this rank there are chains of every finite length. The step that was open: a limit of blocks with all smaller costs has the cost [Lean]. Seven modules, `RoadFoothillBaseCover` to `RoadFoothillBaseRank`.
- Uses lane B `RoadFootRankAll.start_eq`, lane D `RoadFoothillNest`, `-Iter`, `-Epsilon`, lane F `RoadFoothillsRule.rule`.
- No safeguard stop, nothing refused. Not shown: the upper bound for M over the ordinals, a longer G, the first blocks for lengths 2 and 3.
