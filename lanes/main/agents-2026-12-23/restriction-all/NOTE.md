# restriction-all: the restriction theorem for all numbers of points is WO(ω^(ω²))

24 December 2026 · Claude (Opus 5.6), subagent. Continues `../restriction-models/NOTE.md`; `ResB`, `ResM`, types and worlds are defined there. Four modules `lean/LogicUnity/CrossRepo/RoadWeakBaseRea{Box,Up,Low,Sen}.lean`.

**Result [Lean].** In every model 𝔐 of RCA₀, with m running through all numbers of 𝔐, nonstandard ones included:

- (∀ m, `ResB 𝔐 m`) ⇔ WO(ω^(ω²)), without named maps (`rea_iff`);
- (∀ m, `ResM 𝔐 m`) ⇔ WO(ω^(ω²)), for ω·ξ over ω + Y (`reaM_iff`).

The three statements are single sentences, and RCA₀ proves them equivalent (`rea_prv`, `reaM_prv`, `rea_reaM_prv`).

**For β + ξ [hand, no second reader].** For all β and all m the theorem is equivalent to BΣ⁰₂ + WO(ω^(ω²)). The upper bound in row 11 of `../named-strength/NOTE.md` had IΣ⁰₂ in place of BΣ⁰₂; that was more than needed.

## Weak or missing

1. **Definitions, statements and proofs have the same author; nobody else has read them.** Read first: `WOq`, `E2`, `L2` (Up); `reaX`, `reaMX`, `owqX` (Sen); then what they rest on, `ResB` and `ResM`, which are not audited either.
2. **Sets of types only**, as in `restriction-models`: a property given by a formula need not have a set of types, and nothing is claimed for it.
3. **The part on β + ξ is a paper proof.** There is no definition in Lean of the restriction theorem for β + ξ.
4. For a fixed standard m and all β there are still two bounds: at least WO(ω^ω), at most BΣ⁰₂ + WO(ω^(ω²)).
5. The derivations in RCA₀ exist by the completeness theorem; none is written down.
6. That `ResB` and `ResM` on ℕ are `closed_parts` is still not a theorem (item 5 of `restriction-models`).

## The statements

- **WO(ω^(ω²))** (`WOq`): the pair (u, s) stands for ω·u + s; the pairs of numbers of 𝔐 are ordered by the first place, then the second. The names over this order, compared lexicographically, are a well-order of 𝔐: a linear order without a descending sequence that is a function of 𝔐.
- **`reaX`** is `resX m` of `RoadWeakBaseResSen` with "for all m" in front and a variable in place of the numeral; `reaMX` in the same way from `resMX m`. **`owqX`** says: for all D, L that consist of the names and of the pairs in their order, L is a well-order on D.
- Neither side is empty: ω² is a well-order in every model (`e2_wo`), so in a model with arithmetical comprehension both sides hold (`all_of_ca`; both in `scratch/Chk.lean`).

## Proofs

**From WO(ω^(ω²)) to the theorem.**
- *Boxes with any measure* (`box_no`). Let the names over E be a well-order, and let each box have a measure in E. If a box contains v_n and a later v_k, then v_k lies in one of finitely many boxes with smaller measures, computed from the box and v_n. Then no sequence v stays in a box.
- *Good pairs* (`good_all`). A box is a list of m conditions; each is empty or says "begins with this list, and all later exponents are below e". Its measure is ω·u + s, with u the number of empty conditions and s the sum of the e in the others. If the later tuple is not above the earlier one, then at some place its name is smaller, and the first difference gives the new condition (`cd_step`).
- `res_of_good` then gives the theorem for each m. For ω·ξ a name is cut into two names below ω^ω, so m points become 2m names (`good_allM`).

**From the theorem to WO(ω^(ω²)).** Let d_0 > d_1 > … be names below ω^(ω²).
- All first places are below one m, read from d_0 (`parts`). A name d is cut into m parts: part u lists the numbers s with (u, s) in d (`Blk`).
- The first difference of two names lies in one part, and there the smaller name has the smaller part (`blk_lt`). So no tuple is below a later one at every place.
- *Without named maps* one more point ω^N + … + ω + 1 is added, with N the code of d_n. All exponents up to N occur, so the tuple is canonical, and it is the least one of its type. N depends on the term, as `restriction-models` had noted.
- *For ω·ξ* the numbers s are fixed exponents of the world, and different tuples have different types (`canM_uniq`). No further point is needed.
- In both cases a subsequence with increasing types has a set of types, and the finite list T contradicts the descent.

Only the world ω is used in this direction.

## β + ξ, read again [hand]

β is a name with n terms; its exponents are b_0 < … < b_(n−1) (repetitions left out), n possibly nonstandard. The list T may depend on the world and on β, as in section 2 of `named-strength`.

**BΣ⁰₂ + WO(ω^(ω²)) is enough.**
1. *The fine type* of a tuple s is the order of its exponents among each other and with all b_t, together with the way the points are written. It fixes the type: the least closed superset consists of beginnings and preimages of the points, which use no new exponents, and copies depend only on this order (`add_type` [Lean, on ordinals]).
2. *Canonical tuples.* Let W be n + 1 copies of ω: one below b_0, and one beginning with each b_t. Replace the exponents of s in each gap by the first places of the corresponding copy. The result c(s) is computable from s and depends only on the fine type.
3. *Back to the world.* Let h send place i after b_t to the i-th element of X after b_t, if it is before b_(t+1). It is increasing where it is defined, it is defined on all exponents of c(s), and h(c(s)) ≤ s at each point. The tuple h(c(s)) has the fine type of s.
4. *A decidable choice.* Go through all tuples s with type in Θ. Keep s if c(r) ≤ c(s) fails for every r kept before. This compares canonical tuples only, so it needs no table of the sizes of the gaps.
5. *Only finitely many are kept.* Otherwise there is a sequence of m-tuples of names over W without a good pair. A name over W is n + 1 names below ω^ω, compared part by part (`blk_lt` [Lean]). So it would be a sequence of m·(n+1)-tuples without a good pair, against `good_all` [Lean, every number of the model].
6. *The list.* For the finitely many r that were kept, BΣ⁰₂ gives all tuples h(c(r)) at once. Each s with type in Θ is above one of them: c(r) ≤ c(s) gives h(c(r)) ≤ h(c(s)) ≤ s. The minimal ones among them are the minimal tuples. Each type that occurs has a least tuple by BΣ⁰₂ (row 5, `lea_iff` [Lean]), so a minimal tuple is the least one of its type. T consists of the types of the minimal tuples.

**Both are needed.** With β = 0 it is the theorem without named maps, so WO(ω^(ω²)) follows (`rea_low` uses only the world ω). With Θ = {t}, t the type of a closed tuple y with all its points taken, the theorem gives the least copy of y; for all β this is BΣ⁰₂ (`lea_iff`).

IΣ⁰₂ came in through the table of finite gaps, which was used to compare least copies in the world. Step 4 compares in W instead. Row 6 is not touched: one set that compares all least copies in the world itself is still IΣ⁰₂ (`cmp_iff`).

A proof in Lean would need the definition of the theorem for β + ξ, the map h, and step 1 in a model. The orders and the good pairs are there.

## Checks

- Official build: exit 0, 4152 jobs, no warning in the four modules. No `sorry`, no `native_decide`, no new axiom.
- `scratch/Chk.lean`: 13 theorems, each with propext, Classical.choice, Quot.sound only.
- Kernel replay (`leanchecker`) of the four modules: exit 0 (`scratch/replay.log`).
- No existing module was changed.

## Texts

**ROADMAP-DETAILS.md**, "Strength of the level with one named map (`rep S`)", two places. Old:

> for β + ξ and all m there is a gap between BΣ⁰₂ and IΣ⁰₂, each with WO(ω^(ω²)).

New:

> for β + ξ, all β and all m, to BΣ⁰₂ with WO(ω^(ω²)) [hand, no second reader, `lanes/main/agents-2026-12-23/restriction-all/NOTE.md`].

Old:

> Only read: the restriction theorem for all m, and for β + ξ. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; the exact strength of the restriction theorem for β + ξ and all m.

New:

> For all m together, nonstandard ones included, it is equivalent to WO(ω^(ω²)) in every model of RCA₀, without named maps (`rea_iff`) and for ω·ξ (`reaM_iff`); these are single sentences, and RCA₀ proves the equivalences (`rea_prv`, `reaM_prv`) [Lean, `RoadWeakBaseRea*`, not audited, `lanes/main/agents-2026-12-23/restriction-all/NOTE.md`]. Only by hand: the restriction theorem for β + ξ. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; the exact strength of the restriction theorem for β + ξ, all β, and a fixed number of points.

**ROADMAP.md**, row `rep S`. Old:

> [Lean, not audited, N:restriction-models]; for all m to WO(ω^(ω²)) [hand].

New:

> [Lean, not audited, N:restriction-models]; for all m together to WO(ω^(ω²)) (`rea_prv`, `reaM_prv`) [Lean, not audited, N:restriction-all]; for β + ξ, all β and all m, to BΣ⁰₂ with WO(ω^(ω²)) [hand, no second reader].

**`named-strength/NOTE.md`**, row 11: the table stays; a line that points here was added in section 5.
