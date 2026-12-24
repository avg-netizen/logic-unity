# restriction-beta: the restriction theorem for ξ ↦ β + ξ is BΣ⁰₂ with WO(ω^(ω²)), in Lean

24 December 2026 · Claude (Opus 5.6), subagent. Puts the paper proof of `../restriction-all/NOTE.md`, section "β + ξ, read again", into Lean. Five modules `lean/LogicUnity/CrossRepo/RoadWeakBaseReb{Typ,Num,Up,Low,Sen}.lean`.

**Result [Lean].** In every model 𝔐 of RCA₀: `RebB 𝔐 ↔ BSig2 𝔐 ∧ WOq 𝔐` (`reb_iff`). `RebB` is the restriction theorem for ξ ↦ β + ξ, for all well-orders X of 𝔐, all names β over X and all numbers m of points, nonstandard ones included. It is one sentence, and RCA₀ proves the equivalence with the conjunction of BΣ⁰₂ and WO(ω^(ω²)) (`reb_prv`).

This changes row 11 of `../named-strength/NOTE.md`, where the upper bound had IΣ⁰₂, and it confirms the correction made by hand in `restriction-all`.

## Weak or missing

1. **The definitions, the statements and the proofs have the same author, and nobody else has read them.** Read first: `HullB`, `TypB`, `MinB`, `LeaT`, `RebAt`, `RebB` (Typ); then the formula `rebX` (Sen).
2. **The finite list T may depend on the world X and on β.** `ResB`, without named maps, has one list for all worlds. For β the dependence cannot be avoided [hand]: let Θ consist of the types of the point β = 0 + β itself, one for each number n of terms. Over a β with n terms only the n-th of these types occurs, so one list for all β would be infinite. Whether one list serves all worlds with the same β was not examined.
3. **Sets of types only**, as before: a property given by a formula need not have a set of types.
4. The part on a fixed number of points (below) is by hand only, the case m = 1 only a sketch.
5. The derivation in RCA₀ exists by the completeness theorem; it is not written down.
6. That `RebB` on ℕ is `closed_parts` for β + ξ is not a theorem. (Added 24 December: the properties, the types, "minimal" and "least of its type" agree, `Omr.partsB_true`, `Omr.typB_true`, `Omr.leaT_true`; `RebB` on ℕ now follows from `closed_parts`, `Lsn.rebB_nat`, `../list-names/NOTE.md`.)

## The statement

- Points, places and the order "below at each place" are those of `RoadWeakBaseRes*`. `HullB`, `TypB` are `Hull`, `Typ` with B in place of 0; for B = 0 they are the same by definition (`typB_zero`).
- `RebAt D L B m`: for every set Θ of 𝔐 there is a finite list T of elements of Θ such that the minimal m-tuples with type in Θ are exactly the least tuples of the types in T, and each m-tuple with type in Θ is above one of these.
- `propB_iff`, `typInB_inv`: over one world and for one β the properties of m points that depend only on a closed set around them and their places in it are exactly the classes of types.

## The proof, compared with the six steps on paper

| Step on paper | Lean |
|---|---|
| 1. The order of the exponents fixes the type | `typB_ren`, from `typB_inv` (any closed set around the points decides the type) and a closed superset that uses only exponents of the points (`own_sup`) |
| 2. Canonical tuples over n + 1 copies of ω | `Num`, `num_ex`, `Cano`; a function of the model by `cano_fn` |
| 3. The map h back to the world | **not needed.** `cano_low`: if c(r) ≤ c(s), then a tuple p ≤ s has the type of r. At each number, p takes the smaller one of the two exponents that r and s have there |
| 4. The decidable choice | in `reb_up` |
| 5. Only finitely many are kept | `goodE`, from `good_all` and `blk_lt` of `restriction-all`; the places are pairs (point, part) |
| 6. The list | `leaT_ex` (least copies give least tuples, by `lea_iff`), then BΣ⁰₂ once more for all kept r at once |

No step of the paper proof was wrong. Step 3 becomes simpler: h was the map to the i-th element after b_t, and its values had to exist.

**Both are needed.** `lea_of_reb`: Θ contains only the type of a closed tuple y with all its members as points; its least tuple is the least copy of y. `woq_of_reb`: β = 0 and the world ω.

## A fixed standard number m of points, all β [hand, no second reader]

**The answer to "is it the number of parts that costs?" is yes, as soon as there are two points.**

*For each standard m ≥ 2 the theorem is still equivalent to BΣ⁰₂ + WO(ω^(ω²)).* The upper bound is `reb_up`. The lower bounds need two points; for larger m repeat one of them.
- *WO(ω^(ω²)).* A descending sequence lies below ω^(ω·n) for some n. Take the world X = ω·n, which is a well-order in RCA₀, with b_u = (u, 0) for u < n, and β the sum of all ω^(b_u). The first point is β; it shows all b_u, and it is fixed, since it is the image of 0. The second point is d, changed as follows. In each part u with largest number s, raise the coefficients of all numbers ≤ s by 1, and move all numbers up by 1, so that b_u is not used. Each part is changed by itself and keeps its order, so the whole sequence still descends. Now in each gap the exponents of the second point are the first ones after b_u. So the pair is the least one of its type, and different pairs have different types. The rest is as in `woq_of_reb`.
- *BΣ⁰₂.* As in row 5 of `named-strength`, with the points β and ω^(e_(n−1)) + … + ω^(e_0), b_t < e_t < b_(t+1). In the least pair of this type each e_t is the next element after b_t, since a smaller e_t would give a smaller second point.

*For m = 1 it is WO(ω^ω)* [sketch]. A single point sees little of β. If x ≥ β, its type tells at which place j it first differs from β; its first j terms are then those of β. The largest later exponent is above b, the term of β at place j. If x begins with the largest exponent of β, the type also tells how often. All other exponents are only compared with each other, or are among those already fixed. So the least point of a type exists in RCA₀. Along a descending sequence of points j does not fall and the number of repetitions does not rise, so both become constant, by Σ⁰₁-induction. What remains are names below ω^(ω+1), so WO(ω^ω) is enough. It is necessary by β = 0.

*If the number of terms of β is also a fixed standard number*, WO(ω^ω) is enough for each standard m: there are m·(n + 1) names below ω^ω, `goodM` of `restriction-models` handles a standard number of them, and least copies exist in RCA₀ (section 4 of `named-strength`).

So row 10, column β + ξ, becomes: m = 1 WO(ω^ω); each standard m ≥ 2 the same as row 11.

## Checks

- Official build: exit 0, 4157 jobs, no warning in the five modules. No `sorry`, no `native_decide`, no new axiom.
- `scratch/Chk.lean`: 17 theorems, each with propext, Classical.choice, Quot.sound only; two examples that use `RebB`.
- Kernel replay (`leanchecker`) of the five modules in their final form: exit 0 (`scratch/replay.log`).
- No existing module was changed. The names of the formulas end in `Rb`, because `fMinB` and `fLeaT` exist already in other modules of the namespace `Syn`.

## Texts

**ROADMAP-DETAILS.md**, "Strength of the level with one named map (`rep S`)", two places. Old:

> for β + ξ, all β and all m, to BΣ⁰₂ with WO(ω^(ω²)) [hand, no second reader, `lanes/main/agents-2026-12-23/restriction-all/NOTE.md`].

New:

> for β + ξ, all β and all m, to BΣ⁰₂ with WO(ω^(ω²)) (`reb_iff`, below).

Old:

> Only by hand: the restriction theorem for β + ξ. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; the exact strength of the restriction theorem for β + ξ, all β, and a fixed number of points.

New:

> For β + ξ, all well-orders, all β and all m together, it is equivalent to BΣ⁰₂ with WO(ω^(ω²)) in every model of RCA₀ (`reb_iff`), and RCA₀ proves this as one sentence (`reb_prv`); here the finite list may depend on the well-order and on β [Lean, `RoadWeakBaseReb*`, not audited, `lanes/main/agents-2026-12-23/restriction-beta/NOTE.md`]. For β + ξ, all β, and a fixed standard number m of points: the same for m ≥ 2, and WO(ω^ω) for m = 1 [hand, m = 1 a sketch, no second reader, same note]. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀.

**ROADMAP.md**, row `rep S`. Old:

> for β + ξ, all β and all m, to BΣ⁰₂ with WO(ω^(ω²)) [hand, no second reader].

New:

> for β + ξ, all β and all m, to BΣ⁰₂ with WO(ω^(ω²)) (`reb_prv`) [Lean, not audited, N:restriction-beta].

**`lanes/main/weak-base/EXPOSITION.md`**, section 4. Old:

> For β + ξ, all β and all m, it is equivalent to BΣ⁰₂ together with "ω^(ω²) is a well-order" *(hand, `restriction-all`)*.

New:

> For β + ξ, all β and all m, it is equivalent to BΣ⁰₂ together with "ω^(ω²) is a well-order" (`reb_iff`, as a sentence `reb_prv`; not yet read by a second reader); there the finite list may depend on the order and on β.

In the list of files there, item 6: add the note `restriction-beta`.

**`named-strength/NOTE.md`**, rows 10 and 11: the table stays; a line that points here was added in section 5.
