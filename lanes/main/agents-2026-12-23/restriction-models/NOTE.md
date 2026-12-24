# restriction-models: the restriction theorem without named maps and with ω·ξ, in every model of RCA₀

24 December 2026 · Claude (Opus 5.6), subagent. Task: the part of "Strength of the level with one named map (`rep S`)" that was only read, the restriction theorem `closed_parts` (rows 10 and 11 of `../named-strength/NOTE.md`). Eight modules `lean/LogicUnity/CrossRepo/RoadWeakBaseRes{Dic,Typ,Up,Low,Sen,Mul,MulUp,MulSen}.lean`.

**Result.** For each standard number m ≠ 0 of points, in every model of RCA₀: the restriction theorem for m points ⇔ WO(ω^ω), without named maps (`res_iff`) and for ω·ξ over ω + Y (`resM_iff`). Both are also sentences, one for each m, and RCA₀ proves the equivalences (`res_prv`, `resM_prv`). For all m together and WO(ω^(ω²)) there is only a paper check.

## Weak or missing

1. **Definitions and proofs have the same author, and nobody else has read them.** Read first: `Hull`, `Typ`, `Plc` (Typ), `MinP`, `Lea`, `ResB` (Up); for ω·ξ `FD`, `FL`, `Sf`, `ClosedM`, `FctS`, `DatM` (Mul), `ResM` (MulUp); the formulas `resX`, `owoX` (Sen), `resMX` (MulSen). The notions below them are those of `RoadWeakBaseNam*` and `RoadWeakBaseOcc*`.
2. **The theorem in the model speaks only of properties whose types form a set of the model.** On paper `closed_parts` is stated for every property. In a model of RCA₀ a property given by a formula need not have a set of types; for those nothing is claimed.
3. **m is standard.** The upper bound uses an induction on m outside of the model. For a nonstandard m only this is in Lean: the theorem follows from good pairs of m-tuples (`res_of_good`, `resM_of_good`), and it gives WO(ω^ω) if m ≠ 0 (`res_low`, `resM_low`).
4. β + ξ is not treated, apart from this: the case without named maps is β = 0, so the theorem for all β together gives WO(ω^ω) at once.
5. No theorem says that `ResB` or `ResM` on ℕ is `closed_parts`. What is known on ℕ: two closed tuples have the same datum iff they are isomorphic for `rep (β + ·)`, here β = 0 (`datB_true`). For ω·ξ: the map used is the map ω·ξ of the model (`mul_map`, with `MulF`), and `MulF` is ω·ξ on ℕ (`mul_true`); the data `DatM` have no such theorem. (Added 24 December: they have one now, `Omr.isoM_true`; and the properties in the hypothesis of `closed_parts` are the sets of types, `Omr.partsM_true`, for β = 0 `Omr.partsB_true`. The finite lists: `ResB` and `ResM` on ℕ, for m ≥ 1, now follow from `closed_parts`, `Lsn.resB_nat`, `Lsn.resM_nat`, `../list-names/NOTE.md`.)
6. The derivations in RCA₀ exist by the completeness theorem; none is written down, and there is one for each m, not one for all m.

## What "depends only on the pattern of a closed set around the points" means in a model

- The points are a sequence s of length m of names over (D, L) (`Pts`). A closed set is a closed tuple y (`ClosedB` with β = 0). Its pattern is its datum, the number that lists all true facts about its places (`DatB`). The places of the points in y are a sequence σ (`Plc`).
- **The hypothesis on Φ** (`Inv`, the hypothesis `inv` of `closed_parts` with data for patterns; the worlds here are all linear orders of the model): if s and s′, in two worlds, are at the same places σ of closed tuples with the same datum, then Φ(s) gives Φ(s′).
- **The type of s** is the pair of the datum of the least closed superset of s and the places of s in it (`Typ`). Each s has exactly one type (`typ_ex`, `typ_uniq`).
- `typ_inv`: any closed tuple around s, not only the least one, fixes the type. So the properties with the hypothesis are exactly the classes of types: `prop_iff` (Φ(s) iff the type of s is one of the types of Φ), `typIn_inv` (every class of types is such a property).
- So the statement in the model takes a **set Θ of the model**, and Φ(s) says "the type of s is in Θ", in all worlds at once.

**`ResB 𝔐 m`.** For every set Θ of 𝔐 there is a number T, the code of a finite list of elements of Θ, such that for every well-order (D, L) of 𝔐:
1. the minimal m-tuples with type in Θ are exactly the least tuples of the types in T;
2. each m-tuple with type in Θ is, place by place, above the least tuple of a type in T.

T is chosen before the world. "Least tuple of the type t" (`Lea`) is: a tuple of type t that is below every tuple of type t at each place. "WO(ω^ω)" is: the names over the numbers of the model, in the lexicographic order, are a well-order of the model.

## The paper argument at nonstandard numbers

**No step is wrong for standard m.** What was not stated there, and is now proved:

- *Minimal tuples.* "A search gives the finite list" gives a finite list below everything. That the minimal tuples are exactly those of a sublist needs that each tuple of a finite set is above a minimal one (`min_below`), and that a tuple which is minimal over the numbers stays so in every world.
- *One list for all worlds.* A type with r exponents has a least tuple over X as soon as X has r elements: the canonical tuple with the first r elements of X (`lea_img`). Two types are compared over X in the same way as over the numbers, since the least r-tuple of X begins with the least r′-tuple for r′ < r (`least_agree`). (`../named-models/NOTE.md` had already noted that a step on minima is missing.)
- *Canonical tuples of the same type are equal* (`can_uniq`): an induction on the exponents, valid for a nonstandard number of them.
- *Lower bound.* The descending sequence is given only as a function; its types need not form a set. One takes a subsequence along which the codes of the types increase (`thin`).

Upper bound in Lean, not the way of the paper (which uses products of well-orders):
- WO(ω^ω) gives good pairs for M-tuples of **numbers**, for each M of the model, also nonstandard (`dickson`). The boxes of the paper with fixed values at some places; their measures ω^(M − c) form a descending sequence of names.
- From k names and N numbers to k + 1 names (`prod`), for k standard, all N at once: either infinitely many of the last names lie below one of them, then each is given by the number of its exponents ≥ e for e < N′, which are N′ more numbers; or the last names do not decrease along a subsequence. This is where k has to be standard, since the claim for k is not a bounded formula.

Lower bound as on paper: raise all coefficients below ω^N by 1 (`Pad`, `pad_lt`); then each name is the least of its type (`self_least`).

*For ω·ξ.* The hull of the points consists of 0 and of the beginnings of the points with a number j subtracted from the finite exponents (`hullM_iff`). Closed tuples with the same datum have the same finite exponents (`fin_fix`, an induction inside the model). So over the empty Y a name is fixed by its type, and no raising is needed. For the upper bound a name over ω + ω is a pair of names below ω^ω (`spl_lt`), so m points are 2m names.

## Theorems

For every model of RCA₀, nonstandard numbers included, except where "standard" is said.

| Theorem | Content |
|---|---|
| `dickson` (Dic) | WO(ω^ω) ⇒ good pairs for M-tuples of numbers, every M of the model |
| `prod` (Dic) | WO(ω^ω) ⇒ good pairs for k names below ω^ω and N numbers, k standard, every N |
| `typ_ex`, `typ_uniq`, `typ_inv` (Typ); `typM_…` (Mul) | types exist, are unique, and are fixed by any closed set around the points |
| `prop_iff`, `typIn_inv` (Up); `propM_iff`, `typInM_inv` (MulUp) | the properties of the paper are the classes of types |
| `res_of_good` (Up), `resM_of_good` (MulUp) | good pairs of m-tuples ⇒ the restriction theorem, every m of the model |
| `res_low` (Low), `resM_low` (MulUp) | the restriction theorem for one m ≠ 0 of the model ⇒ WO(ω^ω) |
| **`res_iff`** (Low), **`resM_iff`** (MulUp) | m standard, m ≠ 0: `ResB 𝔐 m` ⇔ WO(ω^ω); `ResM 𝔐 m` ⇔ WO(ω^ω) |
| `mul_map` (Mul) | over ω + Y the map ω·ξ exists as a function of the model |
| **`res_prv`** (Sen), **`resM_prv`** (MulSen) | m ≠ 0: RCA₀ proves `owoSent ↔ resSent m` and `owoSent ↔ resMSent m` |

## All m together, and WO(ω^(ω²)) [hand, read only]

"The restriction theorem for all m of the model ⇔ WO(ω^(ω²))", without named maps and for ω·ξ: **confirmed by reading, also at nonstandard m, with one precision.**

- *Upper bound.* By `res_of_good` and `resM_of_good` [Lean] it is enough to find good pairs of m-tuples of names below ω^ω, for each m (for ω·ξ of 2m-tuples, by `spl_lt` [Lean]). A box is a product of m intervals of type ω^ω or ω^e. Its measure is ω^(ω·u + s), with u the number of places of type ω^ω and s the sum of the other e. When a tuple of the box is read, the box is replaced by finitely many boxes; in each of them one factor ω^ω became an ω^e, or one e became smaller. So the sum of the measures descends, below ω^(ω·m + 1). The invariant "every later tuple lies in a box" is Π⁰₁. No step uses that m is standard. A proof in Lean would be `dickson` with two kinds of factors.
- *From all m to ω^(ω²).* A descending sequence below ω^(ω²) stays below ω^(ω·m), with m read from its first term.
- *Lower bound, ω·ξ.* Names below ω^(ω·m) are m-tuples of names below ω^ω in the lexicographic order. Different tuples have different types (`canM_uniq` [Lean], every m), and a later term is not above an earlier one: at the first place where they differ it is smaller. The rest is as in `resM_low`.
- *Lower bound without named maps*, with m + 1 points, the last one ω^N + … + ω^0. **The precision: N must depend on the term of the sequence.** The first term bounds the exponents only at the first place, not at the later ones. This does no harm: with N_n above all exponents of the n-th term each tuple is canonical, so the least of its type, and only the first m places are compared.

Row 11 for β + ξ was not looked at again.

## Checks

- Official build of all eight modules: exit 0 (`scratch/build{,2,3}.log`). No `sorry`, no `native_decide`, no new axiom. `scratch/Ax.lean`, `scratch/Ax2.lean`: 29 lines, each with the three standard axioms.
- Kernel replay (`leanchecker`) of the eight modules in their final form: exit 0 (`scratch/replay.log` for Dic and Typ, `scratch/replay2.log` for the other six). `Up` and `Low` were changed once after the first replay (the part on finite lists stated for any linear order, the thinning as a lemma of its own) and replayed again.
- No existing module of another task was changed.

## Texts

**ROADMAP-DETAILS.md**, paragraph "Strength of the level with one named map (`rep S`)", at the end. Old:

> Only read: the restriction theorem. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; the exact strength of the restriction theorem for β + ξ and all m.

New:

> The restriction theorem for a set of types: for each standard number m ≠ 0 of points it is equivalent to WO(ω^ω), in every model of RCA₀, without named maps (`res_iff`) and for ω·ξ over ω + Y (`resM_iff`); for each m this is a sentence derivable in RCA₀ (`res_prv`, `resM_prv`). A property that depends only on a closed set around the points is a class of types (`prop_iff`); the theorem speaks of those whose types form a set of the model [Lean, `RoadWeakBaseRes*`, not audited, `lanes/main/agents-2026-12-23/restriction-models/NOTE.md`]. Only read: the restriction theorem for all m, and for β + ξ. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; the exact strength of the restriction theorem for β + ξ and all m.

In the same paragraph, at the head, "and the restriction theorem has been read by a second reader" may stay; it refers to the paper proof.

**ROADMAP.md**, row `rep S`, at the end of the part on strength. Old:

> [Lean, second reader N:audit-combined-7, N:nam-occurrence]; for β with a fixed number of terms RCA₀ is enough.

New:

> [Lean, second reader N:audit-combined-7, N:nam-occurrence]; for β with a fixed number of terms RCA₀ is enough [hand]. The restriction theorem for a fixed number m ≠ 0 of points is equivalent to WO(ω^ω), without named maps and for ω·ξ, for sets of types (`res_prv`, `resM_prv`) [Lean, not audited, N:restriction-models]; for all m to WO(ω^(ω²)) [hand].

**`named-strength/NOTE.md`**, rows 10 and 11: the table stays; two lines that point here were added in section 5.
