# hand-remarks: the remarks on strength that were only argued by hand

24 December 2026, Claude (Opus 5.6), subagent. Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseHnd{Fst,Min,Nam,Pla,Aca,Sen}.lean`, namespace `LogicUnity.CrossRepo.WeakBase.Hnd`. No existing module was changed.

## 1. Errors, weak points, missing

1. **One remark was wrong.** ROADMAP-DETAILS.md said, for the level with one named map (worlds ω^X): "As for `clos`: … minimal elements of sets of copies [are equivalent] to BΣ⁰₂". The right principle is **IΣ⁰₂**, already without a named map (`minB_iff`, `min0_iff`). The same entry stands in `named-strength/NOTE.md`, row 8, in three columns. For `clos` itself, the names N(X), BΣ⁰₂ is right (`min_iff`). The mistake is explained in section 2.3.
   That BΣ⁰₂ and IΣ⁰₂ differ is quoted (Simpson, arXiv 1508.02655, as in `named-strength`), not proved here.
2. The corrected statement is for the order **place by place on the names**, as in `LeastB` and `MinCop`. For the finer order exponent by exponent the old argument is right, and the principle is BΣ⁰₂ [hand].
3. For ω·ξ the correction is [hand] only: put the blocks of the proof into Y, where ω·ξ changes nothing; the upper bound uses only that a copy is determined by its exponents.
4. "For one fixed closed pattern": the number of places has to be standard. For one single nonstandard number of places nothing is said; for all together it is BΣ⁰₂.
5. The number k of terms of β is counted with repetitions. Only the different exponents of β should matter [hand, not proved].
6. The statements for a fixed number are schemes: one sentence for each standard k. The statement for all k at once is the one that needs BΣ⁰₂ or IΣ⁰₂.
7. The proofs of `cmp_fix`, `occ_fix` and `cmpP_fix` are those of `cmp_of_isig`, `occ_of_isig` and `cmpP_of_isig` with other sources for the table, the first elements and the least copies. The old modules could have been written with these as hypotheses; I did not change them, so the text is there twice.
8. No second reader. The derivations exist by the completeness theorem; none is written down.

## 2. On paper first

### 2.1 The first ω elements as a sequence

Let f(m) be the tuple of the first m elements of X, for all m, as one function of the model. The least copy of a closed pattern E is its canonical copy along ω (found by a search that does not know X) with the seed i replaced by the element number i. So it is computed from E and f. Conversely the least copies of the patterns 0, 1, x₀ < … < x_(m−1) show the first m elements. Hence for **each single** linear order:

one function to the least copies of all closed patterns ⇔ the first m elements for all m by one function (`lea_iff_fst`).

For an infinite well-order an increasing enumeration of an initial part is enough (`fst_of_enum`). For the lists of minimal copies of all patterns compose with the index function `idx_fun` of `min-finite`; for a closed pattern the list has only one member, its least copy, so the converse holds, too (`lis_iff_fst`). No well-order is needed; X only has to be good and infinite.

### 2.2 A fixed number of places

C is a nonempty set of copies of D. Go through the places p = 0, …, n − 1. At a place of a seed or a mark keep those copies in C whose value there is least. This is again a nonempty set of the model. After n steps all seeds and marks are fixed, and they determine the copy. The induction on n is outside of the model, so n is standard, but **D ranges over all closed patterns with n places** (`min_fix`).

### 2.3 Minimal elements in ω^X: IΣ⁰₂

*Where the old argument fails.* It said: along a descending sequence of copies each exponent becomes constant, and BΣ⁰₂ gives a common stage. In N(X) every seed is itself a member of the closed set, so its values do not increase. In ω^X the members are partial sums. From ω^a + ω^b to ω^a′ + ω^b′ with a′ < a, the exponent b may go up. So b is known to become constant only after a has, and so on: an induction along the exponents, for a Σ⁰₂ statement.

*Upper bound.* Number the exponents. "There is c in C such that no c′ in C is lexicographically below c in the first N exponents" is Σ⁰₂ and inductive in N: keep the first N exponents and take the least value of the next. After all exponents c is minimal place by place. For a standard number of members the induction is outside, and RCA₀ is enough (`minB_fix`).

*Lower bound.* Let P(x) = ∃y ∀z R(x, y, z) with P(0) and P(x) → P(x+1), and suppose P(n) fails. Let g(i, s) be the least y not refuted for i up to the stage s; it does not go down with s, and it is bounded iff P(i).
- The well-order has a block for each i ≤ n, the block of n first. In block i there is a point (i, r) for each stage r at which some g(j, ·), j ≤ i, has a new value. (i, r′) with r′ > r lies below (i, r) if between them only g(i, ·) has changed, and above it otherwise.
- It is a well-order: a descending sequence stays in one block i from some point on, and then below its point with the least stage. All g(j, ·), j < i, are constant from there, so P(j) for all j < i, so P(i); but g(i, ·) would grow for ever.
- At the stage s let v_s be the points of the blocks 0, …, n for the stage s. They decrease, so the partial sums form a closed tuple, and all these tuples are copies of each other. They form a set of the model.
- After every stage s some g(i, ·) with i ≤ n changes, since g(n, ·) is not bounded. For the least such i the points before i stay and the point i goes down. So the later tuple lies below the earlier one at every place, and it is different: no minimal element.

### 2.4 β with a fixed number of terms

The k terms of β divide X into k + 1 gaps. To choose one object for each gap no principle is needed when k is standard (`seq_fix`). This gives
- the table of the finite gaps with one bound for their elements (`tab_fix`), before from IΣ⁰₂;
- the first elements of all gaps (`star_fix`), before from BΣ⁰₂.

*Least copies.* BΣ⁰₂ was used here for the number of exponents of the pattern, which may be nonstandard, so one more step is needed. A closed set has at most as many exponents as members (`few_exp`). In each gap take the first elements, as many as there are, but at most the number of members. Each copy can be pushed down into them, gap by gap, and no exponent goes up. So for each exponent the best copy is found among finitely many copies below one bound.

*Comparison and occurrence* then go as before. All four statements hold for every well-order and every β with k terms (`all_fix`); k = 0 is the level without a named map.

### 2.5 ACA₀ in ω^X

- If ω^X is a well-order for every well-order X, then ω^ω is one, so the terms x·ω^β, β < ω^ω, are well-ordered, and N(X) is ω^(terms). Now use `ca_of_wo`.
- The least copy of 0, ω^(x₀), …, ω^(x_(m−1)) shows the first m elements; now use `ca_of_first`. Only β = 0 is used.

## 3. Definitions

| Name | Place | Meaning |
|---|---|---|
| `FstF D' L` | `Fst` 27 | one function f of the model: f(m) is the least increasing m-tuple, for all m |
| `LeaF`, `MinL` | `Fst` 29, 31 | one function: least copies of all closed patterns; lists (`LisD`) for all patterns with a place |
| `MinAt D' L D` | `Min` 24 | the statement of `MinCop` for one order and one pattern |
| `LeaAt`, `CmpAt`, `OccAt`, `CmpPAt` | `Nam` 27–34 | the bodies of `LeaB`, `CmpB`, `OccF`, `CmpP` for one order and one β; the originals are these for all, by definition (`leaB_iff_at` and the next three, 37–40) |
| `MinAtB D L B` | `Pla` 28 | for each closed tuple y and each nonempty set C of the model of copies of y there is c in C such that each c′ in C which is at no place above c is c |
| `MinB` | `Pla` 32 | this for all well-orders and all β |
| `LeaFB D L B` | `Aca` 63 | one function gives the least copy of every closed tuple |

## 4. Theorems

In every model of RCA₀, numbers possibly nonstandard; k and n are standard numbers.

| Theorem | Place | Content |
|---|---|---|
| **`lea_iff_fst`** | `Fst` 176 | linear order: `LeaF` ⇔ `FstF` |
| **`lis_iff_fst`** | `Fst` 224 | infinite good order: `MinL` ⇔ `FstF` |
| `fst_of_enum` | `Fst` 63 | an increasing enumeration of an initial part gives `FstF` |
| **`min_fix`** | `Min` 28 | well-order, closed pattern with n places: `MinAt` |
| **`all_fix`** | `Nam` 313 | well-order, β with k terms: `LeaAt`, `CmpAt`, `OccAt`, `CmpPAt` (`lea_fix` 88, `cmp_fix` 173, `occ_fix` 231, `cmpP_fix` 268) |
| **`minB_iff`** | `Pla` 382 | `MinB` ⇔ IΣ⁰₂ |
| **`min0_iff`** | `Pla` 384 | the same with β = 0 only |
| `minB_fix` | `Pla` 108 | closed tuples with n members, any β: minimal elements in RCA₀ |
| **`pw_iff`** | `Aca` 57 | (X well-order → ω^X well-order, for all X) ⇔ ACA₀ |
| **`leaFB_iff`** | `Aca` 219 | (`LeaFB` for all well-orders and all β) ⇔ ACA₀ |

As sentences derivable in RCA₀ (`Sen`; each has a theorem `tru_…` on its meaning):

| Derivation | Line | Content |
|---|---|---|
| `fst_prv`, `fstL_prv` | 139, 141 | the two equivalences of 2.1 |
| **`minB_prv`** | 143 | IΣ⁰₂ ⇔ minimal elements in ω^X |
| `pw_prv`, `leaF_prv` | 145, 147 | the two equivalences with ACA₀ |
| `minN_prv`, `minBN_prv` | 150, 151 | for each n: minimal elements for n places, for n members |
| `leaN_prv`, `cmpN_prv`, `occN_prv`, `cmpPN_prv` | 153, 155, 157, 159 | for each k: the four statements for β with k terms |

## 5. The other statements without a Lean name

"Strength of the level with one named map":

| Statement | Verdict |
|---|---|
| without S: least copies, comparison, occurrence in RCA₀ | **proved now**, `all_fix` with k = 0 |
| β + ξ, one function to all least copies ⇔ ACA₀ | **proved now**, `leaFB_iff` |
| ω^X well-order ⇔ ACA₀ | **proved now**, `pw_iff` |
| minimal elements ⇔ BΣ⁰₂ | **wrong; corrected**, `minB_iff` |
| the reason for BΣ⁰₂ and IΣ⁰₂ is the number of terms | **proved now** in the form `all_fix` |
| ω·ξ over ω + Y: least copies, comparison, occurrence, finite closed supersets | medium: the finite exponents are forced, the rest is the case k = 0 for Y; `ClosedM` and `mul_map` of `restriction-models` exist |
| ω·ξ: one function to all least copies ⇔ ACA₀, minimal elements ⇔ IΣ⁰₂ | easy after the row before |
| representation for β + ξ | there in substance: a copy of a closed tuple is closed (`copB_closed`), the tuples with one datum are one class of copies (`occ_copy`) |
| isomorphism for β + ξ in a model ("same datum iff isomorphic") | easy; now only on ℕ (`datB_true`) |
| recovery: maps that keep all copies come from embeddings, for both maps | medium; the model is `rec_names` |
| restriction theorem for β + ξ, all β, all m ⇔ BΣ⁰₂ with WO(ω^(ω²)) | long; hand argument in `restriction-all` |
| the relations by moving maps are the arithmetical ones, below ACA₀ | not settled; not a remark to formalize but a question |

"Strength of the level of closed sets" and "Beyond the level":

| Statement | Verdict |
|---|---|
| first ω elements given as a sequence: RCA₀ | **proved now**, `lea_iff_fst`, and more: ⇔ |
| one fixed closed pattern: RCA₀ | **proved now**, `min_fix`, for each standard number of places |
| "weaker theories were not examined", "no derivation is written down" | remarks on what was not done; nothing to prove |

All other statements of these two paragraphs have a Lean name.

## 6. Checks

* Official build of the six modules: completed, 4155 jobs, no warnings in them (`scratch/build-summary.log`).
* Axioms: `propext`, `Classical.choice`, `Quot.sound` for all 305 declarations of the six modules (`scratch/Ax.lean`, `Ax.log`). No `sorry`.
* Kernel replay with leanchecker: six modules, all accepted (`scratch/kernel.log`).
* A second reader has to look at `MinAtB`, `FstF`, `LeaF`, `MinL`, `LeaFB`, `MinAt`, and at the statements of the `tru_…` theorems.

## 7. Suggested text

Each old text occurs exactly once in its file (`scratch/quotes.py`).

**ROADMAP.md**, row `rep S`. Old:

> for β with a fixed number of terms RCA₀ is enough [hand].

New:

> for β with a fixed number of terms RCA₀ is enough for all of these (`Hnd.all_fix`), and "each nonempty set of copies of a closed tuple has a minimal element" is equivalent to IΣ⁰₂, also without a named map (`Hnd.minB_prv`, `Hnd.min0_iff`) [Lean, no second reader, N:hand-remarks].

**ROADMAP-DETAILS.md**, "Beyond the level", two places. Old:

> (if the first ω elements of X are given as a sequence, RCA₀ is enough [hand])

New:

> (for one single linear order X such a function exists iff one function gives the first m elements of X for all m, `Hnd.lea_iff_fst`; the same for the lists of all minimal copies along an infinite good order, `Hnd.lis_iff_fst`; so if the first ω elements of X are given as a sequence, RCA₀ is enough [Lean, no second reader, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`])

Old:

> (for one fixed closed pattern RCA₀ is enough [hand])

New:

> (for each standard number n, RCA₀ is enough for all closed patterns with n places, `Hnd.min_fix` [Lean, no second reader, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`])

**ROADMAP-DETAILS.md**, "Strength of the level with one named map (`rep S`)", one place. Old:

> the reason is the nonstandard number of terms of β, and for a fixed standard number RCA₀ is enough. As for `clos`: one function to all least copies is equivalent to ACA₀, minimal elements of sets of copies to BΣ⁰₂, the well-ordering of ω^X to ACA₀.

New:

> the reason is the nonstandard number of terms of β: for each standard number k RCA₀ is enough for all β with k terms, for least copies, comparison and occurrence (`Hnd.all_fix`; k = 0 is the level without S). As for `clos`, one function to all least copies is equivalent to ACA₀ (`Hnd.leaFB_iff`), and so is the well-ordering of ω^X for all X (`Hnd.pw_iff`). Different from `clos`: minimal elements of sets of copies, in the order place by place, are equivalent to IΣ⁰₂ (`Hnd.minB_iff`), already without S (`Hnd.min0_iff`), and not to BΣ⁰₂ as was said here before; the members are partial sums, and when a sum goes down its later exponents may go up. For closed tuples with a standard number of members RCA₀ is enough (`Hnd.minB_fix`). These statements hold in every model of RCA₀ and are derivable sentences, one for each k where a standard number occurs [Lean, `RoadWeakBaseHnd*`, no second reader, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`]; for ω·ξ, IΣ⁰₂ for minimal elements is [hand].

**lanes/main/weak-base/EXPOSITION.md**, section 4, two places. Old:

> | The comparison above for patterns given as abstract tables | equivalent to IΣ⁰₂ | `cmpP_iff` | yes, `Syn.cmpP_prv` | `audit-combined-7` |

New:

> | The comparison above for patterns given as abstract tables | equivalent to IΣ⁰₂ | `cmpP_iff` | yes, `Syn.cmpP_prv` | `audit-combined-7` |
> | Over every well-order, for every β, each nonempty set of copies of a closed tuple has a minimal element | equivalent to IΣ⁰₂ | `Hnd.minB_iff`† | yes, `Hnd.minB_prv`† | nobody |
> | For every well-order and every β one function gives the least copies of all closed tuples | equivalent to ACA₀ | `Hnd.leaFB_iff`† | yes, `Hnd.leaF_prv`† | nobody |
> | For every well-order X, ω^X is a well-order | equivalent to ACA₀ | `Hnd.pw_iff`† | yes, `Hnd.pw_prv`† | nobody |

Old:

> The reason for BΣ⁰₂ and IΣ⁰₂ is that β may have a nonstandard number of terms. For β with a fixed number of terms RCA₀ is enough, and ω·ξ adds nothing if the worlds are given so that the map exists on the names *(both hand, `named-strength`)*.

New:

> In the rows on least copies, comparison and occurrence the reason for BΣ⁰₂ and IΣ⁰₂ is that β may have a nonstandard number of terms. For β with a fixed ordinary number of terms RCA₀ is enough for all four [`Hnd.all_fix`†]. For minimal elements the reason is the number of members of the closed set, not β: β = 0 is enough for IΣ⁰₂ [`Hnd.min0_iff`†], and for a fixed ordinary number of members RCA₀ is enough [`Hnd.minB_fix`†]. This differs from section 3, where it was BΣ⁰₂: here the members are partial sums, and when a sum goes down, its later terms may go up. ω·ξ adds nothing if the worlds are given so that the map exists on the names *(hand, `named-strength`)*.

**lanes/main/stage-3/EXPOSITION.md**, section 3, "Strength". Old:

> Here a pattern is given by a closed tuple of the same world. The other calculi of this section were not examined.

New:

> Here a pattern is given by a closed tuple of the same world. For β with a fixed number of terms RCA₀ is enough for both [`WeakBase.Hnd.all_fix`†]. Minimal elements in sets of copies cost IΣ⁰₂, also without a named map [`WeakBase.Hnd.minB_iff`†, `WeakBase.Hnd.min0_iff`†]. The other calculi of this section were not examined.

**lanes/main/agents-2026-12-23/named-strength/NOTE.md**, table, row 8 (a note of an earlier target; a correction there would help its readers). Old:

> | 8 | every nonempty set of copies of one pattern has a minimal element | ⇔ BΣ⁰₂ | ⇔ BΣ⁰₂ | ⇔ BΣ⁰₂ | ⇔ BΣ⁰₂ |

New:

> | 8 | every nonempty set of copies of one pattern has a minimal element (corrected 24 December: `../hand-remarks/NOTE.md`; BΣ⁰₂ was wrong in the first three columns) | ⇔ IΣ⁰₂ [Lean] | ⇔ IΣ⁰₂ [hand] | ⇔ IΣ⁰₂ [Lean] | ⇔ BΣ⁰₂ [Lean] |
