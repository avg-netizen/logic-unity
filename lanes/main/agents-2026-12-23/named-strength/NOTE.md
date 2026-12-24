# named-strength: what the level with one named map costs over RCA₀

24 December 2026 · Claude (Opus 5.6), subagent. Model: `../closed-strength/NOTE.md` with the remarks in `../stage3-page-2/NOTE.md`. Level: `rep S` of `../named-rep/NOTE.md`, S = ξ ↦ β + ξ or ξ ↦ ω·ξ.
Grades: [Lean] in a library module; [hand] argued only here; [source] read; [recalled] from memory. Modules `RoadCrossRootMainBenchNst{Map,Copy}.lean`, namespace `MainBenchNst`.
Only equivalences over RCA₀ and well-ordering statements; nothing on large cardinals or consistency strength.

**Answer.** The expectation is right for ω·ξ and wrong for β + ξ.
- *ω·ξ* adds no strength to any theorem, if the worlds are given so that the map exists on the names. That it exists for every well-order X given by its order relation alone is itself equivalent to ACA₀.
- *β + ξ*, with every β allowed as a name, does add something, **inside the level**: "each pattern with a copy has a least one" is equivalent to BΣ⁰₂, and "one function compares all least copies" to IΣ⁰₂. Without S, and for `clos`, both are provable in RCA₀. The reason is that β may have a nonstandard number of terms. If the number of terms of β is a fixed standard number, RCA₀ is enough again.

## 1. Weak, missing, open

1. **Nothing is formalized in RCA₀.** All upper bounds and all equivalences are [hand]. In Lean both sides are true, so Lean certifies only the constructions of section 6.
2. **The extra strength of β + ξ is strength of finite bookkeeping** (induction and collection for numbers), not of set existence, and it disappears for each fixed standard number of terms of β. One should not read it as "the named map is strong".
3. **The relations are taken in their arithmetical form**: `Easier` as "x′ − x ≤ y′ − y", `Tight` as "y = x + ω^e", the stop as the next partial sum. The definitions through moving maps quantify over functions. That the two agree uses "an increasing map does not move a point down", which I can prove for ω^X only if ω^X is a well-order, so in ACA₀. Whether less is enough is open. This concerns `mrp` in the same way, not S.
4. The restriction theorem for all β together is only located between two bounds (rows 10 and 11).
5. Its upper bound uses a reification argument for products that I sketch in section 4 and did not write out.
6. The worlds are ω^X and its initial segments given by a name. For a well-order without names already the normal form of its order type costs ATR₀ (Hirst's survey, Theorem 37 [source]).
7. Weaker base theories were not examined. No second reader. No claim of novelty.

## 2. How the statements are read over RCA₀

- **Names.** X is a countable linear order, given by its set and its relation. Names are the nonincreasing finite lists of elements of X in the lexicographic order; this is ω^X. A list a₁ ≥ … ≥ a_k stands for ω^a₁ + … + ω^a_k. "Well-order": no infinite descending sequence, or equivalently every nonempty set has a least element (survey, Theorem 1 [source]).
- **β + ξ.** β is a name B. The map keeps the terms of B down to the size of the first term of ξ and then writes ξ (`plus`). It is computable from X and B, increasing (`plus_strict`), and needs nothing else.
- **ω·ξ.** It replaces each term e by 1 + e. So it needs the function H: e ↦ 1 + e on X: increasing, with all elements as values except the least one.
  - *For every infinite well-order X this function exists* ⇔ ACA₀ [hand + Lean]. From H one gets the first elements of X as the sequence m, H m, H H m, … (`shift_ini`); along `Rng f` this gives the range of f (`rng_shift`). Conversely H is arithmetical in X.
  - *Therefore* worlds for ω·ξ are taken over X = ω + Y, with the summand marked. Then H is computable. No order type of infinite X is lost.
- **Copies** are given by the exponents V 0 < V 1 < … of the steps. A pattern is finite data with a primitive recursive check.
- **β is part of the world**, so "for every β" stands inside the statements unless I say otherwise.
- **Without S** means `rep` for β = 0: order, sizes of steps, first point 0. `mrp` has in addition a free first point.

## 3. Result

In the rows, X is a well-order unless "linear" is said; for ω·ξ it is ω + Y.

| | Statement | without S | ω·ξ | β + ξ, all β | `clos` |
|---|---|---|---|---|---|
| 1 | the order of the names, S on the names (X linear) | RCA₀ | RCA₀ | RCA₀ | RCA₀ |
| 2 | each finite set has a finite least closed superset (X linear) | RCA₀ | RCA₀ | RCA₀ | RCA₀ |
| 3 | copies = finite closed sets; one pattern iff isomorphic; `Lies`, `Few` (X linear) | RCA₀ | RCA₀ [Lean, `../omega-rest/NOTE.md`, `../list-names/NOTE.md`] | RCA₀ [Lean, `../omega-rest/NOTE.md`, `../list-names/NOTE.md`] | RCA₀ |
| 4 | maps that keep copies = embeddings (X linear) | RCA₀ | RCA₀ | RCA₀ | RCA₀ |
| 5 | **each pattern with a copy has a least copy** | RCA₀ | RCA₀ | **⇔ BΣ⁰₂** | RCA₀ |
| 6 | **one function compares the least copies of all patterns; one function decides occurrence** | RCA₀ | RCA₀ | **⇔ IΣ⁰₂** | RCA₀ |
| 7 | one function to all least copies | ⇔ ACA₀ | ⇔ ACA₀ [Lean, `../omega-rest/NOTE.md`] | ⇔ ACA₀ [Lean, `../hand-remarks/NOTE.md`] | ⇔ ACA₀ |
| 8 | every nonempty set of copies of one pattern has a minimal element (corrected 24 December: `../hand-remarks/NOTE.md`; BΣ⁰₂ was wrong in the first three columns) | ⇔ IΣ⁰₂ [Lean] | ⇔ IΣ⁰₂ [Lean, `../omega-column/NOTE.md`, also rows 2, 4, 5, 6] | ⇔ IΣ⁰₂ [Lean] | ⇔ BΣ⁰₂ [Lean] |
| 9 | ω^X is a well-order | ⇔ ACA₀ | ⇔ ACA₀ | ⇔ ACA₀ | ⇔ ACA₀ (for N(X)) |
| 10 | restriction theorem, m a fixed standard number | ⇔ WO(ω^ω) | ⇔ WO(ω^ω) | at least WO(ω^ω), at most the upper bound of 11 | not stated there |
| 11 | restriction theorem, all m | ⇔ WO(ω^(ω²)) | ⇔ WO(ω^(ω²)) | between BΣ⁰₂ + WO(ω^(ω²)) and IΣ⁰₂ + WO(ω^(ω²)) | not stated there |

For β with a fixed standard number of terms, the column β + ξ is the same as the column without S.

The column `clos` is from `closed-strength`, and row 5 there is [Lean] in all models of RCA₀ (`least_copy` of `clos-models`), also row 7 (`ca_iff_clos`).

Known relations between these principles: IΣ⁰₂ implies BΣ⁰₂ and WO(ω^ω); BΣ⁰₂ and WO(ω^ω) do not imply each other; together they do not give IΣ⁰₂ (Simpson, arXiv 1508.02655 [source]). ACA₀ implies all of them.

## 4. Upper bounds [hand]

**Row 2.**
- *β + ξ.* A preimage under S that is different from the point is a shorter list (`plus_back`). Partial sums are not longer. So the closure of a finite set is found by a primitive recursive search along the length, for every linear order X.
- *ω·ξ over ω + Y.* A preimage lowers each finite exponent by 1 and keeps those in Y. The search ends after as many steps as the largest finite exponent says.
- *The two maps are special here.* For an arbitrary increasing map H of a well-order X, "e is a value" need not be computable, and "each finite set has a finite closed superset" is equivalent to BΣ⁰₂. Take n blocks; block t contains the numbers of colour t, larger ones first, followed by a copy of ω, and H moves each element of a block to the next. The closed superset of the n first elements of the copies of ω contains all numbers.

**Rows 1, 3, 4.** For given lists, inductions along their length with primitive recursive statements; Σ⁰₁-induction is enough. In row 4 the map on exponents is read off from g(ω^e) = ω^(h e).

**Row 5.**
- *Without S*: the least copy has the first m elements of X as exponents. A well-order with m elements has first m elements, in RCA₀, also for nonstandard m (`first_tuple` in `RoadWeakBaseClosFirst`).
- *ω·ξ*: the finite exponents are forced to be 0, …, c − 1 (`mul_fixed`; an induction on numbers), the others are the first elements of Y.
- *β + ξ*: each exponent of the least copy is the i-th element of X, or the i-th element above some term b_t of β, or b_t (`grd_least`). For each t < n the first m elements above b_t exist. "s lists the first m elements above b_t" is Π⁰₁, so BΣ⁰₂ gives all n lists at once. The greedy choice is then a primitive recursion. If n is a fixed standard number, no collection is needed.

**Row 6.** *Without S* the names of the exponents are 0, 1, 2, …, and comparison is one primitive recursive program for all X. For occurrence below a name a = a₁ ≥ …: either infinitely many elements lie below a₁, and all patterns occur, or finitely many, and there is a finite table. For ω·ξ the same with Y. *β + ξ*: one needs to know which gaps between the b_t are finite and how large those are. The set of finite gaps is a bounded Σ⁰₂ set, which exists by IΣ⁰₂ [recalled: bounded Σ⁰₂ comprehension is equivalent to IΣ⁰₂]; their sizes are then bounded by BΣ⁰₂. With this table the comparison is primitive recursive (in Lean the table is the map Q of `ph`).

**Row 7.** "s is the least copy of P" is arithmetical.

**Row 8.** *For `clos` only*: along a descending sequence of copies each exponent is constant from some stage on; BΣ⁰₂ gives a common stage. In ω^X this is wrong, since a later exponent may go up when an earlier one goes down; there one needs an induction along the exponents for a Σ⁰₂ statement, IΣ⁰₂ (corrected 24 December: `../hand-remarks/NOTE.md`, section 2.3).

**Rows 10, 11.** Take the least copies of the patterns in the given set of types.
- Their points are names with exponents in ω + ω: 0, 1, … and, for ω·ξ, the first elements of Y as a second copy of ω. So they are m-tuples of names below ω^(ω·2).
- It is enough that there is no infinite sequence of such tuples in which no term is ≤ a later one; a search then gives the finite list.
- *Reification.* The tuples not above any earlier one are covered by finitely many disjoint boxes, products of intervals of type ω^e. When a new tuple lies in a box, its box is cut into smaller ones, each with an exponent lowered in at least one coordinate. Give a box the natural sum of its exponents as exponent, and add up. This is a computable descending sequence below ω^(ω·2m + 1).
- For fixed m this order is a finite product of copies of ω^ω and one ω. Products of two well-orders are well-orders in RCA₀ (survey, Theorem 17 [source]), so WO(ω^ω) is enough.
- For all m together it is WO(ω^(ω·m)) for every m, and this is WO(ω^(ω²)), since a descending sequence begins below some ω^(ω·m).
- For β + ξ the exponents have the form b_t + i, so the names lie below ω^(ω·(n+1)). The table of row 6 is needed to compute them.

## 5. Lower bounds [hand, constructions in Lean]

**Row 5, β + ξ ⇒ BΣ⁰₂.** Let c colour ℕ with n colours, n possibly nonstandard, and suppose each colour is used only finitely often.
- `Gap c` is a sum of n blocks. Block t is: a first element b_t; the numbers of colour t, larger ones first; a last element d_t. RCA₀ proves that it is a well-order: in a descending sequence the number of the block is constant from some stage on, and then the numbers of one colour would be unbounded. (`gap_wf` is the same fact in Lean.)
- Let β = ω^(b_(n−1)) + … + ω^(b_0). There is one pattern, computed from n alone, that shows 0, β, all ω^(b_t), and one more point ω^(e_t) with b_t < e_t < b_(t+1) for each t (`succ_shown`, `add_type`). It has a copy: e_t = d_t.
- In the least copy e_t is the immediate successor of b_t. A copy is a finite sequence, so all n successors exist together.
- The successor of b_t is the largest number of colour t, or d_t if there is none. So the finitely many e_t bound all numbers, a contradiction (`gap_none`).
- So every colouring with finitely many colours has a colour that is used infinitely often. This is equivalent to BΣ⁰₂ (Hirst 1987; quoted in several papers, the thesis itself not opened).

**Row 6, β + ξ ⇒ IΣ⁰₂.** It is enough to find the least t < n with φ(t), for φ in Π⁰₂, if there is one.
- There are sets G_t of numbers, uniformly in t, such that G_t is infinite iff φ(t).
- Let X be the sum G_0, b_0, G_1, b_1, …, G_(n−1), b_(n−1), and β as above. X is a well-order in RCA₀. If φ(t) holds for some t, there are infinitely many elements below b_(n−1), and we may assume n ≥ 2.
- One pattern shows as its last point ω^e, e the k-th element of X (`chain_shown`). As long as e < b_(n−1) all its points are below β, and it says nothing about S. Another pattern shows ω^(b_t) (`term_shown`). Comparing the two tells whether at least k elements lie below b_t.
- Both patterns have least copies in RCA₀, so F is asked only where it must be right.
- So from the comparing function F the set {t < n : infinitely many elements lie below b_t} is Π⁰₁ in F, and it exists by bounded Σ⁰₁ comprehension. Its least element is the least t with φ(t).
- *Occurrence*: "k exponents strictly between b_(t−1) and b_t" occurs iff the gap has k elements. The same argument.
  **This is not complete as it stands** (added 24 December, `nam-occurrence`): F must be asked about the datum of that pattern also when the gap has fewer than k elements, and then no tuple exists from which to read it. The datum has to be computed over a larger well-order with the same β, in which every gap is infinite. Complete proof, in Lean for every model of RCA₀: `../nam-occurrence/NOTE.md`, `occ_iff`.

**Row 7.** Without S: the least copy of a chain of m steps shows the first m elements of X; with X = `Rng f` this gives the range of f. For ω·ξ take Y = `Rng f` and fixed points. For β + ξ: β = ω^b with b above `Rng f` (points below β), or with b below `Rng f` (points above). So knowing the first ω elements of X does not help here, unlike for `clos`: one needs the first elements above each b.

**Row 8.** With `Blk c` as in `closed-strength`: the tuples "last number of colour i before k" are exponents of copies of one chain and descend at each step (`pgt_desc`). For ω·ξ put them into Y. If Y is empty there is at most one copy (`mul_rigid`).
- For `mrp` itself, whose first point is free, the pattern with one point has all names as copies, so there the statement is equivalent to ACA₀. That comes from the free first point.

**Row 9.** Girard, Hirst (survey, Theorem 31 [source]). S plays no part.

**Row 10.** *ω·ξ, m = 1.* Below ω^ω each point has a type of its own, since each pattern has at most one copy there. So **every set of points below ω^ω is a property of types** (`mul_types`), and the theorem gives finitely many members below all members (`mul_finite`). For a descending sequence below ω^ω, whose members may be assumed to form a set, this is a contradiction.
- *Without S.* The types only say which exponents are equal or larger. A descending sequence in ω^ω lies below some ω^n. Raise all coefficients of ω^0, …, ω^(n−1) by 1: the order stays, and all exponents below n occur, so each name is the least one of its type. For β + ξ use points below β.
- **Now in Lean** for the columns without S and ω·ξ, in every model of RCA₀, for sets of types (added 24 December): `../restriction-models/NOTE.md`, `res_iff`, `resM_iff`. The steps on minimal tuples and on one list for all worlds, not stated in section 4, are proved there.

**Row 11.** For ω·ξ, m-tuples of points below ω^ω are again all of different types (`mul_types` for any m). A sequence of tuples that descends lexicographically has no term ≤ a later one. The lexicographic order of the m-tuples below ω^ω is ω^(ω·m). Without S use m + 1 points; the last one, ω^N + … + ω^0, makes all exponents occur. For β + ξ, BΣ⁰₂ comes from row 5, applied to the property "has the given type".
- **Precision** (added 24 December, `../restriction-models/NOTE.md`): in the argument without S the N has to depend on the term of the sequence, since the first term bounds the exponents only at its first place. The argument then holds.
- **Now in Lean** without S and for ω·ξ, for all m of the model (added 24 December): `../restriction-all/NOTE.md`, `rea_iff`, `reaM_iff`. **For β + ξ the gap is closed by hand**: equivalent to BΣ⁰₂ + WO(ω^(ω²)). The table of row 6, and with it IΣ⁰₂, is not needed for the upper bound; the upper bound of row 10 becomes the same.
- **β + ξ is now in Lean, too** (added 24 December): `../restriction-beta/NOTE.md`, `reb_iff`: BΣ⁰₂ + WO(ω^(ω²)) for all β and all m. For row 10, in Lean, too: `../restriction-fixed/NOTE.md`, `rebM_iff`, `rebM_one`: the same for each m ≥ 2, WO(ω^ω) for m = 1; and `rebF_iff`: WO(ω^ω) for each standard m ≥ 1 and β with at most a standard number n of terms.

## 6. Lean

| Theorem | Content |
|---|---|
| `plus_strict`, `plus_pw`, `plus_back` | β + ξ on names over any linear order; preimages are shorter |
| `shift_ini`, `rng_shift` | from 1 + e on X to the first elements of X, and to the range of f |
| `gap_wf`, `gap_none` | the order `Gap c`; no family of immediate successors |
| `add_type` | for β + ξ a copy depends only on the order of its exponents among each other and with those of β, also when β changes |
| `succ_shown`, `chain_shown`, `term_shown` | the patterns of rows 5 and 6 |
| `mul_types`, `mul_finite` | the sets of rows 10 and 11 |

`gap_none` holds for every colouring, since in the real world some colour is infinite and `Gap c` is then no well-order. The number n is standard in Lean. That the patterns are computed from n, k and t is [hand].

## 7. Comparison

- **ω·ξ adds nothing.** Every column entry is the one without S. The only cost is that the map exists at all.
- **β + ξ adds BΣ⁰₂ and IΣ⁰₂ in rows 5 and 6**, for all β together. This is the only place where a named map changes the strength of a theorem of the level. The cause is not addition, but that β gives n marked points in X, and the level then asks for "the next element after each of them" and "how many elements lie between them". Any level with n constants from X in its worlds would show the same [hand]. `clos` has sums, which is more than β + ξ as an operation, but no constants from X.
- **Restriction** (rows 10, 11) is the strongest statement about finite data. Its strength does not come from S either. For `mrp` the older theorem `min_parts` has none of it, because there only finitely many properties of m points are allowed.
- No theorem of the level reaches ACA₀. ACA₀ is reached only by one function to all least copies, by the well-order of all names, and by the existence of ω·ξ on arbitrary X.

**Is the item "strength bounds from both sides" settled for `rep S`?** By hand: yes for ω·ξ; for β + ξ yes except for rows 10 and 11, where there is a gap. In the sense of the audit remark on `clos`: for the rows with RCA₀ there is only an upper bound. Formal proofs in RCA₀ are missing.

## 8. What the tools `RoadWeakBaseClos*` could do (not started; agent B works there)

| Statement | Tools there | Missing |
|---|---|---|
| row 1, the order of names | `pw_lin`, `lexL` | `plus` as a function in the model |
| ω·ξ exists on all names ⇔ ACA₀ | `ca_iff_first`, `ca_iff_ranges`, `rec_fun`, `mk_wo`, `mk_read` | short; the best first target |
| row 5 without S, and for ω·ξ | `first_tuple`, `exists_seq` | patterns and copies by exponents |
| row 7 | `ca_iff_first` | the same |
| row 5, β + ξ ⇔ BΣ⁰₂ | `WO.min`, `exists_seq` | BΣ⁰₂ as a statement in the model, the order `Gap`, pigeonhole ⇔ BΣ⁰₂ |
| row 6 ⇔ IΣ⁰₂ | little | IΣ⁰₂ and bounded Σ⁰₂ comprehension in the model |
| rows 10, 11 | names over ℕ as `Pw`, `lexL` | the lower bound for ω·ξ is short; the upper bound needs natural sums |

## 9. Checks

Official build: EXIT 0, 4087 jobs, no warning in the two modules. 35 declarations, only propext, Classical.choice, Quot.sound; 16 theorems printed (`scratch/AxNst.lean`, `.log`). `leanchecker` exit 0 for both. No `sorry`, no `native_decide`.
Hypotheses that need a look: `Gap c` is a well-order only if every colour is finite, which is false in the real world (that is the point of the argument); `b` strictly increasing is met by every finite increasing tuple; `H` in `shift_ini` exists for X = ω. No large cardinal is used.

Sources read: J. Hirst, *A survey of the reverse mathematics of ordinal arithmetic*, Theorems 1, 17, 31, 37 (hirstjl.github.io/bib/pdf/survey.pdf); S. Simpson, *Comparing WO(ω^ω) with Σ⁰₂ induction*, arXiv 1508.02655. Not opened: Hirst's thesis; Simpson, *Ordinal numbers and the Hilbert basis theorem*.

## 10. Suggested texts

**ROADMAP.md, row `rep S`, add at the end of the third column:**

> Strength over RCA₀ [hand, constructions in Lean, no second reader, N:named-strength]: ω·ξ adds none; for β + ξ, all β together, "each pattern with a copy has a least one" is equivalent to BΣ⁰₂ and one comparing function to IΣ⁰₂; for β with a fixed number of terms RCA₀ is enough.

**ROADMAP-DETAILS.md:**

> **Strength of the level with one named map (`rep S`)** [hand; constructions in Lean, `RoadCrossRootMainBenchNst{Map,Copy}`; no second reader; `lanes/main/agents-2026-12-23/named-strength/NOTE.md`]. Worlds are ω^X as lists over a countable well-order X. ξ ↦ β + ξ is computable from X and the name β; ξ ↦ ω·ξ needs the function 1 + e on X, and that it exists for every infinite well-order X is equivalent to ACA₀ (`shift_ini`, `rng_shift`); so its worlds are taken over ω + Y. Then finite closed supersets, representation, isomorphism and recovery are provable in RCA₀ for both maps, for linear orders X. For ω·ξ, as without S, so are least copies for each pattern, comparison and occurrence by one function. For β + ξ, with all β allowed, least copies for each pattern are equivalent to BΣ⁰₂ (a copy shows the next element after each of the n exponents of β; `succ_shown`, `gap_none`), and one function for comparison, or for occurrence, to IΣ⁰₂ (`chain_shown`, `term_shown`); the reason is the nonstandard number of terms of β, and for a fixed standard number RCA₀ is enough. As for `clos`: one function to all least copies is equivalent to ACA₀, minimal elements of sets of copies to BΣ⁰₂, the well-ordering of ω^X to ACA₀. The restriction theorem `closed_parts` is stronger than RCA₀ already without S: for a fixed number m of points it is equivalent to WO(ω^ω) (for ω·ξ every set of points below ω^ω is a property of types, `mul_types`, `mul_finite`), for all m to WO(ω^(ω²)); for β + ξ and all m there is a gap between BΣ⁰₂ and IΣ⁰₂, each with WO(ω^(ω²)). Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; proofs inside RCA₀.

**Correction for `named-rep`:** its text says of the restriction theorem only "no bound and no program"; add "it is not provable in RCA₀, already for m = 1 [hand]".

## 11. Next target

A second reader for rows 5, 6 and 10, since they contradict the expectation. Then "ω·ξ exists on all names ⇔ ACA₀" in every model of RCA₀, for agent B or after agent B.
