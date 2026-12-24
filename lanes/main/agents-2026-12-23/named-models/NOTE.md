# named-models: the strength of the level with one named map, in all models of RCA₀

Second reading of `named-strength/NOTE.md` (rows 5, 6, 10, and the remark on ω·ξ), with proofs in Lean where possible. Eight modules `lean/LogicUnity/CrossRepo/RoadWeakBaseNam*.lean`, 2777 lines. No hand proof was found to be wrong.

## Weak or missing

1. **The proofs and the definitions have the same author, and nobody else has read them.** Read first: `ClosedB`, `CopB` (Rel), `LeastB`, `LeaB` (Low), `MulF` (Mul), `CmpB`, `ISig2` (Cmp). On ℕ, closed tuples, copies and ω·ξ are proved to be the ones of `rep S` (module Std). In nonstandard models there is nothing to compare them with.
2. **Not sentences yet.** The results are about all structures `Model` with `RCA0`. `WeakBase.Syn.rca_prv` turns such a result into derivability from RCA₀ only after the statement has been written as a formula. That is not done for `LeaB`, `CmpB` and the statement on ω·ξ.
3. **Row 6 is confirmed in Lean only for comparison.** That one function decides *occurrence* iff IΣ⁰₂ is only read.
4. **Rows 10 and 11 are only read.** In row 11 one step is missing in the hand proof; it is easy (below). For β + ξ the exact strength of row 11 stays open between two bounds, as the hand note says.
5. Easier, Tight and the stops are used in their arithmetical form. That this is the form by moving maps is known on ℕ (`eas_true`, `tig_true`, `stop_true`), not in the models.
6. A pattern is given by a closed tuple of the same world, so "each pattern with a copy has a least one" reads: every closed tuple has a least copy. A pattern as abstract data, and occurrence in another world, do not appear.
7. The equivalences speak about all well-orders and all β together. Not formalized: that RCA₀ is enough for β with a fixed standard number of terms; the columns without S and with ω·ξ for least copies and comparison.
8. Rows 1–4 and 7–9 were not part of the task and were not checked.

## Definitions (exact form in the modules)

(D, L) is a linear order of the model, `Pw D L` the names of ω^D: sequences of elements of D that do not increase, with length possibly nonstandard. `LexS L` is their order, `AddR L a b c` says a + b = c. B is a name, the β of S = β + ξ.

| Name | Meaning |
|---|---|
| `EasR x x' y y'` | x + d = x', y + e = y', not e < d |
| `TigR x y` | y = x + ω^e for some e |
| `StopR x y z` | z is x plus the first term of y − x |
| `ValR B y` | y = B + z for some z |
| `ClosedB B y` | y is an increasing tuple of names that contains 0, the stops of its members, and with B + z also z |
| `CopB B y c` | c is an increasing tuple of the same length; at the same places: 0, Easier, Tight, the pairs (x, B + x), and which members are values of S |
| `LeastB B y c` | c is a copy of y, and no copy is smaller at any place |
| `LeaB` | for all well-orders (D, L), all B and all closed y there is c with `LeastB B y c` |
| `CmpB` | for all well-orders (D, L) and all B one set F of the model decides, for closed y, y' with least copies c, c' and places p, q, whether c_p < c'_q |
| `ISig2` | induction for formulas ∃y ∀z R, R bounded with sets of the model as parameters |
| `MulF f` | f maps names to names, respects sums, is increasing, and its values are exactly the names in which no exponent is the first element of D |

`BSig2`, `BPi1`, `SigmaCA` (= ACA₀) are those of `clos-models` and `clos-models-2`.

## Theorems

| Module | Lines | Content |
|---|---|---|
| `NamRel` | 402 | definitions; `val_iff` (y is a value of S iff not y < β); **`copB_iff`**: c is a copy of the closed tuple y iff lengths, order of all exponents, S-pairs and places below β are the same |
| `NamLow` | 302 | **`bnd_of_lea`**: `LeaB` → BΠ⁰₁ |
| `NamLea` | 154 | `lea_of_bnd`; **`lea_iff : LeaB 𝔐 ↔ BSig2 𝔐`** |
| `NamMul` | 355 | `first_of_mul`, `mul_of_ca`; **`ca_iff_mul`**: ACA₀ iff for every well-order with increasing tuples of every length a function with `MulF` exists |
| `NamCmp` | 467 | **`isig_of_cmp`**: `CmpB` → IΣ⁰₂ |
| `NamSbd` | 155 | from IΣ⁰₂: `sbd` (bounded Σ⁰₂ comprehension, with one bound for the witnesses), `bnd_of_isig` (BΣ⁰₂) |
| `NamTab` | 506 | `cmp_of_isig`; **`cmp_iff : CmpB 𝔐 ↔ ISig2 𝔐`** |
| `NamStd` | 436 | `copB_closed` (all models: a copy of a closed tuple is closed). On ℕ: `rk_ex` (each well-order has a rank function), `ev_lt`, `ev_add`, `ev_onto` (names are the ordinals below ω^κ), **`closedB_true`** (closed = `ClS (β + ·)`), **`copB_true`** (copy = `IsoS (β + ·)`, for closed tuples of the same length), **`mul_true`** (a function with `MulF` is ξ ↦ ω·ξ) |

**Why BΣ⁰₂ is needed for least copies.** For each i < a let some y never be refuted in R(i, y, ·). The well-order has 2a blocks: block 2i is one point b_i, block 2i + 1 lists the stages, larger approximations of the i-th number first. β is the sum of the ω^(b_i). One closed tuple contains 0, the partial sums of β, all ω^(b_i), and for each i one ω^e with e in block 2i + 1. In every copy β stays, so the b_i stay, and e stays between its neighbours. In the least copy e is the first element of its block, for all i at once, and this shows the final approximation. The least copy is one number, so it gives one bound.

**Why IΣ⁰₂ is needed for comparison.** Block 2t lists the stages at which the approximation to "∃y ∀z R(t, y, z)" gets worse; it is infinite iff the statement fails for t. Block 2t + 1 is one point b_t, and β is the sum of the ω^(b_t). The least copy of a chain of k + 1 steps below β shows the element number k of the order, and the ω^(b_t) are fixed in every copy of one closed tuple. So the comparing set decides whether the element number k lies below b_t. "Infinitely many elements lie below b_t" is then Π⁰₁ in this set, so there is a least such t, and it is the least t for which the statement fails.

**Why IΣ⁰₂ is enough.** It gives the finite list of the gaps of β with finitely many elements, and one bound for these elements. With this table a bounded search finds a copy that is least in a finite part of the order; it is compared like the least copy itself.

## Verdict for each row

| Row of `named-strength/NOTE.md` | Verdict |
|---|---|
| 5: β + ξ, all β, least copies ⇔ BΣ⁰₂ | **confirmed in Lean**, both directions, in every model, for the level itself (no smaller statement was needed) |
| ω·ξ on all names over every infinite well-order ⇔ ACA₀ | **confirmed in Lean**, both directions, in every model |
| 6, comparison by one function ⇔ IΣ⁰₂ | **confirmed in Lean**, both directions, in every model; patterns given by closed tuples |
| 6, occurrence by one function ⇔ IΣ⁰₂ | confirmed by reading |
| 10: restriction theorem, fixed m | confirmed by reading: without S and for ω·ξ equivalent to WO(ω^ω); for β + ξ at least WO(ω^ω) and at most the bound of row 11 |
| 11: restriction theorem, all m | bounds confirmed by reading; the exact strength for β + ξ is open |
| 1–4, 7–9 | not examined |

**Remarks from the reading.**

- Row 11: from finitely many copies that lie below all copies one still has to get one least copy. The pointwise minimum is a copy, by the argument of `least_cop`; RCA₀ is enough. This step is not written in the hand note.
- Row 10, upper bound: a tuple x splits the part of a box that is not ≥ x into finitely many disjoint boxes, by the first coordinate that is smaller; the exponents drop, and the sum of the ω-powers descends. For fixed standard m this needs only WO(ω^ω).
- Row 10, lower bound for ω·ξ: each type has at most one copy, so every set of points below ω^ω is a property of types. For β + ξ take β = ω^b with infinitely many elements below b, and points below β.
- Rows 5 and 6: a mixture of two copies need not be a copy, because of the condition "below β". This does no harm, since the least copy lies below a copy.

## Checks

Official build of the eight modules: exit 0 (`scratch/build-summary.log`). `scratch/Ax.lean`: 266 declarations, no axiom other than propext, Classical.choice, Quot.sound. Kernel replay (leanchecker): 8 modules exit 0 (`scratch/kernel.log`). No `sorry`.

## Suggested text

**ROADMAP.md**, row `rep S`. Replace

> Strength over RCA₀ [hand, constructions in Lean, no second reader, N:named-strength]: ω·ξ adds none; for β + ξ, all β together, "each pattern with a copy has a least one" is equivalent to BΣ⁰₂ and one comparing function to IΣ⁰₂;

by

> Strength over RCA₀ [N:named-strength, N:named-models]: ω·ξ adds none [hand]; for β + ξ, all β together, "each pattern with a copy has a least one" is equivalent to BΣ⁰₂ and one comparing function to IΣ⁰₂ [Lean, in every model, `lea_iff`, `cmp_iff`; definitions not audited];

**ROADMAP-DETAILS.md**, paragraph "Strength of the level with one named map (`rep S`)". Three replacements.

> [hand; constructions in Lean, `RoadCrossRootMainBenchNst{Map,Copy}`; no second reader; `lanes/main/agents-2026-12-23/named-strength/NOTE.md`]

by

> [hand, with constructions in Lean, `RoadCrossRootMainBenchNst{Map,Copy}`, `lanes/main/agents-2026-12-23/named-strength/NOTE.md`; three equivalences are proved in Lean in every model of RCA₀, nonstandard numbers included, `RoadWeakBaseNam*`, and the restriction theorem has been read by a second reader, `lanes/main/agents-2026-12-23/named-models/NOTE.md`; the definitions in these modules are not audited]

> is equivalent to ACA₀ (`shift_ini`, `rng_shift`)

by

> is equivalent to ACA₀ (`shift_ini`, `rng_shift`; in every model: `ca_iff_mul`)

> Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; proofs inside RCA₀.

by

> In every model of RCA₀: least copies for β + ξ, all β, iff BΣ⁰₂ (`lea_iff`); one set that compares all least copies iff IΣ⁰₂ (`cmp_iff`). There a pattern is given by a closed tuple; on ℕ closed tuples and copies are those of `rep S` (`closedB_true`, `copB_true`). Only read: one function for occurrence, the restriction theorem. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; these statements as sentences, which would give derivability by `Syn.rca_prv`; the exact strength of the restriction theorem for β + ξ and all m.

**`lanes/main/stage-3/EXPOSITION.md`**, section on the calculi, "Strength" (not changed by me). Replace

> For `rep S` there is an analysis over RCA₀, only partly in Lean so far *(hand)*: ω·ξ adds nothing if the worlds are given so that the map exists on the names, and β + ξ adds only induction and collection for numbers.

by

> For `rep S` there is an analysis over RCA₀. ω·ξ adds nothing if the worlds are given so that the map exists on the names *(hand)*; that it exists on the names over every infinite well-order is equivalent to ACA₀ [`WeakBase.ca_iff_mul`†]. For β + ξ, all β together, least copies are equivalent to BΣ⁰₂ and one comparing function to IΣ⁰₂ [`WeakBase.lea_iff`†, `WeakBase.cmp_iff`†], in every model of RCA₀.

The name check of the page then needs `RoadWeakBaseNamTab` and `RoadWeakBaseNamMul` in `MORE`.

## Possible next steps

1. A second reader for the seven definitions above.
2. `LeaB`, `CmpB`, `ISig2` and the statement on ω·ξ as formulas; then `rca_prv` gives derivability.
3. Occurrence by one function ⇔ IΣ⁰₂ in Lean; the tools of `NamCmp` and `NamTab` should be enough.
