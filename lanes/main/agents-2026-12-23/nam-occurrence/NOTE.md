# nam-occurrence: which patterns occur, for the maps ξ ↦ β + ξ, in every model of RCA₀

Task: the part of "Strength of the level with one named map (`rep S`)" that was only on paper: closed supersets, and one function for occurrence. Six modules `lean/LogicUnity/CrossRepo/RoadWeakBaseOcc{Cls,Dat,Low,Up,Sen,Cmp}.lean`. The paper argument (`named-strength/NOTE.md`, row 6) is right, also when β has a nonstandard number of terms; one step in it is not stated there (below).

## Weak or missing

1. **The definitions and the proofs have the same author, and nobody else has read them.** Read first: `FctB`, `DatB`, `OccB` (Dat), `OccF` (Low), `LeaP`, `CmpP` (Cmp), and the formulas `occBX`, `supBX` (Sen), `cmpPX` (Cmp). The notions below them (`ClosedB`, `CopB`, `LeastB`, `ISig2`) are those of `RoadWeakBaseNam*`.
2. **A datum is a table of facts about places; no list of axioms says which numbers are data.** A number that is the datum of no tuple at all counts as "does not occur", like a consistent datum that has no copy over this well-order. So the deciding set answers both questions at once. The lower bound does not use this: it asks only about data that occur over a larger well-order with the same β.
3. The equivalence is about all well-orders and all β together. Not formalized: that RCA₀ is enough for β with a fixed standard number of terms; the columns without S and with ω·ξ.
4. The relations are the arithmetical ones. Whether they agree with the definitions by moving maps is known on ℕ only (`closedB_true`, `copB_true`, here `datB_true`).
5. The derivations in RCA₀ exist by the completeness theorem; none is written down.
6. Rows 10 and 11 (restriction theorem) were not part of the task and remain only read.

## How a pattern is coded as abstract data

A datum is one number P = (m, s): m is the number of places, s the increasing list of the codes of **all** true facts about the tuple y = (y₀ < … < y_(m−1)). The facts, with p, p′, q, q′ < m:

| Code | Fact |
|---|---|
| (0, p) | y_p = 0 |
| (1, ((p, p′), (q, q′))), with p ≤ p′, q ≤ q′ | the step from y_p to y_p′ is not harder than the one from y_q to y_q′ (`EasR`) |
| (2, (p, q)), with p < q | y_q = y_p + ω^e for some e (`TigR`) |
| (3, (p, q)) | y_q = β + y_p |
| (4, q) | y_q is a value of β + ξ |

No name, no exponent and not β itself appears in P. `DatB D L B P y` says that P is the datum of y, `OccB D L B P` that some closed y over (D, L) has the datum P.

- Every tuple of names has exactly one datum (`datB_ex`, `datB_uniq`), as a number of the model.
- **`occ_copy`**: if y is closed and has the datum P, then "c is closed and has the datum P" is the same as "c is a copy of y" (`CopB`). So P occurs iff some closed tuple has it (this is the definition), and the tuples that have it are one class of copies.
- `dat_abs`: the datum of a tuple does not change when the order is enlarged. `datB_true`: on ℕ two closed tuples have the same datum iff they have the same number of members and `IsoS (β + ·)` holds for their sets of values.
- That the statement is not true for an empty reason: `closed_sup` gives closed tuples through any finite list of names, so there are data that occur; and the lower bound proof uses data that do not occur over the given order.

## Theorems

All for every model of RCA₀, nonstandard numbers included.

| Theorem | Content |
|---|---|
| **`closed_sup`** (Cls) | (D, L) a linear order, β any name: each finite list of names lies in a closed tuple |
| **`least_sup`** (Cls) | there is a least one, contained in every closed tuple that contains the list |
| `occ_two`, `occ_ren` (Low) | a closed tuple with β and s and no other exponents; replacing s by s′ in the same gaps of β gives a copy |
| `few_exp`, `mem_len` (Up) | a closed tuple with m members has at most m exponents, and its members have fewer than m terms |
| `emb_ex` (Up) | with the table of finite gaps, every closed tuple with m members has a copy with exponents in a finite set that depends only on m |
| **`occ_iff`** (Up) | for each well-order and each β one set F with P ∈ F iff P occurs: **iff IΣ⁰₂** |
| `occ_iff_cmp` (Up) | this is equivalent to `CmpB` |
| **`occB_prv`**, `occB_prv_is2`, `is2_prv_occB` (Sen) | the same as one sentence derivable in RCA₀, and with the induction scheme |
| **`supB_prv`** (Sen) | RCA₀ derives the sentence "each finite list of names has a least closed superset" |
| **`cmpP_iff`**, `cmpP_prv` (Cmp) | one set that says for all data P, Q and places p, q whether P and Q have least copies c, c′ with c_p ≤ c′_q: iff IΣ⁰₂; also as a derivable sentence |

## The proof, and the step that the paper does not state

*Lower bound.* β = ω^(b_x) + … + ω^(b_0), and between b_(t−1) and b_t lie the stages at which an approximation to ∃y ∀z R(t, y, z) gets worse. The gap is infinite iff the formula fails for t. "k exponents in gap t" occurs iff the gap has k elements. The paper stops here. **But F must be asked about a number P, and P must be computed from t and k also when the gap has fewer than k elements; then there is no tuple from which to read P.** The number x of terms is nonstandard, so P cannot be written down by cases either.
The solution: a larger well-order X′ in which every gap t contains all stages. β is the same name, and over X′ there is always a tuple with k exponents in gap t. Its datum is a fact about places only, so it can be asked over X (`dat_abs`). If it occurs over X, its copy has k different stages in gap t (β goes to itself, since it is the value at 0). So the formula holds for t iff there are k, a tuple over X′ and its datum P with P ∉ F, and this is Σ⁰₁ in F; Σ⁰₁ induction up to x finishes.

*Upper bound.* IΣ⁰₂ gives the list of the finite gaps of β and one bound for their elements (`sbd`). If P with m places occurs, it occurs with exponents of β, elements of finite gaps, and the first m listed elements of each infinite gap. So "P does not occur" is Σ⁰₁: a sufficient list, a bound for the tuples over it, and no tuple below the bound. BΣ⁰₂ is not used separately.

## Checks

- Official builds of the six modules: exit 0 (`scratch/build.log`, `build2.log`, `build3.log`). 1171 lines, no `sorry`, no `native_decide`, no new axiom.
- Axioms of the 13 main theorems: `propext`, `Classical.choice`, `Quot.sound` (`scratch/Ax.lean`).
- Kernel replay with `leanchecker`: six modules, exit 0 (`scratch/replay.log`, `replay2.log`).

## Suggested text

**ROADMAP-DETAILS.md**, paragraph "Strength of the level with one named map (`rep S`)".

Old:
> For least copies this is no restriction, since a tuple and a copy of it have the same copies (`copB_class`, `leastB_class`); for one comparing set with patterns as abstract data one also has to decide which patterns occur, and that step is [hand]. Only read: one function for occurrence, the restriction theorem. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; in Lean, that finite sets of names have finite closed supersets for β + ξ in every model; the exact strength of the restriction theorem for β + ξ and all m.

New:
> For least copies this is no restriction, since a tuple and a copy of it have the same copies (`copB_class`, `leastB_class`). Patterns as abstract data are lists of facts about places (`DatB`); the closed tuples with one datum are one class of copies (`occ_copy`), on ℕ one isomorphism type of `rep S` (`datB_true`). For each well-order and each β one set that decides which data occur, iff IΣ⁰₂ (`occ_iff`), and the same for one set that compares the least copies of all data (`cmpP_iff`); both are sentences derivable in RCA₀ (`occB_prv`, `cmpP_prv`). In every model of RCA₀, over every linear order, each finite list of names has a least closed superset for β + ξ (`least_sup`, `supB_prv`) [Lean, `RoadWeakBaseOcc*`, not audited, `lanes/main/agents-2026-12-23/nam-occurrence/NOTE.md`]. Only read: the restriction theorem. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀; the exact strength of the restriction theorem for β + ξ and all m.

In the same paragraph, old: "three equivalences are proved in Lean in every model of RCA₀, nonstandard numbers included, `RoadWeakBaseNam*`"; new: "five equivalences are proved in Lean in every model of RCA₀, nonstandard numbers included, `RoadWeakBaseNam*`, `RoadWeakBaseOcc*`".

**ROADMAP.md**, row `rep S`, part "Strength over RCA₀".

Old:
> and "for each well-order and each β one set compares all least copies" to IΣ⁰₂ [Lean: each equivalence is a sentence derivable in RCA₀, `mul_prv`, `lea_prv`, `cmp_prv`; definitions of the notions: second reader N:sentences-2; the sentences: second reader N:audit-sentences-2]

New:
> and "for each well-order and each β one set compares all least copies" to IΣ⁰₂ [Lean: each equivalence is a sentence derivable in RCA₀, `mul_prv`, `lea_prv`, `cmp_prv`; definitions of the notions: second reader N:sentences-2; the sentences: second reader N:audit-sentences-2]; so is "one set decides which patterns, given as abstract data, occur" (`occB_prv`), and RCA₀ derives that finite sets have finite closed supersets (`supB_prv`) [Lean, not audited, N:nam-occurrence]
