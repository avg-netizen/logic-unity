# row-limit-sandbox: the outside theorem on Π¹ₙ-CA₀ joined to our library, n by n

Lane D, 25 December 2026, Claude Opus 5.6. Grades: [Lean] in our library; [sandbox] in Lean, in the file `outside/RowCores.lean`, which needs two outside projects and our library compiled together (on the T14, without network), not part of our library; [outside] a theorem of others inside such a file, its proof not read by us; [reading] a comparison of definitions; [hand].

Rows 33 and 35 to 39 were not touched. No safeguard stop.

## 1. Results

`theory n`, `pto n` are defined in hzyhhzy's project (section 3). All theorems of `RowCores.lean` (namespace `QiOutside`) have no hypotheses beyond those named, and the axioms propext, Classical.choice, Quot.sound.

| | Statement | Name |
|---|---|---|
| 1 | `pto n` is the order type of our standard matrices with at most n+1 rows (`Strength.MatLt (n+1)`, plain definition), every n ≥ 0 | `pto_matrices` |
| 2 | For n ≥ 1, `pto n` ≤ the order type of the core of Rₙ⁺ (`OrderThree.Core n true`, plain definition) | `pto_le_core` |
| 3 | `pto n` ≤ κ_{n+1}, the pure patterns of order n+1, every n ≥ 0 | `pto_le_value` |
| 4 | `pto 2` ≤ the supremum over k of the order types of C_k^∞, for any generations | `pto_two_le_sup` |
| 5 | **Π¹₂-CA₀ does not derive that all orders C_k^∞ are well-founded** (section 2) | `not_derivable`, `main_generated` |
| 6 | A computable linear order on a computable set of numbers, given by any arithmetical formula, that `theory n` proves well-founded has type < `pto n` | `order_lt_pto` |
| 7 | For n ≥ 1: a decidable, arithmetical linear order on ℕ that is longer than the core of Rₙ⁺ is not proved well-founded by `theory n` | `not_derivable_long` |

So step C of the main result on order 2 with addition, |Π¹₂-CA₀| ≤ three-row matrices, is no longer a citation put beside our Lean: Lean checks it from end to end, for our matrices and our core. It is still hzyhhzy's theorem, on top of Goucher's project. What is ours is the joining, 5 to 7, and the steps A and B1 of our library.

What remains by hand in the main result is only step B3, Core(R₂⁺) ≤ |Π¹₂-CA₀| (section 6 of `../additive-text/TEXT.md`).

## 2. The sentence W

R(k, x, y) is any coding of the orders C_k^∞ (with ≤) by numbers, computable and uniform in k. This is `Codes R`, the body of the statement `CoreTwo.Recursive` of our library; `CoreTwo.Rk` is one. Let z ≺ w mean: z = (k, x), w = (k, y) with the same k, R(k, x, y) and x ≠ y (`Fam R`). For an arithmetical formula φ let `sentence φ` be: every non-empty set of numbers has a minimal element for the relation of φ.

> **Theorem** (`not_derivable`). For each such R and *each* arithmetical formula φ that defines ≺ in the natural numbers, `theory 2` has no derivation of `sentence φ`.

- `sentence_true`: for such φ the sentence is true exactly if for each k the order R(k, ·, ·) is well-founded.
- `main_generated`: such R and φ exist, and for them the sentence is true.
- W in `../chains-reverse/NOTE.md` is "for every k, C_k^∞ has no infinite descending sequence". Over ACA₀ this is `sentence φ` for the φ that says it for the program [hand, immediate: a sequence that descends in ≺ keeps its k, and a set without minimal element gives a descending sequence by least choices].

**Proof** (sections 5 to 7 of the file). Suppose `theory m` derives `sentence φ`. Put the orders one after the other, k = 0, 1, 2, …, and above them all numbers that are not a pair (k, x) with x in the field; these exist (3 is no pair in the pairing used). This is a decidable linear order on ℕ (`Lin.pad_trans`, `pad_total`, `pad_comp`). It has an arithmetical formula, made from φ and a formula for the field. In *every* model of `theory m`, also a non-standard one, the minimum principle for φ gives that for the new formula (`mins_pad`): take the least k that occurs, by arithmetical comprehension and induction for sets, and then a minimal element there. By completeness `theory m` derives the new sentence. So the type of the sum is at most `pto m`, and all C_k^∞ lie below the point 3 in it: their types have a common bound o < `pto m` (`family_below`). For m = 2 this contradicts result 4. ∎

So neither Kreisel's theorem nor the inside of the outside proof is used, only `pto_eq_rowLimit`. The proof does not cover the theory with all true Σ¹₁ sentences added. For all of Z₂ we had that (`zfc-theorem-one`), since Goucher's lemma on ranks takes any arithmetical relation. The lemma for a fixed number of rows (`finite_extraction`) takes linear, decidable orders on ℕ only. That W stays unprovable with true Σ¹₁ sentences added is therefore still [hand], by Kreisel's theorem.

`family_below` is stated for any m and any computable family of linear orders.

## 3. The definition of `pto`

*Read in* `Fragment.lean` of the outside project.

- **Provability.** `HilbertDerivation (theory n) [] s`: finite derivations in a Hilbert calculus for two-sorted logic (numbers, sets) with equality, from the axioms of `theory n`; s is a sentence.
- **`theory n`.** Successor, addition, multiplication (nonzero, injective, predecessor, two axioms each for + and ·), extensionality of sets, induction as one axiom for sets, and comprehension {i : φ(i)} for every formula φ of the form `Prefix true n`, with number and set parameters. That is: at most n alternating blocks of set quantifiers, the first one universal, in front of an arithmetical matrix. Unused blocks are allowed. n = 0 is ACA₀; for n ≥ 1 this is Π¹ₙ-CA₀, in the usual form with induction for sets only [reading]. Order is defined by addition.
- **Orders** (`FragmentPresentation n`). An arithmetical formula φ(y, x) without set parameters. Its relation on the natural numbers is decidable (mathlib's `ComputablePred`), transitive, and total on all of ℕ. These three are true, not proved in `theory n`. `theory n` derives the minimum principle `sentence φ`; a derivation from Z₂ is also a field, and follows.
- **`pto n`** is the supremum of the order types.

**Compared with |T|** as in `../count-two/NOTE.md`, section 5: the supremum of the types of the recursive linear orders ≺, given by an index, for which T proves that ≺ has no infinite descending sequence.

| Difference | |
|---|---|
| there orders on a recursive set of numbers, here on all of ℕ | no loss, now [sandbox]: `order_lt_pto` |
| there the formula comes from an index, here any arithmetical formula that is true to the relation | the class here is larger; `order_lt_pto` allows any such formula, so also the one from the index |
| "no infinite descending sequence" and "every non-empty set has a minimal element" | equivalent in ACA₀ [hand] |

So **|Π¹ₙ-CA₀| ≤ `pto n`** follows from `order_lt_pto` by reading: each order in the definition of |T| satisfies its hypotheses. Each single type is even smaller than `pto n`. With 1 to 4 the usual |Π¹ₙ-CA₀| is at most the type of the matrices with n+1 rows, of the core of Rₙ⁺ (n ≥ 1), and κ_{n+1}. This is the direction that we use.

The other direction, `pto n` ≤ |T|, is not in Lean. The formulas used in the outside proof contain true arithmetical sentences that `theory n` need not prove; the authors refer to Kreisel's theorem. For relations instead of formulas nothing is lost: `primitivePto_eq_pto` [outside], primitive recursive relations give the same supremum. For n = 2 we do not need this direction: Core(R₂⁺) ≤ |T| is counted by hand for the usual |T|.

## 4. How it was compiled

- Sources: hzyhhzy, proof-theoretic-ordinal-results, `dc3aa065`, folder bms-bounds, 298 modules; Goucher, z2_eq_bm4, `fd800ecc`; cited, not copied. T14, `~/outside/work/N`: a copy of `work/R` (Goucher's modules and our files) with the 298 modules beside it.
- **Lean 4.32.0-rc1, the version of our library.** Their project is made for 4.33.0-rc1. All 542 modules compile, with small changes in the **proofs** of two of the 298 files; no statement or definition was changed: `Upper/ProjectiveBlocks` (`pull_gate`: a `simp only` replaced by the lemma as a term) and `GeneralStepSearch` (`node`, the proof field `ordinary`: the same term, through `have`). To these come the changed proofs in three of Goucher's files (`../zfc-total-f/NOTE.md`, section 3).
- `RowCores.lean` compiles in 6 s without warnings; all printed theorems have the three axioms only.
- Kernel replay from nothing, with everything imported, Mathlib and our library included (`leanchecker --fresh RowCores`): exit 0, 47 min 51 s. The file here and the one that was checked have the same checksum (sha256 `e2e90bff…`).
- To repeat: `direct4.py out 5 core bms upper` in `box32.sh`/`portions32.sh` (`../zfc-total-f/outside/`), then this file. The library modules needed are `RoadStrengthPlainProof` and `RoadCoreTwoPlainProof`.

## 5. For the targets

| Target | Change |
|---|---|
| Main result, order 2 with addition | step C from "cited" to checked by Lean together with our side; the hand part is B3 alone |
| W | "Π¹₂-CA₀ does not prove W" from [hand] to [sandbox]; with true Σ¹₁ sentences added still [hand] |
| κ_N ≥ \|Π¹_{N−1}-CA₀\| for single N | from citation to [sandbox], with `pto`; the usual ordinal by reading as in section 3 |
| R_n⁺, n ≥ 3 | bound from below by Π¹ₙ-CA₀, the same; no bound from above |

`texts.py`: proposed passages for `additive-text`, `patterns-text`, `chains-reverse`, not applied.
