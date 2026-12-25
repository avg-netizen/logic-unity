# romega-z2: |Z₂| and the cores of all orders

Lane D, 25 December 2026. One half of what Carlson expects in 2001 ("We expect the core of R_ω to yield a notation system for the ordinal of formal second order number theory") as a theorem that Lean checks from end to end.

## 0. Result

Write |Z₂| for `Z2BM4.z2Ordinal`: the supremum of the order types of arithmetical, decidable linear orders on ℕ whose minimum principle has a derivation from Z₂.

| | Statement | Where |
|---|---|---|
| 1 | \|Z₂\| ≤ sup over n of the types of the cores of Rₙ⁺ | sandbox: `z2_le_orders` (plain definitions), `z2_le_sup_core` |
| 2 | \|Z₂\| **<** the type of the core of R_ω⁺, and of R_ω without addition | sandbox: `z2_lt_romega` |
| 3 | \|Z₂\| ≤ the type of the core of R_ω, R_ω⁺, if each finite set is compared for finitely many relations only | sandbox: `z2_le_coreFin` |
| 4 | \|Z₂\| ≤ sup κ_N (values of the pure patterns of order N) | sandbox: `z2_le_values` |
| 5 | Z₂ with all true Σ¹₁ sentences proves of no arithmetical relation into which all cores of Rₙ⁺ can be mapped with their order that it is well-founded | sandbox: `no_proof` |

**Point 2 is strict, which was not asked for.** With all relations in the language, the core has points x < y < z with x ≤ₖ y ≤ₖ z for all k. The two points x, y realize (0,…,0)(1,…,1) with any number of rows. So all standard matrices together embed in the core below one point (`BelowOnePoint`). If "core of R_ω" is meant with copies that keep all ≤ₖ, its whole type is therefore larger than |Z₂|, and a notation system for exactly |Z₂| would use a part of it.

## 1. What is Lean where, and whose theorem is used

**Lean, in our library** (built here; only propext, Classical.choice, Quot.sound; nothing outside is used):
- `RoadRomegaPlain`: definitions from mathlib, `RoadOrderThreePlain` and `RoadStrengthPlain` only. New are R_ω with one symbol for each ≤ₖ, its core `Core`, and `CoreFin` (for each finite set the relations ≤₁, …, ≤ₙ of R_ω, n depending on the set).
- `RoadRomegaBase`: these relations are those of the project (`le_canon`; the proof of `RoadOrderThreePlainBase` with a symbol for every row).
- `RoadRomegaPlainProof`: `romega : Results` = `Types` ∧ `AllRows` ∧ `BelowOnePoint` ∧ `FinRows` ∧ `AllOrders`. That is, points 1 to 3 with "the order type of all standard matrices" in place of |Z₂|. Older modules give the step (`Add.add_step`, `cov_expand`), `type_std_le_core` and `type_all_le`.

**Lean, in the sandbox on the T14** (not in our library): `outside/RomegaZ2.lean`, on top of `zfc-theorem-one/outside/OrdinalZ2.lean` and `SigmaPath.lean`. It joins the above to |Z₂|. Build and replay: section 3.

**Whose theorem.** That |Z₂| is the order type of the generated matrices is A. P. Goucher's (`Z2BM4.z2_eq_bm4`, github.com/apgoucher/z2_eq_bm4, commit fd800ecc), with parts from other projects (`../outside-z2/NOTE.md`). Ours: that these matrices are Hunter's set (`z2_hunter`), and everything about ordinals and patterns. The comparison of matrices with patterns is koteitan's idea (patterns-text, sections 2 and 6). Point 5 also uses `bounded_of_true_sigma` (an argument of Kreisel's, N:zfc-theorem-one).

**Not Lean.** That the definitions mean what we say: `z2Ordinal`, Z₂ and its derivations; ≤ₖ and the core. That `z2Ordinal` is the usual ordinal: that it is at least the usual one is immediate, equality is from the literature. The proofs of the outside project were not read.

## 2. How it goes

- *Values.* v(A) is the least last value of a realization of A by ordinals (with addition as in patterns-text, section 3; without addition with a point on top). An expansion has a smaller value [Lean before]. Zero rows at the bottom do not raise the value (`addVal_strip`, `val_strip`). So v is one strictly increasing map on Hunter's whole set, not one for each number of rows.
- *In the core.* Each finite closed set has an isominimal copy pointwise below it, for any set of admitted relations (`exists_min`, `exists_copy`), and copies keep realizations (`copy_rz`).
- *One point above all.* `triple`, `seed_add`, `seed_pure`; each matrix is below some (0,…,0)(1,…,1).
- *The core has an order type in the first universe.* For each diagram there are finitely many minimal copies, and the diagrams form a set of the first universe (`small_coreK`).
- *Point 5.* A proof would bound the ranks of the relation by one ordinal o < |Z₂|. Then each core of Rₙ⁺ has type ≤ o + 1 < |Z₂|, against point 1.

**On point 5.** No clean arithmetical or second-order sentence about coverings was at hand: "every finite pattern has a covering" speaks of ordinals, and as a sentence about countable well-orders it is Σ¹₂, outside what `bounded_of_true_sigma` treats. So it was left out. Point 5 speaks of the hypothetical notation system instead. Whether an arithmetical relation as in point 5 exists that is in fact well-founded is not known here for n ≥ 3.

## 3. Build

- Library: official build of `RoadRomegaPlainProof` here, 5702 jobs, no warnings in the new files; built again on the T14.
- Sandbox: `RomegaZ2.lean` in `~/outside/work/R`, compiled with `box32.sh` (Lean 4.32.0-rc1, no network), 3 s. All five theorems use only propext, Classical.choice, Quot.sound.
- Kernel replay from nothing, everything included (`leanchecker --fresh RomegaZ2`): exit 0, 18 min 56 s; sources there and here compared by checksum.

## 4. The converse is open

Not proved: sup over n of the types of the cores of Rₙ⁺ ≤ |Z₂|, and sup κ_N ≤ |Z₂|.
- n = 1: known. n = 2 with addition: Core(R₂⁺) has type |Π¹₂-CA₀|, with the upper bound partly by hand (N:chains-two, N:count-two).
- n ≥ 3: no upper bound by a theory. The proof for n = 2 needs rules that generate initial segments; the core for n ≥ 3 has a gap, and no sound rules do that (`RoadRulesGap.no_generation`). The rules known for order 3 are incomplete. We do not know whether κ₃ is recursive. Only a rough bound is known [hand]: all κ_N are at most the least β with L_β ⊨ ZF without power set.
- For the whole core of R_ω with all relations kept, the converse is false by point 2.

## 5. Weak points

- Finite sets are compared only if closed under summands, as in `RoadOrderThreePlain`. The version with all finite sets was not done for R_ω.
- Carlson 2001, p. 63 [source, page seen]: R_ω is defined by α ≤ₙ β iff R_ω|α ⪯_Σₙ R_ω|β for n ∈ ω; its core is not defined separately on that page. The general definition on p. 6, taken word for word, gives `Core`; but p. 5 speaks of structures for a finite language, so the paper does not settle whether copies are to keep all relations or finitely many at a time (`../romega-literature/NOTE.md`). Both versions are here. The subscript of "the core of R_ω" is legible on this page; patterns-text said it was not.
- For single n (|Π¹ₙ-CA₀| ≤ type of the core of Rₙ⁺) the outside theorem is in another project (hzyhhzy) that was not compiled together with our library; this stays a citation.

## 6. Texts

`texts.py`: 4 replacements (patterns-text sections 5, 6 and 7; additive-text section 11) and `LOGTEXT`.
