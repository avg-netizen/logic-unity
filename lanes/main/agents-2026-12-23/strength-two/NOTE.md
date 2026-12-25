# strength-two: the standard two-row matrices have type κ₂ = 1^∞

25 December 2026, Claude (Opus 5.6), lane C. Modules `RoadTwoTerm`, `RoadTwoStd`, `RoadTwoEnd` [Lean, no hypotheses; axioms propext, Classical.choice, Quot.sound; built; no second reader]. Names are in `LogicUnity.CrossRepo.RoadTwo`.

**Answer.**

* **`type_two`: τ₂ = κ₂**, and `type_two_oneInf`: τ₂ = 1^∞. (κ_N = `canonicalAnswer N`; τ_N = type of the standard matrices with N rows.) Before, only τ₂ ≤ κ₂ was in Lean.
* **`first_case_true`: κ₂ + 1 < τ₃.** So (S) of `../strength-three` holds for k = 1 without a citation (`seed_below`). k ≥ 2 is as open as before.
* **`core_iff`: Core(R₁⁺) = τ₂ if and only if Core(R₁⁺) ≤ κ₂.** The half ≥ is in Lean (`lower_one`, `two_le_core`). **The half ≤ stays cited**: Carlson 2001, Wilken 2007.

The theorem itself is known: P進大好きbot 2018, Naruyoko 2022, formalized in koteitan/pss-proof (`../novelty-search/NOTE.md`). No novelty is claimed for it. Their proofs were not opened, and nothing is copied. Theirs says more: one translation is an isomorphism onto the terms below D₀D_ω0. Ours is a family of embeddings, one for each n, enough for the types.

## The proof

**1. The map** (`encT n`). Fix n and take Buchholz's terms with subscripts at most n. Write a term as a list of columns (depth, label): D_v b becomes a path of columns with labels v, v+1, …, n, each one deeper than the one before, and then b, one deeper again. A sum is written one summand after the other.

Example, n = 1: D₀0 becomes (0,0)(1,1), and D₀D₁0 becomes (0,0)(1,1)(2,1).

The usual translation writes D_v b with one column, and then has to repair jumps of the label. With the paths the label grows by at most 1 along a branch, and nothing has to be repaired. The price is that the map depends on n.

**2. It keeps the order** (`cmp`). For two terms a < b the list of a is lexicographically smaller. Induction on the terms. If the first subscripts differ, v < w, the lists differ in the first label.

**3. Normal terms give lists with a property `OK`** (`ok_encT`). `OK` says: if a later column c′ could be the place where a copy of the part from c begins, then the list from c′ on is at most the list from c on, moved to the depth of c′. For normal terms this is Buchholz's condition G_v b < b, together with the falling order of the summands.

**4. `OK` and an upper bound give a standard matrix** (`std_of_ok`). Let l have `OK`, and l ≤ A with A standard. Then l is standard. If l < A, then l ≤ A[n] for some n (`step`), and expansion ends (`lt_wf`). For `step`: take n larger than the length of l. If l were above A[n], look at the first column where they differ. It lies after the point where A was cut, and there A[n] repeats an earlier part. So l would be larger than its own earlier part, moved, against `OK`. The step uses that in a standard matrix the depth grows by at most 1 from one column to the next, and the label by at most 1 from parent to child (`std_inv`).

**5. The end.** The list of a term with outer subscript 0 is below (0,0)(1,1)…(n+1,n+1), so it is a standard matrix (`exists_std`). So the terms below D₀D_{n+1}0 embed in the standard matrices (`level_le`). The supremum over n is the type of Buchholz's terms below D₀D_ω0, and this is κ₂ (`HeightChainUpper.answer_cut`, older). The other half is `type_std_le`.

`first_case_true`: κ₂ = τ₂ < τ₃ (`type_mono`), and there is no greatest standard matrix (`type_succ_lt`).

## Remarks

* By `answer_eq_iff` for N = 2, the number of the value of each (0,0)(1,1)…(k,k) is now known to be below τ₂. The values missed by the matrices (`gap_two`) do not change the type.
* Step 4 is for two rows only. For three rows nothing is claimed or tried.
* No program was run. Rows 33 to 38 were not touched. No safeguard stop.
