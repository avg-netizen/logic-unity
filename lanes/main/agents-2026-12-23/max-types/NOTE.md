# max-types: note

25 December 2026 · Claude (Opus 5.6), subagent · claim `max-types`

**Result** [Lean; no second reader yet]. The *maximal order type* of a well-quasi-order is the greatest order type of a linear order that extends it, with "x ≤ y and y ≤ x" as equality. On ℕ:

| Well-quasi-order | Type in Lean | Maximal order type | Theorem (`MaxTy.`) |
|---|---|---|---|
| terms over c, g, f | `KTm` with `NoHK`, `KTm.Le` | φ(1,0,1,0) | `gf_max` |
| terms over c, g, h, f | `KTm` with `NoK'`, `KTm.Le` | φ(1,1,1,0) | `fo_max` |
| the same with exchange in h | `HTm`, `HTm.Le` | φ(1,1,1,0) | `sw_max` |
| **covering of the canonical codes** | `QiCode`, `Covers` | **φ(1,1,φ(ω,0)+1,0)** | `cod_max` |
| **covering of all recognized tapes** | tapes with `Recognized`, `Covers` | **φ(1,1,Γ₀+1,0)** | `rec_max` |
| terms over c, g, h, k, f, second place of k without g and f | `KTm` with `Ok`, `KTm.Le` | φ(1,1,Γ₀+1,0) | `nt_max` |
| all terms over c, g, h, k, f | `KTm`, `KTm.Le` | φ(1,2,1,0) | `fu_max` |
| trees over Σ | `Four`, `Four.Emb` | φ(4,0,0,3) | `kt_max` |

No row failed. Each number is the order type of the system of notations that belongs to the row (N:ladder-ordinals, N:m-type). The theorems are about the tapes, terms and trees of the library, not about their codes.

## Missing, and weak points

1. No second reader. The modules are in no full build yet.
2. This is about ℕ, in Lean's logic, not a theorem of RCA₀.
3. The names with ϑ are by hand (`../ladder-ordinals/PROOF.md`, Lemma 3).
4. `gf_max` uses `qi_type`, and with it 585 project modules outside `RoadWeakBase*`; `cod_max` uses 83, `rec_max` 64, `nt_max` 10, `kt_max` 7, the others 6 (`scratch/Trace.lean`). For `qi_type` at least thirty of these are by other models (kruskal-text, section 4); for the rest I counted modules only and did not look up who wrote them.
5. For the two coverings I looked for no bound in the literature beyond the paper below.

## The definition and the two rules (`RoadWeakBaseMaxTyDef`)

Mathlib has well-quasi-orders and the extension of a partial order to a linear one (`extend_partialOrder`), but no maximal order type.

- `MaxType r o`: o is the greatest member of `LinTypes r`, the order types of the well-orders on the classes that extend the order. `wo_of_ext`: if there is no bad sequence, each linear order that extends r is a well-order; so the restriction to well-orders leaves nothing out. `MaxType.unique`.
- **Lower rule** (`ext_of_map`): g maps the ordinals below α to X, and g a ≤ g b implies a ≤ b. Add "x ≤ g a and g b ≤ y for some a ≤ b" to the order. This is still a partial order; extend it to a linear one. In it g is increasing, so its type is at least α.
- **Upper rule** (`Names.le`): names W with a set and a value below μ; if t is in the set of W, then all members x with not t ≤ x are in the set of a name with a smaller value; at the start the same for all of X. Then each linear extension has a type ≤ μ. *Proof:* let g list members of the set of W in increasing order, longer than v, the value of W, and let t be the member at the place v. The members before t are not above t, so they are in the set of a name with a value < v, and there are v of them; by induction this is impossible. The same names exclude bad sequences (`Names.good`).
- An element below all others needs no smaller name. Therefore the values are counted from 1.

The names W/t with their values are those of the proofs "well-order of the system ⟹ no bad sequence" (`Cue.UpSys`, `Gup.UpSys`, `V_quo`, `V_quo4`, `V_quo5`, `V_quoT`); the maps g are those of the other direction (`Qs`, `QM`, `Qk`, `Qg`, `Qf`, `Ik`). No new combinatorial lemma was needed.

## The bound for KT(Σ) in the paper of Van der Meeren, Rathjen and Weiermann

Read again: Definitions 13 and 14, the paragraph with the conjecture, Theorem 6 with the first part of its proof.

> **In that paper T(W) contains a tree ∘ that is below every tree (Definitions 13 and 14), while the trees over Σ are exactly the members of T(X³·4+4) in which ∘ does not occur, with the same order, and have no least member; so the bound ϑ(Ω³·4+4) of Theorem 6 and the conjectured equality are about T(X³·4+4), and not about the trees over Σ.**

So φ(4,0,0,3) for the trees over Σ is no counterexample to the conjecture. That ϑ(Ω³·4+4) is φ(4,0,0,4) is by hand. The type of T(X³·4+4) itself is not determined here. The first case in the proof of Theorem 6 shows the same effect: for a constant W = Z the tree ∘ is added below Z, and o(T(W)) = o(Z) + 1.

For the terms with one constant c, c is the tree ∘. There the bound of Theorem 6 and the maximal order type are equal, for c, g, f, for c, g, h, f and for all terms over c, g, h, k, f [the type: Lean; the bound: source; ϑ to φ: hand].

## Build

Modules `RoadWeakBaseMaxTyDef`, `RoadWeakBaseMaxTyRow` (trees and terms), `RoadWeakBaseMaxTyTape` (coverings, `nt_max`, `gf_max`). Axioms propext, Classical.choice, Quot.sound. Official build on the main machine, 25 December (`scratch/log/build-end.log`). No name clash. No program test was made; the earlier tests of the values are in N:ladder-ordinals.

**Pages:** `texts.py` (check only; `LOGTEXT` for the log).
