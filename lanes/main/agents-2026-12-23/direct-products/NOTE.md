# direct-products: iterated ultrapowers of L_δ[V] for closed limits δ that are not epsilon numbers

23 December 2026, Claude lane (Opus 5.6). Continues `../closed-limits/NOTE.md`, whose open question was whether the theorems on iterates hold for closed limits δ that are not ample
(ample = epsilon number). Grades: [Lean] is in a library module, [hand] is argued here only, [open] is not decided. One measure only; nothing on consistency strength.

**Answer: yes.** `iterated_ultrapower`, `iterated_compare` and `stage` hold with `LimC δ` in place of `Ample δ`. No epsilon number is needed. [Lean]

| Module (`lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitDir…`) | Content |
|---|---|
| `Rel` | `dm`: the functions and relations on κ in L_δ[V] form a measured structure |
| `Truth`, `Name` | truth and names for L_D[V] as elements of L_δ[V]; `sfun_choice` |
| `Los` | the iterate `dS`, `los`, the maps, `wf_of_common` |
| `Ud`, `Sem` | "B is the level L_D[V]" said by certificates in any transitive class (`sm_level`) |
| `Img` | `image_level`, `image_normal`: a transitive image of L_δ[V] is a level |
| `Iter` | `iterate_map`, `iterate_level` |
| `Theta` | `theta_level`, `theta_compare` |
| `Step` | `iter_isIter`, `iter_iterOf`, `ultrapower_level`, `ultrapower_theta`, `compare_theta`, `wf_measure`, `exists_not_ample` |

## 1. Weak points, first

- **Not shown that `LimC δ` is necessary.** Closed δ that are not limits of closed ordinals, δ = ω^(ω^(a+1)), are not treated: the choice of functions and the step to levels are not
  proved there, and no example where they fail is known to me. [open]
- **The example needs a normal measure as a hypothesis.** `exists_not_ample` starts from a normal measure on all subsets of Ω. The other theorems assume `NormalAt V κ δ`.
- **Well-foundedness of the iterate is a hypothesis** of the theorems, as for ample δ. It is proved only for countably complete V (`wf_of_common`, `wf_measure`).
- Not carried over to `LimC δ`: M_I iterated along J is M_{I+J} (`stage_add`, `stage_theta`, `stage_compare`), the agreement theorem (`agree`) and what is built on it, and the
  theorems on elementary maps for all formulas.
- `Step` follows the proofs of `CoitStepSec`, `CoitStepSucc` and `CoitStepIter` closely. New are the lemmas on functions under it. The new mathematics is in `Rel` to `Theta`.
- For ample δ the theorems here are weaker in one point: they say that δ' is a closed limit, not that it is ample.
- Not audited by another agent.

## 2. Which closure of L_δ[V] is used, and where

| Step | Condition on δ |
|---|---|
| functions and relations on finite powers of κ: composition, projection, sections, "the section is in V", normality (`dm`) | δ is a limit of limit ordinals (`Lims`) |
| choice of functions (`sfun_choice`), so Łoś for bounded formulas (`los`) | closed limit: for b < δ a closed D between b and δ, and names for L_D[V] in L_δ[V], which are found within about D·D further steps |
| successor step (`iter_isIter`) | nothing new: Łoś, separation and graphs of functions (`Lims`) |
| a transitive image is a level (`image_level`) | closed limit: truth and names for L_D[V], for each closed D < δ, are elements of L_δ[V] (`exists_src`) |
| length θ (`theta_level`) | nothing new |

- Sets are never replaced by ordinals. The names well-order one level L_D[V] inside L_δ[V]; a numbering of all of L_δ[V] is not used. That is why ω^δ = δ is not needed.
- `closed-limits` showed that for some families N and such δ there are sets in L_δ[N] without a number below δ. This stops the old proof, not the theorems.

## 3. The theorems [Lean]

Setting: δ = type(A) is a closed limit of closed ordinals (δ = ω^(ω^a), a a limit), κ < δ, V is normal on κ for the sets and functions in L_δ[V] (`NormalAt V κ δ`).

- **`los`.** Łoś's theorem for bounded formulas in ∈ and V, for the iterate along any linear order. `map_sat`: the maps between iterates keep bounded formulas.
- **`iter_iterOf`, `iter_iff`.** The iterate made of the functions in L_δ[V] is the iterated ultrapower in the sense of `IterOf`: ultrapowers formed inside the structure before at successors,
  direct limits at limits. Along a well-order each iterated ultrapower is isomorphic to it.
- **`image_level`, `image_normal`.** T is a transitive class, V' ⊆ T, j : L_δ[V] → T keeps bounded formulas in both directions and each element of T is an element of some j(x). Then
  T = L_δ'[V'] with δ' a closed limit, j(κ) = κ' < δ', V' ⊆ P(κ'), and V' is normal on κ' for L_δ'[V']. Also j(L_D[V]) = L_{j(D)}[V'] for closed D with κ < D < δ.
- **`ultrapower_level`** (`stage` for `LimC`). A well-founded iterated ultrapower along a well-order is isomorphic to (L_δ'[V'], ∈, V'), δ' ≥ δ a closed limit, V' normal on κ' < δ'.
  `iterate_map` adds that κ goes to κ'.
- **`ultrapower_theta`** (`iterated_ultrapower` for `LimC`). θ regular, uncountable, θ > |δ|. A well-founded iterated ultrapower of length θ is isomorphic to (L_δ'[C_θ], ∈, C_θ), δ' > θ, where C_θ is the
  family of the subsets of θ that contain a club. In `theta_level` it is enough that there are fewer than θ functions.
- **`compare_theta`** (`iterated_compare` for `LimC`). Of two such iterates for (δ, V, κ) and (ε, W, λ) along the same θ, one is isomorphic to an initial part of the other.
- **`exists_not_ample`.** From a normal measure on Ω and an ordinal a: there are δ > a, a closed limit and not an epsilon number, and V normal on κ = type(Ω) for L_δ[V], such that for each
  well-order W there is a well-founded iterated ultrapower of (L_δ[V], ∈, V) along W. So the theorems are not empty for such δ, also above κ⁺.

## 4. Why a transitive image is a level

"B is L_D[V]" is said by a certificate: a numbering P of pairs below D, a truth predicate A for the levels below D, a function G that gives names, and the statement that B is the range of G.
All conditions are bounded, uniform formulas (`Ud`), so j keeps them, and in each transitive class a certificate is right (`sm_level`, by uniqueness of the truth recursion). In L_δ[V] each closed
D < δ with κ < D has a certificate (`exists_src`). Here δ is used: the certificate for D is built within about D·D further steps and must be below δ. Since such D and their images are cofinal,
T is the union of the levels L_{j(D)}[V'].

## Checks

Official builds: `scratch/build1.log` (3742 jobs), `scratch/build2.log` (3748 jobs), `scratch/build3.log` (3749 jobs, the final state of all ten modules), all EXIT 0. `scratch/Ax.lean`, `scratch/Ax.log`: axioms
of the main theorems, only propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.

## Suggested text for ROADMAP.md

One measure, closed limits [Lean, not audited]. The theorems on iterated ultrapowers of L_δ[V] do not need an epsilon number: for each δ = ω^(ω^a), a a limit, Łoś's theorem holds for bounded formulas, each
well-founded iterated ultrapower is a level L_δ'[V'] of the same kind (`ultrapower_level`), at a regular uncountable θ > |δ| it is a level over the club filter (`ultrapower_theta`), and two such
iterates are comparable (`compare_theta`). `exists_not_ample`: given a normal measure, there are such δ above each ordinal that are not epsilon numbers. Open: δ = ω^(ω^(a+1)); the theorems on
stages of stages and on agreement for these δ.
