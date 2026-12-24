# From which length on levels at κ agree with a measure (`agree-bound`)

23 December. V is a normal measure on κ for all sets and functions, μ is κ⁺ of L[V]: the least ordinal that is not the image of κ under a function in L[V] (`plusL V κ`; `plus` in the inner modules).
Modules `RoadCrossRootMainCoitBndHull`, `BndPlus`, `BndMain`, `BndPlain` (the plain statements). No other module and no page was changed.

## Weak or missing
1. **The second half of the guess is not proved as it stands.** "Both lengths at least μ" is not shown to be enough. The exact extra condition is known: for V' normal on κ at length d ≥ μ, V' agrees with V iff κ⁺ of L[V'] is at most d (`agree_exact`).
   So a counterexample would be a V' with μ ≤ d < κ⁺ of L[V']. **Whether there is one with well-founded iterates is not decided in Lean.**
2. [hand, not read by anyone] **If μ has cofinality ω, there is one**, of length exactly μ; sketch below. So in that case the second half without the condition is false. For μ < κ⁺ of uncountable cofinality I have neither a proof nor a counterexample. If μ = κ⁺ the condition always holds, and nothing new comes out.
   Nothing is said here on which case occurs.
3. In the first half the small levels have length d > e and |d| ≤ κ. **It is not shown that d < μ**, and not that each single length d < μ with ω^d = d has a disagreeing level; only that such lengths go beyond every e < μ.
4. `agree_own_plus` (two measures V, V', each given only up to its own κ⁺) has the hypothesis that κ is an uncountable cardinal; the inner form `same_plus` needs only `Closed κ`. For other κ, for example countable ones, it is not examined.
5. How many levels disagree is not treated (target `disagree-many`). Its modules `CoitMny*` had no definition of μ at 22:30. `exists_enum` there (κ mapped onto the elements of L_d[V] of rank < κ, for each d) and `exists_onto` here (onto all of L_d[V], for d cofinal in μ) are different statements, proved in different ways.

## Proved in Lean
- `disagree_below`: **for each e < μ there are small levels L_d[V'], L_d'[V''] at κ, d, d' > e, that disagree with V, on y and y'; and y, which is in V', is in L_d'[V''] and not in V''.** So they disagree with each other.
  `same_length_below`: L_d[V] and L_d[V'] are two small levels of one length d > e that disagree. The inner form `below_plus` says more: L_d[V'] has all sets of V that are in L_e[V], as large sets.
- `agree_exact`: **NormalAll V κ, μ ≤ d, NormalFor V' κ d. Then (∀ y ∈ L_d[V'] ∩ L_d[V], y ∈ V' ↔ y ∈ V) iff κ⁺ of L[V'] ≤ d.** No hypothesis on |d|, ω^d = d or the iterates. In the case of agreement all levels are the same and the two κ⁺ are the same (`agree_all`).
- `disagree_remaining`: if V' disagrees with V at a length d ≥ μ, then d < κ⁺ of L[V'] ≤ κ⁺.
- `agree_own_plus`: κ an uncountable cardinal, V normal at length d ≥ κ⁺ of L[V], V' at length d' ≥ κ⁺ of L[V'], d, d' > 0. Then all levels and the measures on them agree, and the two κ⁺ are the same. No measure on all subsets of κ is assumed.
- `plusL_le`, `lt_plusL`: κ < μ ≤ κ⁺. So `agree_from_plus` with a V on all sets is a special case (checked in `scratch/Ax.lean`).
- `same_length` (from the scratch file of `audit-disagree`): two small levels of the same length that disagree. It is in `BndPlain`.

## Proof
- **First half.** κ is mapped onto some L_d₀[V], d₀ > e, by a function in L[V]. So V ∩ L_d₀[V] is a list with κ rows in L[V] (`exists_list`), and `disagree_list` gives a small level L_d[W] with all rows large and a set y ∈ W, y ∉ V, y in both levels.
  If d ≤ d₀, then κ \ y is one of the rows, so both y and κ \ y are in W. For the second level take a list that contains κ \ y; it exists since κ \ y is in L_a[V] for some a < μ (`small_plus`).
- **Condensation inside L[V]** (`nx_elm`, `nx_col`, `onto_col`). V need not be a measure here, only a family of subsets of κ that contains κ; this is needed for L[V'], where V' is not known to be normal beyond d. In L_δ[V], δ a cardinal, take the elements that are definable from x and one element of L_κ[V].
  This is an elementary part; one parameter is enough, since pairs of elements of L_κ[V] are in L_κ[V]. In its collapse L_d[V] each element is still definable from the image of x and one element of L_κ[V]. So a function from L_κ[V] onto L_d[V] is definable over L_d[V] from its truth relation, and no recursion for the collapse is needed.
  κ is mapped onto L_κ[V] by the function from names to sets (`onto_low`).
- **Second half.** By this, all subsets of L_κ[V] in L[V] are in L_μ[V]; so normality at a length ≥ κ⁺ of L[V'] goes up to all lengths (`normal_plus`), and `inner_one_measure` applies. Conversely, agreement at d ≥ μ goes up, since L_d[V'] = L_d[V] has all subsets of κ of L[V] (`agree_up`).

## Sketch for cofinality ω [hand]
M = L[V], U = V ∩ M, N = Ult(M, U) = L[U₁] with the measure on κ₁, i : M → N. M and N have the same subsets of κ and the same κ⁺ = μ.
1. In N, let T be the set of all X ≺ L_{κ₁⁺}[U₁] with |X| = κ and X ∩ κ₁ = κ. Let G be the largest part of T such that for each X ∈ G and e < μ some X' ⊇ X in G has order type ≥ e. If Z ≺ L_μ[V], κ ⊆ Z, |Z| = κ, Z ∈ M, then i''Z ∈ G: these sets survive each step of the derivation of G, because any e can be put into Z.
2. Each X ∈ G collapses to a level L_d[W] with W normal on κ; for i''Z one gets V. If all these W agreed, their union would be U, so U ∈ N, which is false. So some X₀ ∈ G gives a W₀ that disagrees with V on a common set.
3. Let e_k be cofinal in μ, and take X₀ ⊆ X₁ ⊆ … in G with order types ≥ e_k. X_{k+1} adds no ordinals below ones of X_k, since for γ ∈ X_k both sets have the same elements below γ, the values below κ of the least map of κ₁ onto γ. So the collapse of the union X is a level L_μ[W] that extends the first one. W is normal at μ, and X ≺ L_{κ₁⁺}[U₁] carries the iterates into iterates of L_{κ₁⁺}[U₁], so they are well-founded.
Then W has length μ, disagrees with V, and by `disagree_remaining` μ < κ⁺ of L[W].

## Text for ROADMAP.md (suggestion)
- old: whether some bound below κ⁺ would do for both lengths is not examined.
- new: **the bound:** let μ be κ⁺ of L[U]. For each e < μ there are small levels of length > e that disagree with U and with each other (`disagree_below`). For W normal on κ at length d ≥ μ: W agrees with U iff κ⁺ of L[W] is at most d (`agree_exact`) [Lean, not audited; `lanes/main/agents-2026-12-23/agree-bound/NOTE.md`]. Open: whether some W with well-founded iterates and μ ≤ d < κ⁺ of L[W] disagrees with U; by hand, yes if μ has cofinality ω.
- Also there: "`same_length`" is now in `RoadCrossRootMainCoitBndPlain`.

## Checks
- Official build of `BndPlain` through `tools/build.sh`: 3814 jobs, exit 0 (`scratch/build.log`). No `sorry`, no `native_decide`.
- Axioms of 20 theorems: propext, Classical.choice, Quot.sound (`scratch/Ax.lean`, `Ax.log`).
- leanchecker on the four modules through `tools/bigrun.sh`: exit 0 for all (`scratch/kernel.log`).
- `scratch/Hull.lean`, `Plus.lean`, `Main.lean`, `Plain.lean` are drafts of the modules.
