# Iterated ultrapowers along every linear order, from plain definitions (23 December 2026)

Modules `RoadCrossRootMainPlainIter` (definitions and statements only), `...PlainIterUnique`, `...PlainIterLevel`, `...PlainIterProof`. Built with `tools/build.sh`; axioms of all
theorems below: propext, Classical.choice, Quot.sound (`scratch/Ax.lean`). Not audited. No existing module was changed. Everything here is [Lean] unless marked.

## Why

`IsIteration` (file `PlainMeas`) has clauses for the least element, successors and limits. Along a dense order without least element there are only limits, and the constant system
satisfies all clauses, for every structure S₀ (`constant_old`, `trivial_iterate`). So `IteratesExist` and `LevelIteratesExist` say nothing for such orders.

## The definition

The words `Str`, `Val`, `Fun`, `Large`, `System` are those of `PlainMeas`. New are three definitions by recursion on n, inside a structure S, and one structure for the iterate:

- `ValN`: f(x₁)…(xₙ) = y, one argument after the other. `FunN`: f is a function of n variables on K, in curried form. `LargeN`: for almost all x₁, for almost all x₂, …, for almost all xₙ.
- `IsIterateAt K₀ W N j k`: N, with j : S₀ → N and points κ_a = k(a) for a ∈ W, is the iterate of S₀ along W.
  - `value`: for each function f of n variables on K₀ in S₀, and all b₁, …, bₙ ∈ W, j(f)(κ_b₁, …, κ_bₙ) has a value in N;
  - `onto`: each element of N is such a value;
  - `ident`: for some f that is the identity on K₀, j(f)(κ_a) = κ_a for all a;
  - `eq`, `mem`, `pred`: for a₁ < … < aₙ, and f, g taken at some of the points κ_a₁, …, κ_aₙ (repetitions allowed): the values are equal in N, or one is in the other, or one has the
    predicate, iff the same holds in S₀ for almost all x₁, …, for almost all xₙ, with xᵢ for κ_aᵢ.
- `IsIterationAt K₀ D k`: S_b is the iterate along the elements below b, and the map S_a → S_b keeps the values of functions of S₀ at the points.

It is not a clause that the κ_a increase, that j is an embedding (this is the case n = 0), or that κ_a is the critical point of the map from S_a.

## Theorems

| Statement | Hypotheses | Says |
|---|---|---|
| `IteratesExistAll` | δ = ω^(ω^a), a a limit, κ < δ, V normal on κ for L_δ[V] | along every linear order W there is an iterate of L_δ[V] |
| `IterationsExistAll` | the same | the same for systems; the system satisfies the clauses of `IsIteration` too |
| `IteratesUniqueAll` | none: every structure S₀, every linear order | two iterates are isomorphic by exactly one isomorphism that respects j and the points |
| `IterationsUniqueAll` | none | the same for systems; the isomorphisms respect all maps |
| `IteratesAgree`, `IterationsAgree` | δ, V as above | new implies old for every linear order; old implies new (for some points) for well-orders |
| `ConstantOld` | every S₀; W dense without least element | the constant system satisfies `IsIteration` |
| `ConstantNew` | V normal for L_δ[V], δ > κ any ordinal | it is not an iteration in the new sense along any W with two elements, for any points; L_δ[V] is not its own iterate along any nonempty W |

Also: `iterates_exist_card` (uncountable cardinals ν are such δ), `level_exist_of_all` (the new existence and `IteratesAgree` give `LevelIteratesExist`), `not_itself` (for every S₀ in which
no one-element subset of K₀ is large), `IsIteration.transport` (a system isomorphic to an iteration is one).

## Proof

Uniqueness: an element of N goes to the element of N' with the same f and the same b. Two descriptions are put over a common increasing tuple; then `eq` makes the map well defined, and
`mem`, `pred` make it an isomorphism. Existence: a curried function in the level is the same as a function κⁿ → L_δ[V] with its graph in the level (`fun_name`, `name_fun`), its value at the
points is the class of the library (Łoś for bounded formulas), and `LargeN` is the product measure of the library (`largeN_iff`). Agreement: both notions hold for the iterate of the library
and pass to isomorphic structures; along well-orders the old notion is unique.

## Not covered

- Existence for a structure S₀ that is not such a level, and agreement of the two definitions for it. There S₀ may lack functions, and Łoś can fail.
- The isomorphism is unique only among those that respect the points. j alone does not fix the points: along ℚ the shift by 1 gives an automorphism that fixes j and moves all points (`rational_shift` in `index-maps`, [Lean]).
- That κ_a is the critical point of the map S_a → S_b is not stated here; see `CriticalPoint` in `index-maps`.
- Whether one of the clauses follows from the others was not examined.
- Well-foundedness: only for well-orders, by `LevelIteratesWellFounded` and `IteratesAgree`.

## Track A page

The corrections of `audit-combined-2` to `lanes/main/track-a/EXPOSITION.md` are in commit 386df61. F(4): "[computation] F(4) ≥ 22"; no source was opened.

## Proposed for ROADMAP.md, row 3

- Old: "For index orders that are not well-orders the plain definition of an iteration (`IsIteration`) is too weak: along ℚ every structure is an iterate of itself (audit C2); the two existence statements there say less than their words."
- New: "For index orders that are not well-orders the first plain definition of an iteration (`IsIteration`) is too weak: along ℚ every structure is an iterate of itself. The definition by points and functions of finitely many variables (`IsIterateAt`) is right for all linear orders: for δ = ω^(ω^a), a a limit, κ < δ and V normal on κ for L_δ[V], the iterates of L_δ[V] exist along each linear order (`IteratesExistAll`); for every structure and every linear order they are unique, by exactly one isomorphism that respects the maps and the points (`IteratesUniqueAll`); for these levels the new notion implies the old one, and along well-orders they are equivalent (`IteratesAgree`); a level is never its own iterate along a nonempty order (`ConstantNew`) [Lean, not audited; `lanes/main/agents-2026-12-23/plain-iteration/NOTE.md`]. These statements supersede `IteratesExist` and `LevelIteratesExist`."

Docstrings of `IteratesExist` and `LevelIteratesExist`: not changed (existing modules). Proposed addition: "For orders that are not well-orders use `IteratesExistAll`."
