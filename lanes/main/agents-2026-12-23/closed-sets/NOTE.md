# Closed sets: one measure, the patterns as all finite closed sets of points

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [computation] was run, [hand] is argued here only, [source] is read in the source named, [open] is not known to me. No existing module and not ROADMAP.md is changed. Not audited.

## 1. Result

The level `clos k` has the points, worlds, relations and embeddings of `fin` and `lab`: the iterates of (order, addition) on any regular uncountable θ along all well-orders, with x < y, x + y = z, "closed", x = 1, "indecomposable", x·m = y for a mark m, "m is a mark", "consecutive marks". Its patterns are the patterns of the finite closed sets. There are two closures: `clos true` for closure under the parts of the normal form, `clos false` for Carlson's closure. All rows hold for both unless said otherwise. [Lean]

| Part | `clos k` | Where |
|---|---|---|
| The five parts of `Passes`, all θ, all well-orders | yes | `clos_passes` |
| Representation: copies = finite closed sets; one pattern for each; same pattern iff isomorphic, also between worlds | yes | `clos_rep` |
| F (`Few`) | yes | `clos_few` |
| B for closed sets | yes | `clos_types` |
| B in the form `Level.Types`, for all finite sets | **no**: {0} is not a copy | `clos_not_types` |
| C (`Omit`) | **no**, same reason | `clos_not_omit` |
| W (`Lies`), common worlds | yes | `clos_lies`, `clos_common` |
| Every finite set lies in a least closed set | yes for `true`, **no for Carlson's closure** (ω + 2) | `exists_hull`, `ca_no_least` |

## 2. Weak points

1. **The class of patterns contains the condition "has a copy along ω"** (`CP`, last clause: `minY D ≠ []`). It is primitive recursive, but it is a search for a copy, not a list of axioms on D. `cp_gen` [Lean] gives a description without the search for `clos true`: the patterns are exactly the patterns of the hulls of finite lists of names. That is still a description by names. A list of conditions on D alone that is equivalent is [open]. So how independent the calculus is of the points it describes is a fair objection under decision 7. The closure itself is stated on points, without names and patterns.
2. **The representation uses all eight relations.** For order, sum and product alone the classes are coarser: {0, 1, ω}, {0, 1, ω^ω} and {0, 1, seed} are then isomorphic, but have three different patterns here, because of "closed" and "consecutive marks" [hand].
3. **Both closures ask for 0 and 1.** Carlson's definition does not ask for constants. I ask because the patterns of `fin` need the point 1. Without this the results are not claimed.
4. **Points without seeds are still constants** (`clos_const`), and along ω they are the only ones (`clos_moves`) [Lean]. Recovery sees the iteration only through the seeds.
5. **Least copies are not proved anew.** They come from `fin_passes` by putting 1 in front (`good_front`, `least_ca`). The comparison of names, occurrence and recovery use `minY` and `lab_recover`. An error there would be an error here.
6. The definition of the closure stands before all patterns in the first module, but no separate text was filed before the work on the calculus began.
7. The least copy of a hull need not be the hull itself; `minY` is far too large to run. Only `hs`, `typN` and the conditions on facts were run (`scratch/Ex.lean`) [computation].
8. No strength, no use in a proof, no moving maps.

## 3. The closure

**What the source says.** T. J. Carlson, "Structural Properties of R₂ Part I", arXiv 1603.02100, section 1 [source, read directly]: for a structure A with partial functions, an element is decomposable if it is a value f(a₁,…,aₙ) at smaller elements; a substructure B is closed "if every element of B which is indecomposable in B is indecomposable in A", that is, a decomposable element of B is a value at smaller elements of B. He notes that every finite subset of a well-ordered structure lies in a finite closed subset. He does not say "least".

For ordinals with addition, S. Alexander, "Arithmetical algorithms for elementary patterns" (Arch. Math. Logic 54, 2015), Definition 1, asks that a set contain with α all components of the Cantor normal form of α. I saw this only in a search summary; the file could not be fetched. The paper refers for the facts to Carlson, "Elementary patterns of resemblance" (APAL 108, 2001), which I have not read.

**The two closures here** (`RoadCrossRootMainMeasClosDef`), for a set S of points with 0 and 1:

- `Cl`, the parts of the normal form. If p ≠ 0 is in S, so are its last indecomposable summand b and the least a with a + b = p. If p is indecomposable and p = x·m for a mark m, then m and the least such x are in S. Both pairs are unique (`last_unique`, `fac_unique`).
- `Ca`, Carlson's definition for this structure: if p in S is a sum a + b or a product x·m with parts below p at all, then it is one with parts in S below p.

In terms of names `Cl` says (`cl_iff`, `mem_hl`): S contains the initial partial sums and the components of each point, and for each component its initial partial products and its marks, down to seeds and marks.

**Why it is natural.** Nothing in it refers to a pattern or a name. A point enters only because the point above it is built from it in the one shortest way. Coefficients become points: ω·3 brings ω and ω·2.

**What was a choice.** (1) Initial partial sums, not final ones: the least a for the last b. The existing closure `clo` takes the final ones, which are the remainders b with a + b = p. (2) The products are treated like the sums, because x·m is a relation of the language. (3) A mark is a part, but its index is not taken apart. (4) 0 and 1 belong to every closed set.

**Which one is taken.** Both are stated without the words of the calculus. `Cl` implies `Ca` (`cl_ca`), not conversely: {0, 1, 2, ω, ω+2} is closed for Carlson only [computation; its closure for Carlson is `ca_ex2`, Lean]. Point 2 of the task decides: with `Ca` there is no least closed set around ω + 2, because {0, 1, ω, ω+1, ω+2} and {0, 1, 2, ω, ω+2} are closed and the common part is not (`ca_no_least`) [Lean]. So `Cl` is the main one, and `Ca` is carried along.

**The least closed set.** `hull v` lists the parts of the names v, `hs v` puts them in increasing order without repetition; `hs` is primitive recursive (`hs_primrec`). `hull_least`: its points lie in every closed set around the points of v, also in infinite ones. Example [computation]: for a = ε·ω^ω·ω + 1 with the first seed ε, the hull is 0, 1, ω, ω^ω, ε, ε·ω^ω, ε·ω^ω·ω, a.

**Closure is visible in the facts** (`cl_read`, `ca_read`, `sh_iff`). For `Cl` it is enough that each p ≠ 0 in S is a + b with a, b in S and b indecomposable, and that each indecomposable p in S is "closed" or x·m with x, m in S. The least parts then follow by induction on p. So the condition is a finite condition on the facts between the points of S, and isomorphic sets are closed together.

## 4. The representation theorem

`CP k D` says: D lists all facts of the eight relations about its places, each once and in a fixed order, with signs; the places are in increasing order; the closure condition holds in the facts; D has a copy along ω. This is primitive recursive (`cp_primrec`). `clos_rep` [Lean]:

1. In every world, a set is a copy of a pattern if and only if it is finite and closed.
2. A closed set is a copy of only one pattern, as a code, not only up to renaming.
3. For two closed sets S, S', in any two worlds, also with different θ: the patterns are equal if and only if S and S' are isomorphic for the eight relations (`Iso`, stated by a bijection of the points).
4. Copies are listed in increasing order; so a set is a copy in one way.
5. Every pattern occurs in every world with an infinite index order.

So every finite closed set is represented, and nothing else.

## 5. The five parts

- **Occurrence**: from `lab_occ`.
- **Least copies**: a closed set with 1 in front is decomposed in the sense of `fin`, so `fin_passes` gives a least copy. This is where closure is used. The set {2, 3, 7} of `typ_no_least` is not closed.
- **Comparison and agreement**: the least copy of D is the only minimal one, so it has the first name on `minY D`, in every world: with the first indices of the order if it is infinite, and as it stands if the order is finite and the copy fits (`name_inf`, `name_fin`). One comparison of names serves all worlds (`clos_uniform`).
- **Recovery**: every tuple lies in a closed set, so a map that keeps the copies of the patterns of closed sets keeps the copies of all patterns (`clos_carry`); then `lab_recover`.

No part fails. **F** holds because the copy families are among those of `lab`; for n points there are at most 2^(8n³) patterns [hand]. The coefficients do not hurt because ω·m has m + 2 points in its hull.

## 6. Finite subsets of a closed set

1. **Down**: the pattern of a closed set determines all facts about each choice of its points, in all copies in all worlds (`clos_sub`). With `clos_lies` every finite set x gets a complete description: the pattern of its hull and the places of x.
2. **Not back**: the facts about x do not determine the hull. {2} and {3} have the same facts, but no pattern has copies with 2 and 3 at one place (`hull_differs`). So passing from finite sets to closed sets splits the classes of `lab`.
3. **Compared with `names_forgotten`**: the same theorem holds with patterns of closed sets in place of the decomposed ones. `cov D` is a finite list of patterns with chosen places, primitive recursive in D (`cov_primrec`). In every world the minimal copies of D are exactly the chosen parts of the least copies of these patterns (`clos_names`). So `lab` and `clos` name the same points (`clos_same_points`).
4. **Compared with `not_exhausted`**: finitely many patterns of closed sets do not give all copies of a pattern of `lab` either (`clos_not_exhausted`): each place has at most one natural number as a value (`place_nt`).
5. **Compared with `Lies`**: `clos` has `Lies` and not `Types`. `Lies` alone is weak: the trail, an artificial level of `test-content`, meets it (`trail_lies`). Here the added points are the parts of the given ones and nothing else, and the representation theorem fixes the patterns.

## 7. What is missing for a finished level

- **Strength bounds from both sides**: none. No statement here says what the calculus proves or needs.
- **Use in a proof**: none.
- **Moving maps**: none; addition does not move seeds. Nothing here touches row 21 of the blocked list.
- **Constants**: it stays so that points without seeds are constants (`clos_const`).
- An axiom list for the patterns (weak point 1).

Under decision 7 the second way is the representation theorem for an independently specified calculus of finite closed structures. The theorem is there; whether weak point 1 is acceptable is for the coordinator to decide.

## 8. Modules

- `RoadCrossRootMainMeasClosDef`: `Cl`, `Ca`, `cl_iff`, `cl_read`, `hull`, `hull_least`, `exists_hull`, `val_iff`, `cl_ca`, `ca_read`, `ca_no_least`.
- `RoadCrossRootMainMeasClosPat`: `Sh`, `sh_iff`, `CP`, `cp_of_copy`, `cp_typ`, `typ_unique`, `Iso`, `iso_iff`, `least_cp`, `hs`, `in_hull`, `cp_primrec`.
- `RoadCrossRootMainBenchClosDef`: `clos`, `clos_rep`, `clos_passes`, `clos_few`, `clos_types`, `clos_not_types`, `clos_not_omit`, `clos_lies`.
- `RoadCrossRootMainBenchClosSub`: `clos_sub`, `hull_differs`, `cov`, `cp_gen`, `clos_names`, `clos_same_points`, `clos_not_exhausted`, `clos_const`, `clos_moves`, `clos_all`.

Official builds with exit 0: `scratch/build-summary-1.log` to `-6.log`; the last one has all four modules in their final form. `scratch/Ax.lean`, `Ax.log`: 273 declarations, no `sorry`, at most `propext`, `Classical.choice`, `Quot.sound`; no clash of names when imported together with the `RoadCrossRootMainBench*` modules listed there. `scratch/Ex.lean`, `Ex.log`: examples.

## 9. Proposed text for ROADMAP.md

> **Closed sets, one measure** (`clos`, `RoadCrossRootMainBenchClosDef`, `BenchClosSub`) [Lean, not audited]. The patterns are the patterns of the finite sets of points that contain 0, 1 and with each point the parts of its normal form (partial sums, components, partial products, marks). The closure is stated on points only. The copies are exactly the finite closed sets, each a copy of one pattern, and two closed sets have the same pattern iff they are isomorphic for the eight relations, also between worlds (`clos_rep`). The level passes `Level.Passes` for all regular uncountable θ and all well-orders, and has `Few`, `Lies` and common worlds (`clos_all`); `Types` holds for closed sets only. Every finite set lies in a least closed set, computed from names; for Carlson's weaker closure the level passes too, but least closed sets fail (`ca_no_least`). The minimal copies of arbitrary patterns are parts of least copies of finitely many closed sets (`clos_names`). Weak: the class of patterns contains the condition "has a copy along ω"; an axiom list is open. Points without seeds remain constants. No strength, no use in a proof, no moving maps. Note: `lanes/main/agents-2026-12-23/closed-sets/NOTE.md`.
