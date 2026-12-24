# Combined audit, part 4: J-levels and measurable cardinals, iteration along all orders, maps of the index order

23 December 2026, Claude lane (Opus 5.6), second reader. I wrote none of the three lanes. No module, not ROADMAP.md and not the page is changed. Grades as usual: [Lean, scratch] is in `scratch/` here, [hand] is argued only.

## 1. Result

**No definition and no theorem is wrong.** One sentence of ROADMAP.md is wrong, three need a change of words.

| Lane | Definitions | Sentences in ROADMAP.md |
|---|---|---|
| `j-levels` | right; `Rud`, `RudCl`, `J` are those of the source | **wrong**: "whether the condition is exact is open here". It is not exact |
| `plain-iteration` | right, for well-orders and for other orders | change of words: `ConstantNew` is about the identity map only |
| `index-maps` | right | change of words, twice: what makes the map unique (`IndexMaps`); the hypothesis in `NotAll` |

## 2. `j-levels`

**Source, opened** (Schindler and Zeman, draft of 11 September 2006, Definitions 1.1 and 1.6; the old address now redirects to `webapps.math.uci.edu`).

- `Rud`: the six schemata are the same, one for one. The union runs over the first argument, and x ∩ A has one argument, as there.
- `RudCl V U`: the source says U ∪ {U} ∪ values; with projections this is the set of values. The clause "or U itself" would be empty if U were not a set, but every J_α is a set (`kj_sets`).
- `J`: the three clauses of Definition 1.6 are a theorem (`JClauses`), with limit ordinals as indices, as in the source. At other δ Lean gives the last level ω·γ ≤ δ; nothing in the statements uses this.

**`LevelsAgree`** is right. **But ω·δ = δ is not necessary**: J_ω[V] = L_ω[V] for every V, both are V_ω, and ω·ω ≠ ω (`agree_at_omega`, `not_closed`) [Lean, scratch]. The note of the lane says this by hand; the sentence in ROADMAP.md calls the question open. Open is which other δ there are.

**`OneMeasureJ`, `CondensationJ`** are right. `NormalIn` is `NormalFor` with the class M in place of the level. (κ.card)⁺ is the usual κ⁺ also if κ is not a cardinal. For finite κ > 0 the hypothesis fails, and for κ = 0 both V are empty.

**`Measurable`** is the usual notion. `CardinalInterFilter U κ` in mathlib says: a family of fewer than κ sets of U has its intersection in U. The underlying set, the family and κ are in one universe u, the same as the ordinals of `ZFSet.{u}`. Nonprincipal is "no singleton". Uncountable is asked for, which excludes ω.

**`MeasurableIff` hides nothing in `NormalAll`.** Its `inter` is for two sets only, and κ is only an ordinal. That intersections of fewer than κ sets are large, and that κ is a cardinal, are proved (`NormalAll.complete`, `NormalAll.is_card`). V may be a class in the statement, but `sub` makes it a set.

## 3. `plain-iteration`

**`IsIterateAt` is the iterated ultrapower of the literature**, in the form with functions of finitely many variables.

- *Order of the quantifiers.* `LargeN` unfolds to: for almost all x₁, for almost all x₂, …, with x₁ for the smallest index. So κ_a E κ_b for a < b, because for almost all x₁ almost all x₂ are larger. The opposite order would reverse the points. Right.
- *Repetitions.* d and e are any maps into a common increasing tuple, so f and g may use different, repeated or unordered points. Any two tuples have a common increasing one (`common_tuple`). Right.
- *n = 0.* `value` and `onto` give the elements j(x). `eq`, `mem`, `pred` say that j is an embedding for =, E and P.
- *Well-orders.* Equivalent to the definition by successors and limits, for the levels (`IteratesAgree`). *Other orders:* it is the direct limit of the iterates along finite parts, which is the usual definition.

**Empty reasons.**
- `value` with `eq` for f = g makes the values unique, so no clause can be met by a missing or a double value.
- If K₀ is not large in S₀, there is no iterate along a nonempty order at all. If K₀ is empty and large, there is none either [hand].
- "For almost all" asks that the set is an element of S₀. In a poor S₀ neither a set nor its complement need count. This is why existence is claimed for levels only.

**A wrong structure?** For a given S₀ there is none: two structures that satisfy the clauses are isomorphic (`IteratesUniqueAll`). What can differ is the meaning for a poor S₀. Example [Lean, scratch, `Iter4b.lean`]: S₀ = {0, 1, 2, 3} with 0 ∈ 1 ∈ 2 ∈ 3 only, K₀ = 1 = {0}, P = {1}. It is its own iterate in the new sense along every order (`s4_new`), as expected for a principal measure. In the old sense it has no iterate, already along one point, because the constant functions are missing (`s4_old`). So **the two definitions do not agree for every S₀**, not even for finite W. ROADMAP.md says "for these levels", which is right.

**`ConstantNew`** says that L_δ[V] with the *identity* is no iterate. The sentence in ROADMAP.md says "a level is never its own iterate", for any map. That is true for limit δ, but it was not proved. Proof [Lean, scratch, `never_itself`]: j(K) is in V, so κ_a ∈ j(K) ⊆ κ, κ_a = η < κ; j increases on κ, so j(η) ≥ η; but j(η) ∈ κ_a = η.

## 4. `index-maps`

- **`IndexMaps`**: right. Unique is the map that sends *the value of f at the points to the value of f at the moved points*. ROADMAP.md says "respects the maps and the points", which is less: a function with i∘j = j' and i(κ_a) = κ'_σ(a) is free on all other elements of N. For isomorphisms (`IteratesUniqueAll`, `IndexAut`) the short words are right, since an isomorphism keeps values. Whether they are enough for embeddings for =, E, P alone I did not decide.
- **`IndexSigma`**: right, both directions, also for ∃ before a bounded formula. **`IndexAll`**: right; the cofinalities are compared as cardinals.
- **`NotAll`**: right, but it begins "for each V that is normal on κ for L_δ[V]". If there is no such V, it says nothing. It is not empty if κ has a normal measure on all subsets: then for some δ, along every nonempty order, there is an iterate whose map is not elementary (`not_all_real`) [Lean, scratch]. It is about the map L_δ[V] → N, which is the index map of ∅ → W.
- **`RationalShift`**: right. "Fixes the image" means each element of it.
- **`CriticalPoint`**: right. The second clause is exactly "every element of κ_a is the image of an element of K_a".
- **`WfOmegaOne`**: the statement is the one that is meant. N is in the universe u+1 because L_δ[V] is, so this is no restriction. The iterates exist, so nothing is empty. W runs over the well-orders that are sets. The same holds for well-orders in any universe, for example the class of all ordinals (`wf_any`) [Lean, scratch].
- **`ExistFinite`**: right. The second hypothesis is about all index maps between iterates along finite orders, and the levels satisfy both hypotheses (`ExistLarge`).

## 5. Sentences for ROADMAP.md

Each old text occurs exactly once in the current file.

1. **Wrong.** Old: "(`LevelsAgree`; not at d + ω for V = ∅, ω·d = d > 0, `levels_differ`; whether the condition is exact is open here)"
   New: "(`LevelsAgree`; not at d + ω for V = ∅, ω·d = d > 0, `levels_differ`; the condition is not necessary, since the levels agree at ω; for which other δ they agree is open here)"
2. Words. Old: "a level is never its own iterate along a nonempty order (`ConstantNew`) [Lean, the definition read by the main thread, not audited;"
   New: "a level with the identity map is never its own iterate along a nonempty order (`ConstantNew`; for limit δ with no other map either, `never_itself` in the scratch files of audit C4) [Lean, audit C4;"
3. Words. Old: "An increasing map σ : W → W' gives exactly one map of the iterates that respects the maps and the points, for every structure (`IndexMaps`);"
   New: "An increasing map σ : W → W' gives exactly one map of the iterates that sends the value of each function at points κ_b to its value at the points κ_σ(b), for every structure (`IndexMaps`);"
4. Words. Old: "and for some δ with ω^δ = δ not all (`NotAll`)."
   New: "and for some δ with ω^δ = δ not all, for each V that is normal on κ for L_δ[V] (`NotAll`)."
5. Grade. Old: "at ω there is the ultrafilter but no normal measure, `OmegaDiffers`) [Lean, definitions read by the main thread, not audited;"
   New: "at ω there is the ultrafilter but no normal measure, `OmegaDiffers`) [Lean, audit C4;"
6. Grade. Old: "(`ExistFinite`) [Lean, not audited; `lanes/main/agents-2026-12-23/index-maps/NOTE.md`]"
   New: "(`ExistFinite`) [Lean, audit C4; `lanes/main/agents-2026-12-23/index-maps/NOTE.md`]"

The page `stage-3/EXPOSITION.md` uses J_δ = L_δ only for ω^δ = δ. That is right and needs no change.

## 6. Checked in Lean

`scratch/`: `J4.lean`, `Iter4.lean`, `Iter4b.lean`, `Idx4.lean`, each with exit 0. `Idx4.lean` also matches 21 statements with their proofs and prints the axioms of 22 theorems of the lanes: only propext, Classical.choice, Quot.sound.

## 7. Not checked

- The proofs, beyond what Lean checks; I read statements and definitions.
- `Bounded`, `Def`, `L`, `Sat`, `NormalFor`: taken from earlier audits of the plain files.
- `IndexCompose`, `IndexAut`, `SystemMaps`, `StartSigma`, `NotInRange`, `WfCountable`, `ExistLarge`: read, no separate test, and not in the axiom list here (the lane's own log has them).
- The list of conditions for existence along finite orders in the `index-maps` note, section 4, which is by hand there.
- The literature on iteration along orders that are not well-orders: compared from memory, no source opened.
