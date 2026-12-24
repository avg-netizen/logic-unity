# clos-rest: given seeds, patterns that are not closed, and the order of the names, in RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseClr{Dio,Blk,Red,Sho,Hul,Min,Any,See,Ord,Sen}.lean`, namespace `LogicUnity.CrossRepo.WeakBase.Clr`. No existing module was changed.

## 1. Weak or missing

1. **One of the three forms for patterns that are not closed is not new in content.** "One function to minimal copies along every well-order ⇔ ACA₀" (`minFun_iff`) is `ca_iff_closD` again: for a closed pattern the minimal copy is the least one.
2. **The equivalence for sets of copies is a new statement, but its proof goes through `wo_iff`.** The pattern "x is not 0 and not indecomposable" has an order-copy of N(X) without 0 among its copies. So sets of copies are as bad as sets of names.
3. **Minimal copies: only existence and a function along ω.** Not proved: that a pattern has finitely many minimal copies, a list of all of them, anything along linear orders that are not well-orders, or whether RCA₀ gives one function along a given X whose first ω elements are known.
4. **Given seeds: closed patterns only.** For a pattern that is not closed the seeds of the terms inside a name are not fixed by the seed places, and there is no statement.
5. **The order type is given by three clauses, not by one theorem.** RCA₀ has no ordinals here. The clauses are those of a recursion for ω^(ω^ω·(1+α)), but it is not proved that they determine the order. "N(n) is N(∅) to the power n+1" for nonstandard n is not stated: it would need a sequence of isomorphisms.
6. In the sentence the equivalence for one place is about all patterns with one place together (`any1X`). That one named pattern is enough (`one_iff`) is proved in the models only.
7. The derivations exist by the completeness theorem (`prv_iff`); none is written down.
8. No theorem compares `MinD`, `Iso`, `SdC` on ℕ with the notions of the ordinal side (`minimal_nor`, `type_nor`). `copD_true` does it for the copies.
9. The bounds are far from sharp; they come from the pigeonhole principle.
10. No second reader. Points of iterates, moving maps and functions F on κ do not occur.

## 2. On paper first: which statement is new

"Pattern" here: any table D of the relations on n places, without the conditions `AxD`. A copy is an increasing tuple of names with this table (`CopD`). `min_iff` and `ca_iff_closD` are about closed patterns.

| Form | Strength over RCA₀ | Relation to the known ones |
|---|---|---|
| Below every copy of D there is a minimal copy, for all D and all well-orders | provable | new; for closed D it is `leaD_ex` |
| One function gives a minimal copy of every D, along ω | provable | new; for closed D it is `can_fun` |
| One function gives a minimal copy of every D, along each well-order | ACA₀ | reduces to `ca_iff_closD` |
| Every nonempty set of copies of D has a minimal element, all D | ACA₀ | new; for closed D it is BΣ⁰₂ (`min_iff`) |
| The same for one fixed D | ACA₀ for "x is decomposable" | new; for one closed D the roadmap has "RCA₀ is enough [hand]" |

**Why the first form is provable.** The names in a copy can be long, and a minimal copy cannot be found by going down. Instead:
* `short_ex`: below each copy there is one whose names have at most b1 terms with at most b2 exponents; b1 and b2 depend on n only. A term that occurs often can be thinned out in all names at once: by simultaneous approximation (`shrink_num`) the numbers of its occurrences have smaller numbers with the same order and the same sums.
* `hull_few`: the closed set of n such names has a size bounded in n.
* So each copy lies above a part of the least copy of one of finitely many closed patterns E. Least copies compare as their canonical copies along ω (`agree_names`). A minimal one among finitely many is found by bounded search.

**Why the fourth needs ACA₀.** From a descending sequence in N(X) take the values that are larger, as numbers, than all earlier ones. They form a set without a least element (`wo_of_min`). Then x ↦ x + 1 leads into the copies of "x is decomposable".

## 3. Definitions

* `MinD D' L D c` (`ClrMin` 27): c is a copy of D along (D', L), and every copy c' with c'(p) ≤ c(p) at all places p is c.
* `AnyMin`, `OneMin P` (`ClrAny` 66, 70): every nonempty set C of the model whose elements are copies has an element c such that each c' in C with c' ≤ c at all places is c; for all D, for P.
* `MinFun` (`ClrAny` 246): along every well-order there is a function F of the model with `MinD … D (F D)` for each D with n > 0 that has a copy.
* `SdC D' L D m e t c` (`ClrSee` 23): c is a copy of D, and at the place e(i) it has the name of the seed t(i), for i < m. e is the list of seed places (`SdL`; every D has one, `sdN_ex`).
* `Iso D L E M F` (`ClrOrd` 26): F is a function of the model, a bijection of D onto E that keeps the order both ways. `PrD`, `PrL` (28, 29): pairs, ordered by the first place first.

## 4. Theorems

In every model of RCA₀, numbers possibly nonstandard. (D', L) is a linear order, a well-order where this is said.

| Theorem | Place | Content |
|---|---|---|
| `shrink_num` | `ClrDio` 125 | smaller numbers with the same order and the same sums |
| `red_ex` | `ClrRed` 174 | short lists, relations kept |
| `short_ex` | `ClrSho` 239 | short names, relations kept both ways, no name larger |
| `hull_few` | `ClrHul` 100 | the closed set of n short names is small |
| `low_ex` | `ClrMin` 66 | below each copy there is a part of a copy of a small closed pattern |
| **`min_ex`** | `ClrMin` 215 | well-order: below every copy of D, n > 0, there is a minimal copy |
| **`min_fun`** | `ClrMin` 269 | along ω one function gives minimal copies |
| **`any_iff`** | `ClrAny` 235 | `AnyMin` ⇔ ACA₀ |
| **`one_iff`** | `ClrAny` 240 | there is a P with one place, whose copies are the names with at least two terms, with `OneMin P` ⇔ ACA₀ |
| `minFun_iff` | `ClrAny` 254 | `MinFun` ⇔ ACA₀ |
| **`seed_least`** | `ClrSee` 47 | D closed, t an increasing m-tuple: among the copies of D with the seeds t there is a least one; no well-order needed |
| `ord_zero` | `ClrOrd` 49 | N(∅) ≅ ω^(ω^ω), as `Pw (Pw ω)` |
| **`ord_succ`** | `ClrOrd` 142 | z greatest in X: N(X) ≅ N(X∖{z})·N(∅) |
| `ord_init`, `ord_lim` | `ClrOrd` 74, 111 | the names over the elements below s are an initial part of N(X); without a greatest element N(X) is the union of these parts |
| **`rest_prv`** | `ClrSen` 199 | `Prv RCA restSent` |
| **`whole_prv`** | `ClrSen` 203 | `Prv RCA wholeSent`; `wholeSent` is `fullSent` and `restSent` in one |

## 5. The sentence

`restX` (`ClrSen` 197) is the conjunction of ten parts, in the calculus of `RoadWeakBaseSenClo`. Each has a meaning theorem.

| Part | Lines | Meaning theorem | Content |
|---|---|---|---|
| `seedX` | 77 | `tru_seed` | least copy with given seeds |
| `lowX` | 80 | `tru_low` | minimal copy below each copy |
| `omX` | 83 | `tru_om` | one function along ω |
| `zeroX`, `succX`, `initX`, `limX` | 85–93 | `tru_zero`, `tru_succ`, `tru_init`, `tru_lim` | the clauses for the order of the names |
| `rangeX ⟺ anyX` | 96 | `tru_any` | ACA₀ ⇔ sets of copies have minimal elements |
| `rangeX ⟺ any1X` | 99 | `tru_any1` | the same for patterns with one place |
| `rangeX ⟺ minFunX` | 102 | `tru_minFun` | ACA₀ ⇔ one function along each well-order |

A class with a number as parameter ("the elements below s") is written with a set variable D₀ and the condition that D₀ consists of these elements; `tru_succ`, `tru_init`, `tru_lim` show that this is the same.

## 6. Checks

* Official build of `RoadWeakBaseClrSen` with all ten modules: completed, no warnings in them (`scratch/build-summary.log`).
* Axioms: `propext`, `Classical.choice`, `Quot.sound` for all 383 declarations of the ten modules (`scratch/Ax.lean`, `Ax.log`). No `sorry`.
* Kernel replay with leanchecker: ten modules, all accepted (`scratch/kernel.log`).
* These checks say nothing about whether the definitions are the intended ones; that is what a second reader must look at: `MinD`, `AnyMin`, `OneMin`, `MinFun`, `SdC`, `Iso`, `PrD`, `PrL`, and the statements of the `tru_…` theorems.

## 7. Suggested text

Each old text occurs exactly once in its file (`scratch/quotes.py`).

**ROADMAP.md**, row "3. One measure: calculi". Old:

> Not in it: a copy with given seeds, minimal copies of patterns that are not closed, the order type of the names, points of iterates.

New:

> A third part, also derivable (`rest_prv`; all in one: `whole_prv`): the least copy with given seeds; for patterns that need not be closed, a minimal copy below each copy; the order of the names by recursion on X; and, equivalent to ACA₀, minimal elements in all sets of copies of such patterns [Lean, no second reader, N:clos-rest]. Not in it: points of iterates.

**ROADMAP-DETAILS.md**, two places. Old:

> minimal elements of all sets of copies, for all patterns, to BΣ⁰₂ (for one fixed pattern RCA₀ is enough [hand])

New:

> minimal elements of all sets of copies, for all closed patterns, to BΣ⁰₂ (for one fixed closed pattern RCA₀ is enough [hand]), for patterns that need not be closed to ACA₀, already for the one pattern "x is not 0 and not indecomposable" (`any_iff`, `one_iff`)

Old:

> a copy with given seeds (`closed_of_ax`) is in neither)

New:

> a copy with given seeds is in neither, but in `restSent`, derivable by `rest_prv` [Lean, `RoadWeakBaseClr*`, `lanes/main/agents-2026-12-23/clos-rest/NOTE.md`, no second reader], with these parts: for given seeds there is a least copy (`seed_least`); along every well-order each copy of a pattern, closed or not, has a minimal copy below it (`min_ex`), along ω by one function (`min_fun`); N(∅) ≅ ω^(ω^ω), N(X+1) ≅ N(X)·N(∅), and N(X) is the union of the N(X↾s) if X has no greatest element (`ord_zero`, `ord_succ`, `ord_init`, `ord_lim`); and three equivalences with ACA₀ (`any_iff`, `any1_iff`, `minFun_iff`))

**lanes/main/stage-3/EXPOSITION.md**, section on strength. Old:

> that every nonempty set of copies of a pattern has a minimal element is equivalent to the collection principle BΣ⁰₂ [`WeakBase.min_iff`].

New:

> that every nonempty set of copies of a pattern has a minimal element is equivalent to the collection principle BΣ⁰₂ [`WeakBase.min_iff`]. Here patterns are closed. For parts of closed patterns the last statement is equivalent to ACA₀, even for the single pattern "x is a sum of two smaller ordinals" [`WeakBase.Clr.any_iff`, `WeakBase.Clr.one_iff`]; but that each copy has a minimal copy below it still holds in every model of RCA₀ [`WeakBase.Clr.min_ex`].
