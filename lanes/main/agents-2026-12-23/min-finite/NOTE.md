# min-finite: finitely many minimal copies in every model of RCA₀, and the notions on ℕ

24 December 2026, Claude (Opus 5.6), subagent. Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseMif{List,Fun,Std,Sen}.lean`, namespaces `LogicUnity.CrossRepo.WeakBase.Mif` and, for ℕ, `LogicUnity.CrossRepo.WeakBase.Std`. No existing module was changed.

## 1. Weak or missing

1. **The bound is only a bound.** b(n) comes from the pigeonhole principle of `clos-rest` and is far from the true number. Nothing is said about how many minimal copies there are.
2. **The step from `clos-rest` is short.** `low_ex` and `bst_min` were there. New is that the least copies of all small closed patterns can be collected without BΣ⁰₂ (section 2).
3. **`idx_fun` is for infinite orders only**: it assumes increasing m-tuples for every m (`InfO`). For an order without them the list exists for each pattern (`min_list`), but there is no statement with one function. That an unbounded domain has such tuples is not stated.
4. **One function along a given well-order X other than ω:** for all X together this is ACA₀ (`lisF_iff`). Not proved: that RCA₀ gives it for each X whose first ω elements are given as a sequence. With `idx_fun` it should follow [hand].
5. `lisF_iff` is not new in content: the first entry of a list is a minimal copy, so it reduces to `minFun_iff`, and that to `ca_iff_closD`.
6. `fin_true` on ℕ is for countable X and is weaker than the known statements for all orders (`clos_names`). It is there to compare the notions, not as a result.
7. **ℕ side:** the comparison is for the names over a countable linear order that is coded in ℕ. `ord_zero`, `ord_init`, `ord_lim` and the copies with given seeds (`SdC`) are not compared; `succ_type` compares the clause for a greatest element with `type_nor`.
8. The derivations exist by the completeness theorem; none is written down. No second reader. Points of iterates, moving maps and functions F on κ do not occur.

## 2. On paper first: what is used

"Pattern": any table D of the relations on n > 0 places, closed or not; n may be nonstandard. X is a well-order of the model, or only a good order: for each m, if there is an increasing m-tuple, there is a least one.

**No well-quasi-order and no compactness is needed.** The finiteness is that of the closed patterns below a bound.

* By `low_ex` there is b, depending on n only, such that below each copy of D there is a part, at n places s, of a copy of a closed pattern E, with (E, s) < b.
* Let d be a minimal copy. The part below d is d itself. Replace the copy of E by the least copy: its part at s is a copy of D and not above d, so again d. So **each minimal copy is the part at s of the least copy of E for some (E, s) < b** (`min_pick`), and there are at most b of them.
* Which (E, s) give minimal copies is decided by comparing canonical copies along ω. It is a bounded search (`min_iff_pick`).

**The doubtful step** is to collect the least copies of all E < b in one list. "y is the least copy of E" is a Π⁰₁ condition, so this looks like BΣ⁰₂, which RCA₀ does not prove. It is avoided:
* Let M be the largest number ≤ b such that X has an increasing M-tuple. It exists by the least number principle for Π⁰₁ (`top_tup`).
* Let t be the least increasing M-tuple. This is one tuple, not one for each E.
* A closed pattern E < b that occurs has at most M seeds, and its least copy is its canonical copy along ω with the seed i replaced by t(i). With t as a parameter this is a bounded condition (`ren_lea`), so BΣ⁰₁ is enough.

So RCA₀ suffices, for one pattern along every good order and for all patterns by one function along ω. **For one function along each well-order ACA₀ is needed and suffices.**

**One index list for all infinite orders.** If X has increasing m-tuples for all m, every closed pattern occurs, and the search does not depend on X. So one function J gives for each D pairs (E, s) such that the minimal copies along X are the parts at s of the least copies of the E (`idx_fun`). This is `clos_names` in a model.

## 3. Definitions

* `MinD D' L D d` (`ClrMin` 27, from `clos-rest`): d is a copy of D, and every copy c' with c'(p) ≤ d(p) at all places p is d.
* `Bnd n b`, `Pck` (`ClrMin`): b is the bound of `low_ex` for n places; `Pck n s y d`: d is the sequence of the n entries of y at the places s.
* `LisD D' L D s` (`MifList` 118): the entries of s are exactly the minimal copies of D along (D', L).
* `InfO D' L` (`MifFun` 23): for every m there is an increasing m-tuple.
* `LisI D' L D s` (`MifFun` 25): the entries of s are pairs (E, s'), and d is a minimal copy of D iff d is the part at s' of the least copy of E for one of them.
* `LisF` (`MifFun` 91): along every well-order there is a function F of the model such that F(D) is a `LisD` list for every D with n > 0.
* `Cod X c D' L` (`ClosTrue`): the numbers c(x) for x in X are the set D', and L is the graph of their order.

## 4. Theorems

In every model of RCA₀, numbers possibly nonstandard:

| Theorem | Place | Content |
|---|---|---|
| `min_iff_pick` | `MifList` 54 | the minimal copies are the parts of least copies found by the bounded search |
| `top_tup` | `MifList` 69 | one least tuple that is as long as any increasing tuple with at most b entries |
| `ren_lea` | `MifList` 88 | the least copies are the canonical ones renamed by this tuple |
| **`min_list`** | `MifList` 121 | good order, D with n > 0 places, `Bnd n b`: there is a sequence with at most b entries, whose entries are exactly the minimal copies of D |
| **`good_iff_min`** | `MifList` 199 | linear order: every pattern with a copy has a minimal copy ⇔ the order is good |
| **`idx_fun`** | `MifFun` 64 | one function J, independent of the order, is right along all good orders with `InfO` |
| **`om_list`** | `MifFun` 71 | along ω one function gives the lists for all patterns |
| **`lisF_iff`** | `MifFun` 94 | `LisF` ⇔ ACA₀ |

In the model ℕ, X coded by `Cod X c D' L`:

| Theorem | Place | Content |
|---|---|---|
| **`minD_true`** | `MifStd` 39 | `MinD` is `Minimal (CopN P)`, for the pattern P with the same relations |
| `fin_true` | `MifStd` 57 | X a well-order: the set of minimal copies of P is finite |
| **`any_true`** | `MifStd` 70 | the statement of `AnyMin` along (D', L) ⇔ X is a well-order; proved from `minimal_nor` |
| `cod_nor` | `MifStd` 84 | the names of the model with their order are `Nor X` |
| **`iso_true`** | `MifStd` 89 | `Iso` between two coded orders ⇔ they are isomorphic |
| `succ_nor` | `MifStd` 135 | z greatest in X: `ord_succ` gives N(X) ≅ N(∅) ×ₗ N(X∖{z}) |
| `succ_type` | `MifStd` 143 | so the type of N(X) is type N(X∖{z}) · ω^(ω^ω), in agreement with `type_nor` |

## 5. The sentences

`finX` (`MifSen` 100) is the conjunction of five parts, each with a meaning theorem.

| Part | Line | Meaning theorem | Content |
|---|---|---|---|
| `listX` | 50 | `tru_list` | for every n > 0 a bound b, before the pattern and the well-order; then a list with at most b entries |
| `goodMinX` | 52 | `tru_goodMin` | minimal copies exactly along good orders |
| `omLX` | 54 | `tru_omL` | one function along ω |
| `idxX` | 55 | `tru_idx` | one index function for all infinite well-orders |
| `rangeX ⟺ lisFX` | 56 | `tru_lisF` | ACA₀ ⇔ one function along each well-order |

**`finX_prv`** (102): `Prv RCA finSent`. **`every_prv`** (105): `Prv RCA everySent`, where `everySent` is `wholeSent` and `finSent` in one.

## 6. Checks

* Official build of the four modules: completed, no warnings in them (`scratch/build-summary.log`).
* Axioms: `propext`, `Classical.choice`, `Quot.sound` for all 156 declarations of the four modules (`scratch/Ax.lean`, `Ax.log`). No `sorry`.
* Kernel replay with leanchecker: four modules, all accepted (`scratch/kernel.log`).
* A second reader has to look at `LisD`, `LisI`, `InfO`, `LisF`, `Bnd`, and at the statements of the `tru_…` theorems.

## 7. Suggested text

Each old text occurs exactly once in its file (`scratch/quotes.py`).

**ROADMAP.md**, row "3. One measure: calculi". Old:

> minimal elements in all sets of copies of such patterns [Lean, no second reader, N:clos-rest].

New:

> minimal elements in all sets of copies of such patterns [Lean, no second reader, N:clos-rest]. A fourth part, also derivable (`finX_prv`; all in one: `every_prv`): each pattern, closed or not, has only finitely many minimal copies along every well-order, at most b(n) for n places, and along ω one function lists them [Lean, no second reader, N:min-finite].

**ROADMAP-DETAILS.md**, one place. Old:

> and three equivalences with ACA₀ (`any_iff`, `any1_iff`, `minFun_iff`))

New:

> and three equivalences with ACA₀ (`any_iff`, `any1_iff`, `minFun_iff`); a further sentence `finSent`, derivable by `finX_prv` [Lean, `RoadWeakBaseMif*`, `lanes/main/agents-2026-12-23/min-finite/NOTE.md`, no second reader], says: along every well-order each pattern, closed or not, has a coded list of all its minimal copies, with a bound that depends on the number of places only (`min_list`); along ω one function gives these lists (`om_list`); one function, the same for all infinite well-orders, gives them as parts of least copies of closed patterns (`idx_fun`); every pattern with a copy has a minimal copy exactly along good orders (`good_iff_min`); and one function to the lists along each well-order is equivalent to ACA₀ (`lisF_iff`); on ℕ, minimal copies and isomorphisms are the usual ones (`minD_true`, `iso_true`))

**lanes/main/stage-3/EXPOSITION.md**, section on strength. Old:

> but that each copy has a minimal copy below it still holds in every model of RCA₀ [`WeakBase.Clr.min_ex`].

New:

> but that each copy has a minimal copy below it, and that each such pattern has only finitely many minimal copies along a well-order, still holds in every model of RCA₀ [`WeakBase.Clr.min_ex`, `WeakBase.Mif.min_list`].

