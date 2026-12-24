# finite-formulas-2: one formula for all models: comparator, scripts, sources, the order of sources, the canonical form

Claude (Opus 5.6), 24 December 2026. Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseFos{List,Not,Scr,Can}.lean`, namespace `LogicUnity.CrossRepo.WeakBase.Uni`, on the general method of `RoadWeakBaseLinDfn` (finite-linear). All of it [Lean, not audited].

## 0. Weak or missing

* These are parts. The sentence on descending sequences is not here: it needs also the trees, `Emb`, KT(Σ) (finite-linear) and the rows, the print and the parser (finite-formulas).
* **Values that the clauses do not fix.** `wsh`, `whi`, `wtg` are chosen by `map_ex`, whose clauses speak only of 0 and of `cons a w`. A number that is not a list, such as 4, has no clause, so the value there is not fixed. I give no formula for these three functions, nor for `wjoin` and `cps`, on such numbers. The formulas are for the values on `app w 0`, which is a list for every w. This is enough: `pwW x` and `digs d i s` are lists for all numbers (`wl_pwW`, `wl_digs`), so `pwW`, `dig`, `digs`, `rea` and `can` have formulas without any restriction.
* All other functions named below are fixed by their clauses, on all numbers.
* Only functions that occur in the statements have formulas. The functions and predicates that occur only in proofs (`od`, `lT`, `HP`, `Rd`, `Leg`, `oc`, `skel`, …) have none.
* The models are those of the lowest universe (`Model.{0}`), as in `RoadWeakBaseLinDfn`.

## 1. Results

| Module | Formulas for |
|---|---|
| `RoadWeakBaseFosList` | `app`, `nth`, `leng`, `mns`, `src`; the tactic `dfr` |
| `RoadWeakBaseFosNot` | `cO`, `cN`, `ins`, `ad`, `mp`; `cE`, `cC`; `ST cE`, `son`, `sadd`, `smul` |
| `RoadWeakBaseFosScr` | `lv`, `sl`, `sn`, `cf`, `items`, `stp`, `fold`, `proc`, `rd`; `sm`, `cp`, `cpl`; `sA`, `sh`, `shl`; **`dsLt`** for the order of sources |
| `RoadWeakBaseFosCan` | the words (see 0), `pwW`, `dig`, `digs`; `ldg`, `clp`, `tid`, `tidl`; `rai`, `mov`, `rais`, `rea`, `real`; **`dcan`** |

A member `dF` of `DfF` holds a formula and the proof that in every model of RCA₀ it defines the graph of F, without parameters. `dsLt` and `dcan` give, as theorems (`scratch/FosAx.lean`: `sLt_one`, `can_one`, `sh_one`): there is one formula φ with two free variables such that, in every model of RCA₀, φ(p, q) holds iff `sLt p q`; the same for y = `can p` and y = `sh p`.

## 2. Method

* No formula is written by hand. A composition is one line with `dfr`. A recursion needs its clause, the fact that the function is a function of the model, and the fact that the clause uses the function only at smaller codes; all three were already proved with the existence theorems.
* Two functions defined together (`cE`, `cC`; `cp`, `cpl`; `sh`, `shl`; `tid`, `tidl`; `rea`, `real`) are treated as one function with a pair as value.
* `DfF.recS`: recursion on scripts with a parameter; it covers `lv`, `sl`, `sn`, `cf`, `items`, `sm`. `dmap`: a function on letters applied to a list.
* `dfr` is `dff` with unification that unfolds no definitions. `dff` ran into the heartbeat limit for functions with the values <, ≡, >.

## 3. Checks

Official build of all four modules without errors. Kernel replay of the four modules: exit 0 (`scratch/replay.log`). Axioms of `sLt_one`, `can_one`, `sh_one` and six members: only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

## 4. Suggested text for ROADMAP-DETAILS.md

> **Formulas for the order of sources and the canonical form** (`RoadWeakBaseFos{List,Not,Scr,Can}`) [Lean, not audited]: the comparator, the scripts with `process` and `read`, the expression and the tree of a source, the order of sources and the canonical form are each defined by one formula without parameters in all models of RCA₀. Five functions on words have a formula only for lists, because their clauses fix no value elsewhere; the canonical form has no such restriction.
