# terms: stopped after the first lemma

## Not done

A safeguard stopped the agent while it was writing the next module, the general calculus with a finite list F of functions. The notice gave no
category. That module does not exist, and nothing of it was tried again. So **none of the four questions of the task is answered here**:

1. The general setting (patterns with order, points and the graphs of F) is not defined in Lean.
2. Recovery at the elements named by terms, and whether these are the values of least copies: open here.
3. A condition on F for the other four parts, and examples for and against: open here.
4. What such a calculus sees of the measure beyond the order type of I: open here.

The four earlier calculi (limits; sums; sums with a set X; sums with 1 and x·ω) keep their separate proofs. Nothing here replaces them.

## What holds [Lean]

Setting: V is a normal measure on κ for the functions in L_δ[V] (`NormalAt`, δ ample), M_I is the iterate along a linear order I, `KI I` the image
of κ in M_I, `kmap σ` the map from an increasing σ : I → J.

* `kmap_shift`: if σ, τ : I → J are increasing and σ(i) ≤ τ(i) for all i, then kmap σ x ≤ kmap τ x for every x in `KI I`. I and J are arbitrary
  linear orders. Neither well-foundedness of the iterates nor countable completeness of V outside L_δ[V] is assumed.
* `Measured.shift`: the same for each structure with a measure (`Measured`) on a well-order, with definable choice and constants.
* `inner_choice`, `inner_const`: the structure of the functions κⁿ → κ in L_δ[V] has definable choice and constants.
* `knm_onto`: every element of `KI I` has a name in this structure.

`kmap_shift` compares two images of one element. It says nothing about patterns, copies or computability.

| Theorem | Module |
|---|---|
| `Measured.no_drop`, `press_all`, `tuple_up`, `shift` | `RoadCrossRootMainMeasTermShift` |
| `fn_of_sfun`, `inner_const`, `inner_choice`, `knm_onto`, `kmap_shift` | `RoadCrossRootMainMeasTermIter` |

Axioms: `scratch/Ax.lean`.

## Proposed text for ROADMAP.md

> One theorem for all calculi with finitely many functions from L_δ[V] is open; the attempt was stopped by a safeguard (blocked list). Done before the
> stop: moving the indices up moves every element below the image of κ up, for all linear index orders and without well-foundedness (`kmap_shift`).
