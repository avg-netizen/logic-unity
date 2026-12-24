# least-std: least copies by names are the least copies of `rep S`

24 December 2026, Claude (Opus 5.6), subagent. Module `lean/LogicUnity/CrossRepo/RoadWeakBaseLstStd.lean`, namespace `WeakBase.Lst`. Point 3 of `../audit-combined-19/NOTE.md`. Nobody but the author has read it.

**Answer.** On the model ℕ, for ω·ξ over ω + Y and for ξ ↦ β + ξ, "c is the least copy of the closed tuple y" (`LeastM`, `LeastB`) says: c names the least copy (`LeastCopy`) of the pattern of y.

## 1. What is not covered

1. Only the worlds with names: ω^(ω + κ) for ω·ξ, ω^κ for β + ξ with β < ω^κ, κ countable.
2. Two theorems start from a closed tuple y and a pattern P of which y names a copy; `patM_of` and `patB_of` give P for each y. Which number (datum) belongs to which P is not said, and P has no program here.
3. The function in `LeaFM` and the set in `CmpAtM` are not compared with a program for `rep S`.
4. The empty pattern has the empty copy, but the empty tuple is not closed by names. So `leastM_self` and `leastB_self` ask for a pattern with at least one place.

## 2. Theorems

Y = (D, L) is a linear order on a set of numbers with rank function φ and order type κ (`Rk`), so a well-order. `Nam … c d`: c is a list of names of the points d.

| Theorem | Content |
|---|---|
| `patM_of`, `patB_of` | the values of a closed tuple y are a copy of a pattern P |
| `copM_level`, `copB_level` | y closed and a name of a copy of P: c is a copy of y iff c names a copy of P. That c is closed is not assumed (in `copM_true`, `copB_true` it is) |
| **`leastM_true`, `leastB_true`** | the same hypothesis: c is the least copy of y iff c names the least copy of P |
| `leastM_self`, `leastB_self` | a copy of P with the name c is the least one iff c is the least copy of itself |

*Proof.* Once for both maps (`cop_core`, `least_core`), from the family `Omr.Sys`. A copy of y has the datum of y, so it is closed and its values are isomorphic to those of y; with `copy_of_iso` they are a copy of P. Conversely a copy of P is a finite closed set isomorphic to the values of y (`copyE_closed`, `rep_iso`). "At no place above" for names is ≤ for the values (`Sys.abv_iff`), and every tuple of points has names (`Sys.pn_ex`).

`leaM_true` and `leaT_true` do not give this in a few lines: they speak of m points with a type, and y would have to be read as a list of its own points.

## 3. Checks

Official build of the module: exit 0. Axioms of the eight theorems: propext, Classical.choice, Quot.sound (`scratch/Ax.lean`). Kernel replay: exit 0. No `sorry`, no `native_decide`.

## 4. Suggested text

**ROADMAP-DETAILS.md**, old (once):
> These worlds are the ones with a countable κ, and β has the same value in both

new:
> These worlds are the ones with a countable κ, and β has the same value in both; there least copies are the least copies of `rep S`, too (`Lst.leastM_true`, `Lst.leastB_true`) [Lean, no second reader, `lanes/main/agents-2026-12-23/least-std/NOTE.md`]

On the page `lanes/main/weak-base/EXPOSITION.md`, section 4, the two names are entered with †.
