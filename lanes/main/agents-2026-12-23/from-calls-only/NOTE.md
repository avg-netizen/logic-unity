# CROSS-ROOT: can the stand-in be found from the calls alone?

24 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-from-calls-only`. Modules `RoadCrossRootCallsOnly` (systems in general), `RoadCrossRootCallsOnlyTapes` (names and tapes). No safeguard stop in this target.

## Missing

* **Nothing here answers the main question.** The negative result is about one system made for the purpose, not about tapes. It does not say that the answer for tapes is no.
* **The statement that is missing for tapes** is `LimitStep`: one program that finds, from a valid limit tape of rank below H and a name of the rank of one entry, a name of the rank of the tape. It is open, and it is equivalent to `MainQuestion`, so it is a sharper form and not a step forward.
* The plain sufficient condition on patterns (`TapePatterns`) is not known for tapes: I found no theorem in the library that gives it. Whether it can hold at all, and whether it follows from `MainQuestion`, was not looked at.
* For `OrdC` the negative result has the hypothesis `NamesC`. For the chain cones and `OrdK` it has none.

## 1. The setting

The library had no notion that fits (`WindowMachine`, `RoadCrossRootTreeSearch.Machine` are other things). New: `Calls α`, a computable kind for each element, the five cases of the rules for tapes, and computable calls. `Calls.Rank` is `HasRankRaw` for such a system. The valid tapes are an example (`tapes`, `tapes_rank`).

## 2. The answer: no program, already for ranks ≤ ω·2

One fixed system `halt` on pairs of numbers [Lean]:

| element | rule | rank |
|---|---|---|
| (0,n) | zero, or successor of (0,n-1) | n |
| (1,0) | limit of (0,m) | ω |
| (1,n+1) | successor of (1,n) | ω+n+1 |
| (e+2,k) | limit; entry m is (0,m) as long as program e runs, and (1,m) once it has ended within m steps | ω if e never ends, ω·2 if it ends |

* **`no_program`**: no partial recursive function gives a name of the rank for every element. The names are arbitrary; it is only asked that a program tells the names of ω from those of ω·2.
* **What is given to the program**: the system is fixed, only the element varies. So the program may even know the definition of the system. With the system as a further input the claim is weaker and follows.
* All ranks are ≤ ω·2 (`halt_ranked`). The sequences increase strictly (`halt_strict`), and calls lead from each entry to the one before (`halt_nested`). So these two properties do not help either.
* ω·2 is the least possible bound: for ranks below ω·2 a program exists in every system whose limits have limit ranks (`names_below`).

With the names of the library [Lean]: `no_names`; **`no_finder`**: no program finds a tape of the same rank in a class whose names are known (`no_finder_cone`, `no_finder_ordK`; `no_finder_ordC` under `NamesC`). That such a tape exists is known for every element (`tape_exists`).

## 3. What it means

A positive answer for tapes must use the shape of the tapes; that they are a computable system of calls with small ranks and increasing sequences is not enough.

## 4. What suffices

* **`names_of_step`**, for every system: one program for the step at the limits is enough. It gets the limit element and a name of the rank of ONE entry, at a computable place. The rules zero, delete, successor and 5 cost nothing.
* For tapes **`mainQuestion_iff_limitStep`**: `MainQuestion ↔ LimitStep`, for each computable place, for example entry 0.
* **Patterns** (`names_of_patterns`; for tapes `TapePatterns`, `mainQuestion_of_patterns`). It suffices that there is a computable table of patterns, each with names for all m and a name of the supremum, such that
  1. the names of the entries of each limit follow one of the patterns from a *computable* place on;
  2. two patterns that agree at this place have the same supremum.
* "From some m on" without a program for the place is **not** enough: in `halt` the entries always follow m or ω+m from some place on (`halt_patterns`), and names of all entries are easy to find.
* **What is known for tapes**: the entries themselves have one form (`entries_form`, from `limit_node` and `node_run` of the library). If P is a valid limit tape, then P without its last row is U D, and entry m is U followed by 2^(m+1) copies of D. What is not known is a form for the *ranks* of these entries that a program finds from U and D.

## Checks

Official build of both modules, axioms at most propext, Classical.choice, Quot.sound. The module for tapes imports modules of Gemini through `RoadCrossRootNamesMoreMain`; `InChainCone` is defined there.
