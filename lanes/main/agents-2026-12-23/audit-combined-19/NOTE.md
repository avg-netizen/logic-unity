# audit-combined-19: second reading of `RoadWeakBaseOmr{Aca,Iso,Std,Sys,Rep,Sen}` (omega-rest, commit f270ff0)

24 December 2026, Claude (Opus 5.6), subagent. The reader is a session of the same language model as the author; this is a second reading, not an independent one. No module was changed.

**Result.** No error in the definitions, the statements or the sentences. On ℕ the comparison is with the right notions: `ClS`, `IsoS`, `Emb` through `rep_recover`, and the hypothesis `inv` of `closed_parts`. The heads of the modules and the author's note say which worlds are covered; the page did not, and says it now.

## 1. Weak points and what is missing

1. **Which worlds.** The comparison covers ω^(ω + κ) for ω·ξ and ω^κ for β + ξ with β < ω^κ. The author says "κ the order type of a well-order on a set of numbers". These are exactly the countable κ (control 1 and 2). `rep S` has a world for every ordinal, also for those that are no power of ω.
2. **β and β′ with different values are not compared with ordinals.** `isoB_iff` and `KeepB` allow two maps, β in the first world and β′ in the second. `isoB_true`, `keepB_true`, `keepB_emb` and `typB_true` ask that B and B′ name the same ordinal. That is right, since a level `rep S` has one map S; but the more general model statement has no counterpart on the side of the ordinals.
3. **"Least copy" on ℕ is compared only through types** (`leaM_true`, `leaT_true`). That `LeastM`, the notion in `LeaFM`, is `LeastCopy` is not a theorem by itself; it follows from `copM_true`, `two_closed` and `ev_lt` *(hand)*.
4. The finite lists of the restriction theorems are not compared: the author's point 1. A pair (P, σ) in the list of `closed_parts` need not be a type: P may be the pattern of a larger closed set around the points. So the step from one list to the other needs the type of the places σ, as the author's section 6 says.
5. `isoB_iff` and the sentence `isoBX` ask nothing of the second order (D′, L′), not even that it is linear. The heads say "two linear orders". The theorem is stronger than its description; no change needed.
6. `KeepM` and `KeepB` on ℕ are for any function g on the numbers; outside the names nothing is said about g.

## 2. Verdicts

| Name | Verdict |
|---|---|
| `LeaFM` | right: F is a set of the model and a function, one pair (D, L), all closed tuples over ω + Y, with `LeastM` of the earlier modules |
| `leaFM_iff_fst` | right; Y linear with increasing m-tuples for every m of the model |
| `leaFM_iff` | right: an equivalence of two properties of a model of RCA₀; `SigmaCA` is comprehension for Σ⁰₁, over RCA₀ the same as ACA₀ |
| `IsoP` | right: h is a sequence of the length of y, its entries are places of c, it is onto and increasing |
| `IsoR`, `IsoB`, `IsoM` | right: the relations of `IsoS`, with the same side conditions p ≤ p′, q ≤ q′ and p < q. That 0 and "is a value of S" are left out is as in `IsoS`; for closed tuples they follow |
| `isoB_iff`, `isoM_iff` | right; both tuples closed |
| `PatB`, `rep_add` | right; `PatB` does not mention D, L or β, so there is one class for all worlds and all β. No set is claimed |
| `rep_mul` | right: O before all orders; O is the set of data that occur over ω + ω |
| `closedM_true` | right: for increasing tuples; the values of names over ω + Y with the rank function `rks φ` |
| `copM_true` | right: both tuples closed, one world. `isoM_true` has two worlds |
| `Sys` | only a tool; its two instances prove all fields, so nothing is assumed |
| `keepM_true`, `keepB_true` | right: `Carries` is the left side of `Recover` |
| `keepM_emb`, `keepB_emb` | right: "g names an f that is an embedding". That g takes names to names is proved, not assumed |
| `typM_true`, `typB_true` | right, for m ≥ 1 points: the same number iff one pair (P, σ) is the type of both in the sense of `HasType` |
| `leaM_true`, `leaT_true` | right; (P, σ) is the type of the points, a hypothesis |
| `Sys.InvS` | right: `closed_parts` takes it as it stands (control 4) |
| `partsM_true`, `partsB_true` | right: both directions, one Θ for all covered worlds. For β = 0 this is `ResB`: its notions are the same by definition (control 3) |
| the `tru_…` theorems | each says: the sentence holds in the model iff the statement holds for all sets of the model. `Lin` and `WO` contain that D and L are sets of the model; `tru_isoB` names the sets where nothing contains it |

## 3. Checks

* Read in full, with proofs: `Aca`, `Iso`, `Std`, `Rep`, `Sen`; `Sys` with definitions, statements and the proofs of `keep_core`, `type_core`, `parts_core`. Read as definitions and statements: what they use from `Nam`, `Occ`, `Omc`, `Res`, `Reb`, and `rep`, `ClS`, `IsoS`, `HasType`, `closed_parts`.
* `scratch/Ctl.lean`, exit 0: (1) `world_ex`: every countable κ is the order type of a well-order of the model ℕ; (2) `world_ct`: no other κ occurs; (3) `typ_zero`, `minP_zero`, `lea_zero`: the notions of `ResB` are those of `RebAt` for β = 0; (4) `invS_parts`. Axioms of these and of 18 theorems: propext, Classical.choice, Quot.sound. Build and kernel replay were not repeated.
* Page `lanes/main/weak-base/EXPOSITION.md`: daggers off the `Omr.` names, "Read by" is `audit-combined-19`, one sentence on the worlds added (`scratch/page.py`).

## 4. Suggested text

**ROADMAP.md**, old (once):
> (`Omr.leaFM_prv`) [Lean, no second reader, N:omega-rest]

new:
> (`Omr.leaFM_prv`) [Lean, second reader audit-combined-19, N:omega-rest]

**ROADMAP-DETAILS.md**, old (once):
> All four are derivable sentences [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]

new:
> All four are derivable sentences [Lean, second reader `audit-combined-19`, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]

**ROADMAP-DETAILS.md**, old (once):
> (`Omr.leaFM_iff_fst`) [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]

new:
> (`Omr.leaFM_iff_fst`) [Lean, second reader `audit-combined-19`, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]

**ROADMAP-DETAILS.md**, old (once):
> the finite lists of the two restriction theorems are not compared [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]

new:
> the finite lists of the two restriction theorems are not compared [Lean, second reader `audit-combined-19`, `lanes/main/agents-2026-12-23/omega-rest/NOTE.md`]. These worlds are the ones with a countable κ, and β has the same value in both

## 5. Suggested next target

That of the author: the finite lists of `ResM` and `RebAt` on ℕ from `closed_parts`.
