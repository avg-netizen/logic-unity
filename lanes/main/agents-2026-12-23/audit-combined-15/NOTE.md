# audit-combined-15: second reading of `RoadWeakBaseOmc{Dat,Nam,Bel,Min,Rec,Sen}` (omega-column, commit ce3d6cb)

24 December 2026, Claude (Opus 5.6), subagent. The reader is a session of the same language model as the author; this is a second reading, not an independent one. No module was changed.

**Result.** No error in the definitions, the statements or the sentences. `KeepM` is the right reading of "keeps all patterns". One gap named by the author is closed here by a control theorem, and one row of the page did not say what the theorem says; it is corrected.

## 1. Weak points and what is missing

1. **The page left out two conditions on recovery.** The row said "a function between the names of two worlds keeps all patterns iff …". It did not say that the function is a set of the model, nor that for ω·ξ the names are over ω + Y and ω + Y′. The module head and the author's note (section 1, points 4 and 7) say both. The row is rewritten.
2. **In `KeepM` itself g is any function on the numbers**, and the docstring says neither this nor "ω + Y". The restriction to functions of the model is in `rec_mul` and `rec_add` (`g : IsFun G`) and in the sentences (`fFun X0`). Nothing is claimed for functions that are only definable.
3. `KeepM` and `KeepB` do not ask that the image of a closed tuple is closed. For ω·ξ this follows (`two_closed`). For β + ξ the author had left it open; **it also holds** (`Ctl.two_closedB`, `Ctl.keepB_closed`). So both definitions are the full notion. These two theorems are in the control file only, not in a module.
4. Still open, as the author says: on ℕ, `ClosedM`, `CopM`, `KeepM`, `KeepB` are not compared with the notions of `rep S` and the hypothesis of `rep_recover`. So "this is recovery for `rep S`" is [hand] on this side.
5. `occ_below` gives one set for each name a, not one set for all a. The sentence `belM_prv` says it that way.
6. `LexS` compares members place by place: "least copy" means at no place above another copy. That is the notion of the other rows.

## 2. Verdicts

| Name | Verdict |
|---|---|
| `CopM` | right: a copy without a map over ω + Y (`CopB` with β = 0, whose map facts say only x = y), the same facts y_q = ω·y_p, the same places that are values. The value z may lie outside the tuple, as for β + ξ |
| `OccM`, `LeaPM`, `LeastM` | right; `leaPM_iff` shows that the two forms of "least" agree |
| `OccLt` | right: all members less than a |
| `LeaAtM`, `CmpAtM`, `OccAtM`, `CmpPAtM` | right; the same forms as for β + ξ. `CmpPAtM` is an equivalence for all numbers P, Q, p, q, so it also decides where a datum has no least copy |
| `MinAtM`, `MinM` | right; the form of `Hnd.MinAtB`, with C a set of the model. `Ctl.minAtM_of`: it is the statement for β = 0 over ω + Y with fewer closed tuples and fewer copies |
| `KeepM` | right. In one world it says exactly: the image of each closed tuple is a copy of it (`Ctl.keepM_cop`); `CopM` speaks of the relations, not of data |
| `KeepB` | right, with β in the first world and β′ in the second. β′ need not be assumed to be a name; it follows (`Ctl.keepB_closed`) |
| `Inc` | right: names of Y go to Y′ and the order is kept. It comes from `RoadWeakBaseCltRec` |
| `sup_ex` | Y linear, the list s any code of a sequence of names, also of nonstandard length |
| `all_mul` | Y a well-order; four statements for this Y |
| `cmp_all`, `occ_all` | the quantifiers are in the strong order: one set before all Y; for occurrence one set and one function before all linear Y |
| `minM_iff`, `minM_fix` | right. `minM_iff` is an equivalence of two properties of a model of RCA₀; `minM_fix` is for a standard number of members |
| `rec_mul`, `rec_add` | right; Y and Y′ linear, not only well-orders; both directions; finite exponents fixed for ω·ξ, σ β = β′ for β + ξ |
| the `tru_…` theorems | each says: the sentence holds in the model iff the statement for all sets of the model holds. `Lin` and `WO` contain that D and L are sets of the model, so the change from sets to `Set 𝔐.N` loses nothing. `tru_minMN` has the numeral k. In `recMX` and `recBX` the condition on σ is written with G as a relation; the proofs show that this is g(x) |

## 3. Checks

* Read in full, with proofs: the six modules. Read as statements only: what they use from `Nam`, `Hnd`, `Occ`, `Res`.
* `scratch/Ctl.lean`: four control theorems (`keepM_cop`, `two_closedB`, `keepB_closed`, `minAtM_of`) and the axioms of 8 theorems and 12 sentences: propext, Classical.choice, Quot.sound. Single-file check, exit 0. Build and kernel replay were not repeated.
* Page `lanes/main/weak-base/EXPOSITION.md`: the daggers on `Omc.` names are off, "Read by" is `audit-combined-15`; `PageB` checked, 76 names, exit 0.

## 4. Suggested text

**ROADMAP.md**, old (once):
> [Lean, no second reader, N:omega-column]

new:
> [Lean, second reader audit-combined-15, N:omega-column]

**ROADMAP-DETAILS.md**, old (once):
> (`Omc.rec_mul`, `Omc.rec_add`) [no second reader, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`].

new:
> (`Omc.rec_mul`, `Omc.rec_add`); the images of closed tuples are closed again, for β + ξ, too [second reader `audit-combined-15`, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`].

**ROADMAP-DETAILS.md**, old (once):
> (`Omc.minM_iff`, `Omc.minM_fix`) [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`]

new:
> (`Omc.minM_iff`, `Omc.minM_fix`) [Lean, second reader `audit-combined-15`, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`]

**ROADMAP-DETAILS.md**, old (once):
> are derivable in RCA₀ [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`]

new:
> are derivable in RCA₀ [Lean, second reader `audit-combined-15`, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`]

**lanes/main/stage-3/EXPOSITION.md**, old (once):
> [`WeakBase.Omc.all_mul`†] and for recovery [`WeakBase.Omc.rec_mul`†]

new:
> [`WeakBase.Omc.all_mul`] and for recovery by functions that are themselves sets of the model [`WeakBase.Omc.rec_mul`]

## 5. Suggested next target

`KeepM` and `ClosedM` on ℕ against `rep S` and `rep_recover` (point 4). It is the only step left between this column and the ordinals.
