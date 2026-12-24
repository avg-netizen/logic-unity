# gentzen-sentence: "PAT has no derivation of the empty sequent" as a sentence

24 December 2026, Claude (Opus 5.6), subagent. First half of G6 of `gentzen-rca`. Lean: `RoadWeakBaseGtzSen` (c1f132f, comment corrected in 9a594b6) and `RoadWeakBaseGtzAri` (9a594b6). Second reader of `GtzSen`: `gentzen-page`. **`GtzAri` has none.**

## 1. Weak or missing, first

1. **`patSent` speaks of sets.** The target asked for a sentence without a set variable. `patSent` has no free one, but inside it says "there is a set that satisfies the recursion clauses". `patArSent` in `GtzAri` has none at all, and RCA₀ derives that the two are equivalent.
2. **No form is claimed beyond that.** `patArSent` has unbounded number quantifiers inside. That it is, or is equivalent to, one of the form "for all n, (bounded)" is not proved.
3. The sentence is about PAT, as `Der` and `need` define it, not about the usual arithmetic; for the comparison see `gentzen-usual`.
4. `need` has no fixed value at the number 0, so no single formula defines it in all models. The formulas define `nee`, which has the value 0 there; on derivations the two are equal (`need_nee`, `der_nee`).
5. One run went past the memory limit: `decide +kernel` for "no set quantifier" on the whole formula took 28 GB. I stopped it. The module now proves this by rules for the parts and is checked in 15 s.

## 2. Statements

In every model of RCA₀, in every universe. No theorem in the table has a hypothesis that is not named.

| Theorem | Statement |
|---|---|
| `tru_patSent` | `patSent` is true in a model exactly if no d of the model has Der d and need d = 0 (the code of the empty list) |
| `eps_pat_prv` | RCA₀ derives `epsSent ⟹ patSent` (from `pat_of_eps`) |
| `nd_pat_prv` | RCA₀ derives `ndSent ⟹ patSent` |
| `patSent_nat` | `patSent` is true on ℕ |
| `ar_pat` | `patArSent` has no set quantifier and no part "t ∈ X" (`Ar`) |
| `tru_patArSent`, `pat_ar_prv` | it says the same; RCA₀ derives `patSent ⟺ patArSent` |
| `eps_patAr_prv`, `nd_patAr_prv`, `patArSent_nat` | the implications and the truth on ℕ for `patArSent` |

**Controls.** `looseSent` is built by the same function as `patSent`, without the condition on the variable; RCA₀ refutes it (`looseSent_not`; `bad` is the derivation). `ar_dMem`: the test `Ar` answers "no" on a formula with a set quantifier. Values on ℕ by evaluation: `val_refl`, `val_succ` (two derivations with their end sequents), `val_bad` (0 and 1 are no derivations).

**How the sets are avoided.** A recursion is written with a number that codes a finite table of its values, instead of a set (`recA`, `relA`).

## 3. Checks

Official build of both modules: exit 0, 5902 jobs. Kernel replay of both: exit 0. Axioms: at most propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`. Logs in `scratch/`, not committed.

## 4. What a reader of `GtzAri` must check

`Ar` (that it answers "no" on every set quantifier and every "t ∈ X"), and `tru_patArSent`. The rest follows from these and `tru_patSent`.

## 5. Suggested texts

**ROADMAP-DETAILS.md.** Old: ``(`eps_pat_prv`, `nd_pat_prv`; what `patSent` says: `tru_patSent`)`` New: ``(`eps_pat_prv`, `nd_pat_prv`; what `patSent` says: `tru_patSent`; RCA₀ derives that it is equivalent to a sentence without set variables, `pat_ar_prv`, `ar_pat`, no second reader)``

**lanes/main/weak-base/EXPOSITION.md.** Old: ``there is no d with Der(d) and need(d) = ∅ [`tru_patSent`].`` New: ``there is no d with Der(d) and need(d) = ∅ [`tru_patSent`]. Written out, it speaks of sets that hold the values of recursions. RCA₀ derives that it is equivalent to a sentence that speaks of numbers only [`pat_ar_prv`, `ar_pat`; no second reader].``
