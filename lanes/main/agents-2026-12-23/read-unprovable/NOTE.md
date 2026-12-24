# Second reading: Peano arithmetic, ACA₀ and ACA₀ with full induction do not derive the finite forms

24 December 2026 · Claude (Opus 5.6), subagent, no part in the work read · claim `2026-12-24-1736-claude-opus56-read-unprovable.md` · component 5, not a blocked row. No safeguard stopped this work.

**Result: it holds.** The Lean statements `finite_unprov`, `eps_unprov`, `condPA`, `condS`, `sox_s`, `sox_finite`, `sox_nd` say what the notes and pages say. **One passage on a page is wrong** (section 1); three are unclear for a reader from outside. Texts: `texts.py`, nothing entered.

## Missing, and limits of this reading

1. The proofs were not read; Lean has them. No rebuild and no kernel replay by me, only `#print axioms`.
2. The formula of each finite form was not read symbol by symbol. What it says in a model is the theorem `tru_…`; what that says on ℕ is proved in section 4.
3. The agreement on ℕ says nothing on nonstandard models. There the notions rest on their clauses (`der_…`, `need_…`, `sy_def`, `cx_iff`), which I read for PAT, S and the terms, not again for the parser and the covering of tapes.
4. Not read, because not asked: `between` (module `Rest`), which also speaks of Π¹₁-CA₀, and the modules `RoadWeakBaseUnprovPa*`.

## 1. The error

EXPOSITION (weak-base), section 6: "**No independence** beyond the last point …: it is not claimed that RCA₀ alone does not prove the well-order of the canonical tapes." This is out of date. `eps_unprov` gives that ACA₀ does not derive `ndSent`, and RCA₀ is a part of ACA₀. New text: item 1 of `texts.py`.

## 2. The calculus and the systems

| Question | Answer |
|---|---|
| Is `Drv` full classical logic with equality? | Yes. Rules for ∧, ¬ (with proof by contradiction), ∀ of both sorts, t = t, replacement of equals in every formula. ∨, →, ↔, ∃ are abbreviations. No equality of sets in the language, so no axiom for it is missing |
| Completeness | `prv_iff`: derivable from T iff true in every structure in which T is true. Structures: any numbers with 0, 1, +, ·, <, nonstandard ones included; = is identity; the sets are any family of sets of numbers, also an empty one. By `ent_iff_str` the same with sets as a separate sort. So no rule is missing |
| `PAx` | Peano arithmetic. Eight basic axioms and the closure of induction for each formula without set variables, free or bound, with any number of number parameters. Not stronger: every axiom is a theorem of the usual system. Not weaker: < is the order defined from + (`pax_lt`, section 4), so induction with < adds nothing. A derivation may pass through formulas with set variables; by completeness this gives no new sentence without them |
| `ACA` | ACA₀. `RCA` (induction for Σ⁰₁ formulas, comprehension for Δ⁰₁, both with number and set parameters) and comprehension for every formula without set quantifiers, with both kinds of parameters; the new set does not occur in the formula (`upS`). No induction for formulas with set quantifiers. The usual form has induction as one axiom for sets; with this comprehension the two are equivalent |
| `SOx` | `ACA` and induction for every formula, set quantifiers and set parameters included. In the books this is often called ACA, without the index |

"Does not derive" is `¬ Prv T φ`: no derivation from a finite list of axioms of T. All the sentences are true on ℕ and so are the systems; so they are not refuted either (`all_true`, `not_refuted`).

## 3. The conditions

- **One predicate.** `condPA` has the field B once, filled with `Bp`; D1, D2, D3, the fixed point and the consistency step are about it. The same for `condS` with `Bs`. `Bp φ` is ∃z θ, θ bounded, with the numeral of the code of φ; in every model of RCA₀ it says "some d with `Der d` has no formula but the code of φ in its end sequent" (`tru_Bp`).
- **Two systems, one direction.** `PAx` derives, PAT is the coded system. D1 says that what `PAx` derives, PAT derives on codes. The other direction is not needed and not claimed. So the consistency sentence is that of PAT, as the notes say.
- **`patArSent`**: there is no d with `Der d` and need(d) = 0, the empty list. I compared `DerT`, `needT`, `axl`, `Ix` with the tables on the page (twelve axioms, six rules, the condition on the variable): they agree. `sSent`, `sPi1` say the same for S; S has the rules of PAT for its larger formulas, induction also with set quantifiers, the axiom s ≠ t, s ∉ X, t ∈ X, two rules for {x : A} with A without set quantifiers, two for quantifiers over sets.
- Codes read set variables as empty in `cF`; `Cond` asks its conditions only for sentences without them. The sentences in the proof below are of this kind.
- `sox_unprov` in `RoadWeakBaseUnprovCond` still has a hypothesis (`Cond` with `u2Sent`). It is not used by `sox_finite`.

**`Cond.second` by hand.** Let T be true on ℕ, and T ⊢ C.
1. T ⊢ G ↔ ¬BG. So T ⊢ G → (BG → ⊥); by D1 and D2, T ⊢ BG → B(BG → ⊥).
2. By D3 and D2, T ⊢ BG → B⊥.
3. T ⊢ C → ¬B⊥ and T ⊢ C, so T ⊢ ¬BG, so T ⊢ G.
4. By D1, T ⊢ BG.
5. T derives BG and ¬BG, but T is true on ℕ. Contradiction. (Consistency of T would be enough.)

From this: if RCA₀ derives φ → C and T derives φ, then T ⊢ C. For φ without set variables and `PAx` through `cons_rca`; for ACA₀ through `cons_aca`: a model of `PAx` with the sets definable without set variables, parameters allowed, is a model of ACA₀ with the same numbers.

## 4. The sentences on ℕ [Lean, `scratch/Std.lean`]

No step uses that a sentence is true. Axioms of all: propext, Classical.choice, Quot.sound.

| Sentence | On ℕ | Name here |
|---|---|---|
| `ftmSent` | for all k there is n: among any n terms over c, g, f with at most k + i symbols in term number i, there are i < j with tᵢ embedded in tⱼ | `ftm_std` (library) |
| `ftcSent` | the same for terms without g. This was not in the library | `ftc_std` |
| `flmArSent` | the same for recognized tapes, at most k + i rows, "tᵢ is covered by tⱼ" (`Covers`) | `flm_std` |
| `ffmArSent` | the same with at most 2^(k^(i+1)) rows | `ffm_std` |
| `epsSent` | no function f from ℕ to normal forms of mathlib (`NONote`) has f(n+1) < f(n) for all n | `eps_std` |
| `ndSent` | no function from ℕ to `QiCode` descends in the order `before` | `nd_std` |

Numbering begins with 0: term 0 has at most k symbols. `size` counts every symbol, c included. The direction is "earlier into later", as on the pages.

## 5. The pages

- Section 6: wrong, see section 1.
- Section 2, "The same without tapes": right. Not said was which list "Peano arithmetic" is; the page also has a "usual Peano arithmetic, on codes", with S and without <. Nor how ACA₀ follows. "it does not derive that S …" had no clear subject. Item 2.
- The table: right; the row can also name `sox_finite`, and needs the reading status. Item 2.
- ROADMAP row 9: right; reading status. Item 3.

## Checks

`scratch/Std.log`: exit 0; `#print axioms` of `finite_unprov`, `eps_unprov`, `condPA`, `condS`, `sox_finite`, `sox_nd`, `prv_iff`: propext, Classical.choice, Quot.sound. `texts.py`: 6 texts, 0 bad.
