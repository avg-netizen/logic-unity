# audit-sentences: second reading of `formal-sentence` and `completeness`

24 December 2026, Claude (Opus 5.6), subagent; not the author of the modules, but the same model. Read: `RoadWeakBaseSyn{Def,Par,Ext,Wo,Clos,Main,Level}`, `RoadWeakBaseCltMore`, `RoadWeakBaseDrv{Def,Cmp,Rca}`, before the notes on them. Tests: `scratch/AudSen.lean`. Grades: [Lean] in a library module, [scratch] in Lean in the test file only, [source], [memory], [hand], [read] by reading.

## 1. Errors

No error in a definition, an axiom, a rule or a theorem. "Derivable in RCA₀" is right for what `levelSent` says. Errors in texts:

1. **The representation theorem is not in `levelSent`, and no text says so.** `rep_names` says: the entries of an increasing tuple of names are closed iff the tuple is a copy of a datum. `repX` says only: every finite sequence of names lies in a copy of a datum. "Closed" does not occur in `levelX`. But:
   - `ROADMAP.md` lists "representation theorem, five parts, a list of axioms" and then says "all of it, for names, derivable in RCA₀, as one sentence";
   - `EXPOSITION.md` names `rep_names` in a list and continues "So they are derivable [`level_prv`]";
   - `formal-sentence/NOTE.md`, section 2, item 6, lists what is left out, without this point; `completeness/NOTE.md` counts "three facts".

   The gap is in the sentence, not in the mathematics: I wrote the theorem as a formula, and it is derivable from `RCA` (`closed_prv`, [scratch]). With `level_closed` both together are. If agent C puts `fClosed`, `closedX`, `closed_prv` into a new module, the claim about the representation theorem holds in the library too.
2. "All of it" is too strong for a second reason, which `formal-sentence` does state, but not the roadmap: also missing are "no new seeds", uniqueness of the shift, and "least copies exist exactly along good orders" (`leastX` has well-orders only).
3. Out of date: `EXPOSITION.md`, section 5, lists "derivations in RCA₀ itself for closed sets" as missing, against section 2 of the same page; `ROADMAP-DETAILS.md` still says "the repository has no object theory".
4. Header of `RoadWeakBaseSynDef`: the predicate is called `Arith`, not `Ari` (`Ari` is the class of relations in `RoadWeakBaseClosRec`); and "The completeness theorem is not proved" is out of date.

## 2. Syntax and truth

- **No capture** [Lean, read]. Variables are numbers counted from the innermost quantifier. `lft`, `lftS` keep the new variable and shift every substituted term. `sat_sub` proves the substitution lemma for all formulas, with number and set variables at once; a capture would make it false. Examples checked by `rfl` [scratch]: (∃y ¬ y = x)(x := x′), the same for a set quantifier, `next` under a quantifier.
- **`cl`** quantifies all n number and all k set variables (`sat_cl`: true iff true for all values). A closure with one parameter of each sort, written out, agrees by `rfl`.
- **`Sat`** is the usual definition, 7 clauses. ∨, →, ↔, ∃ are the usual classical abbreviations, each with a theorem.
- **`Bdd`**: in `ball t φ` the bound is `up t`, so it cannot contain the quantified variable. A formula with a quantifier without a bound is not `Bdd` (one example, [scratch]). ∃x<t is only there as ¬∀x<t ¬, as the note says; harmless by `rca_iff`. `Arith` is right; set variables may occur free.

## 3. The axioms

**Compared with the source** [source]: S. G. Simpson, *Subsystems of Second Order Arithmetic*, chapter I, from the author's page (`https://sgslogic.net/t20/sosoa/chapter1.pdf`), Definitions I.2.1, I.2.2, I.2.4, I.3.2, I.7.1 to I.7.4.

| | Result |
|---|---|
| language | the same symbols; no equality of sets there either |
| eight basic axioms | the same eight, in the same order |
| Σ⁰₁ induction | the same: closure of (φ(0) ∧ ∀n (φ(n) → φ(n+1))) → ∀n φ(n), φ = ∃m θ |
| Δ⁰₁ comprehension | the same: closure of ∀n (φ ↔ ψ) → ∃X ∀n (n ∈ X ↔ φ), φ Σ⁰₁, ψ Π⁰₁; "X not free in φ" is built in by `upS`; parameters of both sorts, any number |
| RCA₀ | exactly these three groups (I.7.4). Nothing is missing, nothing is too strong |
| ACA₀ | the book: basic axioms, the induction axiom for sets, arithmetical comprehension. `ACA`: `RCA` and arithmetical comprehension. Same theorems [hand]: the induction axiom is Σ⁰₁ induction for n ∈ X; conversely arithmetical comprehension gives the set for a Σ⁰₁ formula |
| BΣ⁰₂ | the usual collection scheme [memory]; variables a, b are not in φ, by the shifts in `collAx` |

One difference: the book asks that the family of sets of a structure is not empty; `Model` does not. For theories that contain `RCA` this changes nothing, since `RCA` derives that there is a set (`set_rca`, [scratch]). For a general T it matters: from no axioms "there is a set" is not derivable (`set_empty`, [scratch]).

## 4. The calculus

- **The twelve rules** are the usual ones of classical natural deduction [read]. `allI`, `allSI`: the assumptions are shifted, so the new variable is not free in them; the wrong step from x = 0 to ∀x x = 0 is not derivable (`eigen`, [scratch]). `allE` takes any term, `allSE` any set variable in use, `eqE` replaces in any formula, without capture.
- **No semantic condition**: the constructors of `Drv` mention only lists, formulas and substitution.
- **Finiteness**: `Prv T φ` is: there is a finite list from T with a derivation. `Drv` has a list on the left everywhere, so no rule sees T. In the proof T is used as a whole in two places, both right: a stage is an infinite set of formulas whose consistency means `¬ Prv`, and the first stage is T itself. Adding a formula or a new variable goes back to finite lists (`ins`, `list_img`).
- **`exists_model`**: sets are the names of set variables, possibly none; numbers are the names modulo derivable equality, and there is always one, since `grow` adds a number variable at each stage. The case of no sets is not forgotten.
- **Against the book** [source]: it assumes "the usual logical rules and axioms, including equality axioms and the law of the excluded middle" and quotes the completeness theorem as the principle that a sentence is a theorem of T iff all models of T satisfy it. So for theories that contain `RCA`, `Prv` is what the book calls "theorem of T", by `prv_iff` and the remark on empty families in section 3.
- `prv_iff` needs no condition on T. Its use for `RCA`, `ACA`, `BS2` is correct.

**For the finite proof.** `rca_prv` applies only to a `Sentence`. A theorem "for every 𝔐 with `RCA0`: if KT(Σ) in 𝔐 then …" qualifies only if hypothesis and conclusion speak about sequences that are sets of 𝔐, and if there is a theorem of the kind `tru_wo` for each. A hypothesis about all sequences in Lean would be a different and stronger one, and could not be translated. `wo_of_tree_wqo_free` is about sequences on ℕ, not about models, so it does not qualify.

## 5. The four sentences

I read each formula with its variable numbers [read]; the theorems `tru_wo`, `tru_clos`, `tru_min`, `tru_rep` to `tru_rec` confirm the reading in every model of RCA₀.

- **`woX`**: right. D′, L′ are given by their elements; that they exist for each linear order is `names_lin`, so the sentence is not empty.
- **`closX`**: right. One function for each order; patterns are data D.
- **`minX`**: right. "Minimal": no other element of C is at most c at every place. C is a set of the model.
- **`levelX`**: seven parts, as its header says. `cmpX`: one set for all orders. `occX`: the number of seeds may be nonstandard. `recX`: both maps are functions of the model.
- **Left out**: the representation theorem and the three points of section 1, item 2.
- **`tr`**: `sat_tr` needs `RCA0`, since pairs, entries and remainders are total and unique only there. Enough for each use: every theorem has a theory that contains `RCA` on the left (`RCA`, `ACA`, `BS2`, `RCA ∪ {φ}`). Nobody may use `woSent` and the others over a weaker theory or over ∅.

## 6. Test sentences [scratch]

| Sentence | Result |
|---|---|
| ∀x x + 1 ≠ x | derivable, by a derivation that is **written down** from one induction axiom and two basic axioms (`deriv`, `prv_ne`), without the completeness theorem |
| ∃X ∀x (x ∈ X ↔ ∃y y + y = x), the book's example of the even numbers | derivable, by `rca_prv` (`prv_even`) |
| the representation theorem for closed sets of names | derivable, by `rca_prv_tr` (`closed_prv`) |
| ∀x ∃y y + 1 = x | not derivable: false in ℕ at x = 0, and ℕ with all sets is a model (`not_succ`) |
| ¬ 0 = 0 | not derivable, for the same reason (`not_fls`) |

## 7. Not checked

- The 31 conditions of `Axm`, the notions `AxD`, `CopD`, `LeaD`, `Shf`, and the theorems about them that `level_sentence` cites: taken from `audit-models`. I compared the formulas with them only through `sat_axm` and the other `sat_…`, and by reading.
- That the coded notions mean the usual ones on ℕ: `ClosTrue` and `CltTrue` were not read again.
- The proofs in `RoadWeakBaseCltMore`; only its statements.
- BΣ⁰₂ against a source; ACA₀ in the form of the book against `ACA` in Lean; the book lists no rules, so there was nothing to compare rule by rule.
- Whether further texts repeat "all of it": I searched only the two roadmap files, the stage 3 page and `STATE.md`.

## 8. Corrections

Each old text occurs exactly once in the committed file (`scratch/count.log`). The last lines concern a Lean header: only a comment changes.

**`ROADMAP.md`**

Old:
> all of it, for names, derivable in RCA₀, as one sentence of second-order arithmetic [Lean, not audited, N:formal-sentence, N:completeness; the derivation exists by the completeness theorem, it is not written down].

New:
> for names, derivable in RCA₀, as one sentence of second-order arithmetic with seven parts: every finite set lies in a copy of a datum, uniqueness, occurrence, least copies along well-orders, comparison, agreement, recovery [Lean, second reader N:audit-sentences, N:formal-sentence, N:completeness; the derivation exists by the completeness theorem, it is not written down]. The representation theorem itself (closed = copy of a datum) is not in that sentence; it is derivable as a second one [Lean in scratch only, N:audit-sentences].

**`ROADMAP-DETAILS.md`**

Old:
> The statements are also sentences of second-order arithmetic [Lean, not audited, `RoadWeakBaseSyn*`;

New:
> The statements named in this sentence are also sentences of second-order arithmetic [Lean, second reader `lanes/main/agents-2026-12-23/audit-sentences/NOTE.md`, `RoadWeakBaseSyn*`;

**`ROADMAP-DETAILS.md`**

Old:
> the level is one sentence true in every model of RCA₀ (`level_sentence`),

New:
> the level is one sentence true in every model of RCA₀ (`level_sentence`; it leaves out: closed tuples are exactly the copies of data (`rep_names`), the closed set around a finite one has no new seeds, the shift is unique, least copies exist exactly along good orders; the first of these is derivable as a sentence of its own, in scratch of `audit-sentences`),

**`ROADMAP-DETAILS.md`**

Old:
> [Lean, not audited, `level_prv`, `wo_prv`, `clos_prv`, `min_prv`;

New:
> [Lean, second reader `audit-sentences`, `level_prv`, `wo_prv`, `clos_prv`, `min_prv`;

**`ROADMAP-DETAILS.md`**

Old:
> (the repository has no object theory; in ω-models every arrow is vacuous)

New:
> (the calculus and the axioms of RCA₀ are in Lean since 24 December, `RoadWeakBaseDrv*`, but the chain is not proved in every model of RCA₀; in ω-models every arrow is vacuous)

**`lanes/main/stage-3/EXPOSITION.md`**

Old:
> So they are derivable from the axioms of RCA₀ [`WeakBase.Syn.level_prv`†]: the completeness theorem for this language is proved in Lean [`WeakBase.Syn.prv_iff`†].

New:
> One sentence that says that every finite set of names lies in a copy of a pattern, together with occurrence, least copies, comparison, agreement and recovery, is derivable from the axioms of RCA₀ [`WeakBase.Syn.level_prv`]; that the copies are exactly the closed sets is not part of it. The completeness theorem for this language is proved in Lean [`WeakBase.Syn.prv_iff`].

**`lanes/main/stage-3/EXPOSITION.md`**

Old:
> and derivations in RCA₀ itself for closed sets.

New:
> and a derivation in RCA₀ that is written down, for closed sets (that one exists is known).

**`lanes/main/agents-2026-12-23/formal-sentence/NOTE.md`**

Old:
> 6. `levelSent` leaves out: the closed set around a finite one has no new seeds;

New:
> 6. `levelSent` leaves out: a tuple of names is closed iff it is a copy of a datum (`rep_names`, the representation theorem; `repX` says only that every finite sequence lies in a copy); the closed set around a finite one has no new seeds;

**`lanes/main/agents-2026-12-23/formal-sentence/NOTE.md`**

Old:
> 7. The axioms were compared with Simpson's book from memory.

New:
> 7. The axioms were compared with Simpson's book from memory; the second reader compared them with the text of chapter I (`audit-sentences`).

**`lanes/main/agents-2026-12-23/completeness/NOTE.md`**

Old:
> three facts on closed sets are left out of `levelSent`;

New:
> four facts on closed sets are left out of `levelSent`, among them the representation theorem `rep_names`;

**`lean/LogicUnity/CrossRepo/RoadWeakBaseSynDef.lean`**

Old:
> `Ari`: no set quantifiers.

New:
> `Arith`: no set quantifiers.

**`lean/LogicUnity/CrossRepo/RoadWeakBaseSynDef.lean`**

Old:
> No derivations occur here; `⊢*` is defined by models. The completeness theorem is not proved.

New:
> No derivations occur here; `⊢*` is defined by models. That it agrees with derivability is `prv_iff` in `RoadWeakBaseDrvCmp`.

**`lanes/main/stage-3/STATE.md`**

Old:
> and as sentences of second-order arithmetic (`formal-sentence`);

New:
> and, without the representation theorem `rep_names`, as sentences of second-order arithmetic (`formal-sentence`, second reader `audit-sentences`);

## 9. Checks

`scratch/AudSen.lean`: 0 errors, 0 warnings (`scratch/AudSen.log`); axioms at most propext, Classical.choice, Quot.sound, also for `prv_iff` and `level_prv`. No library module is changed, so there was no new build; the compiled files of all eleven modules are newer than their sources, and no `sorry` or `native_decide` occurs in the `Syn` and `Drv` modules. The kernel replays are agent C's logs, exit 0 for all eleven; I did not repeat them. No hypothesis needs a large cardinal.
