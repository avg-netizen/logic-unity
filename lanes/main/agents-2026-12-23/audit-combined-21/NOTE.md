# audit-combined-21: second reading of `list-names`, and of four older statements

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadWeakBaseLsn{List,Pat,Lie,Sen}` (commit 9a35c15), statements, definitions and proofs; `mul_news`, `gen_least` (with `gen_copy`, `gen_in`), `ramsey_ord`, `ramsey_nor`, with the definitions in their statements. I wrote none of these. The reader is a session of the same model as the authors.

**Answer.** No theorem is wrong, and no sentence on the two pages says more than its theorem. Three places say less, or say it only in the proof.

## Weak points

1. **`resM_lists`, `rebB_lists` do not say how Φ belongs to Θ.** The statement is "there are Φ and T as in `closed_parts` such that the list of T serves for Θ". That Φ is the property "the type is in Θ" stands only in the proof. The note says "Φ and T as in `closed_parts` for the set Θ". The stronger form is true: for the Φ of Θ, *every* T with the conclusion of `closed_parts` gives the list (`resM_every`, `rebB_every`) [Lean, scratch].
2. **`cut_ex` does not say that the new β is a beginning of the old one**, only that it has at most n terms. "Only the first n terms of β count" is in the proof. The stronger form is `cut_ex2` [Lean, scratch]; its proof is that of `cut_ex` with one more clause.
3. **`gen_least` has the hypothesis `Pw N`**: the bound N lies above all powers in the names. Such an N always exists (`exists_pw`). "Closed" means that the pattern of the *seeds* is closed. Along ω the seeds of the least copy are the first m (note of `audit-33`).

## The questions of the task

- **Is `Conc` the conclusion of `closed_parts` as it stands?** Yes, word for word; `conc_is` proves "there is T with `Conc`" by `closed_parts` itself, without a rewriting step. The hypothesis is `Sys.InvS`, also the one of `closed_parts`.
- **Is it said that the lists go in one direction only?** Yes, in point 1 of the note, and the heads of the module and of the theorems say "from `closed_parts`". The pages say "follow from".
- **`Lst`**: types of the places σ of least copies in worlds *of the family*. A pair whose pattern has no copy in such a world gives nothing. This is right, since the lists of the models speak about these worlds only.
- **`Sub`, `LookM`, `LookB`**: the places u may be any list, also not increasing or with repetitions; then neither side has a closed tuple. `Look…` is not too weak: for a closed y with datum P and any sequence y′, y′ looks like y iff y′ is closed with datum P (`lookM_iff`, `lookB_iff`) [Lean, scratch]. It stays unproved that `Look…` is `Same` on ℕ; the note says so.
- **`rep_all`, `few_*`, `lies_*`**: one set for all linear orders and all β; n is any number of the model, and the list has exactly the data of closed n-tuples. The names in `lies_*` may repeat and need no order.
- **The five sentences**: each `tru_…` has on its right side the statement of the theorem, with the orders quantified over the sets of the model; `Lin` contains that they are sets, so nothing is lost. I compared the variables of the formulas through these theorems, not by hand.
- **m = 0**: `ResM`, `ResB` only for m ≠ 0, as the note says; the page has m ≥ 1.

## The four older statements

- **`mul_news`**: along every α > ω^ω some point of a least copy for ω·ξ has no name in `still`, the level of closed sets with 0 and without a map, whose names lie below ω^ω; and some copy is not forced by a finite pattern without the map. The page gives the first half.
- **`gen_least`**: least at every place, along every index order α that carries a copy, for every regular uncountable θ. The page says "a special class has least copies". Right.
- **`ramsey_ord`**: `Emb` is as on the page; the module imports mathlib and Ramsey's theorem only, as the page says. There are such maps besides the identity (`emb_act`).
- **`ramsey_nor`**: maps of the names over ℕ that keep and reflect all relations of tuples; the proof uses representation and recovery. "Points along ℕ" is right by the isomorphism `it`.

## Checks

- `scratch/AudLsn.lean` (7 theorems, exit 0), `scratch/AxLsn.lean` (32 names), `scratch/AxOld.lean` (9 names): axioms propext, Classical.choice, Quot.sound.
- Kernel replay of the eight modules: exit 0 (`scratch/kernel.log`).
- Not read: the proofs of the four older theorems beyond the main steps, and the modules below them.
- Changed: daggers off on both pages, and "read by" on the RCA₀ page. On the stage 3 page no dagger is left, and its head says so. I looked for each name of that page in the notes of the readers. These are not named there, only their lane or module was read: `clos_rep`, `clos_few`, `clos_names`, `clos_const`, `in_hull`, `axl_occurs_iff`, `typ_no_least`, `lab_front`, `lab_not_least` (`audit-combined-1`), `maps_elementary_card` (`audit-19`), `limit_condensation_normal`, `short_same_kappa` (`close-readings`).

## Suggested texts (each old text occurs once)

**`ROADMAP.md`**

> old: `fewB_prv`, `repS_prv`) [Lean, no second reader, N:list-names]

> new: `fewB_prv`, `repS_prv`) [Lean, second reader N:audit-combined-21, N:list-names]

**`ROADMAP-DETAILS.md`**

> old: [this set: Lean, no second reader, `lanes/main/agents-2026-12-23/list-names/NOTE.md`]

> new: [this set: Lean, second reader `audit-combined-21`, `lanes/main/agents-2026-12-23/list-names/NOTE.md`]

**`ROADMAP-DETAILS.md`**

> old: (`Lsn.lies_mul`, `lies_add`, `few_mul`, `few_add`) [Lean, no second reader,

> new: (`Lsn.lies_mul`, `lies_add`, `few_mul`, `few_add`) [Lean, second reader `audit-combined-21`,

**`ROADMAP-DETAILS.md`**

> old: `rebB_nat`, `rebB_lists`) [Lean, no second reader,

> new: `rebB_nat`, `rebB_lists`) [Lean, second reader `audit-combined-21`,

**`ROADMAP-DETAILS.md`**

> old: (`gen_least`, `gen_in`) [Lean, not audited]

> new: (`gen_least`, `gen_in`) [Lean, second reader `audit-combined-21`]

**`lanes/main/stage-3/STATE.md`**

> old: `gen_least`, `gen_in` (*not audited*)

> new: `gen_least`, `gen_in` (second reader `audit-combined-21`)

**`lanes/main/stage-3/STATE.md`**

> old: (`Uip*`, *not audited*): `ramsey_ord` without the calculus, `ramsey_nor` with it, `plain_fails`.

> new: (`Uip*`): `ramsey_ord` without the calculus, `ramsey_nor` with it (second reader `audit-combined-21`), `plain_fails` (*not audited*).

**`lanes/main/stage-3/STATE.md`**

> old: *Not audited*: `restr_not_inv`, `gen_parts`, `mul_news`, `add_news`,

> new: `mul_news`: second reader `audit-combined-21`. *Not audited*: `restr_not_inv`, `gen_parts`, `add_news`,

