# page-read-2: the page on one measure read as a whole

24 December 2026, Claude (Opus 5.6), subagent. Page: `lanes/main/stage-3/EXPOSITION.md`, version of commit 701e188. The changes are in the page itself; `scratch/edit.py` has old and new text. The reader is a session of the same model as the authors.

No theorem was found to be wrong. No sentence contradicted its theorem; several were stronger or vaguer than the theorem, and the marks for readers were out of date.

## Stronger or less exact than Lean, now corrected

1. **The ladder** (`any_ceiling`). The page said that "from other starting calculi one gets further". The theorem has a hypothesis: the ordinals below ρ are listed without repetition and a primitive recursive program compares them. The bound is ω + ρ + ω. That ρ = ε₀ has such a list is *(hand)*. All three are on the page now.
2. **Countable levels** (`countable_unique`). "It does if Łoś's theorem holds" sounded like a hypothesis on one level; it is asked of both levels that are compared.
3. **Filter games** (`exists_level_card`): κ is an uncountable *cardinal* (the page had κ > ω), and the games have length below κ⁺.
4. **Small levels** (`disagree_below`): "there are such levels longer than each e < μ" could be read as one level for all e. Now "for each e < μ there is one longer than e".
5. **Two given measures** (`two_kappas`): that V is normal on κ at δ was not said. `short_fails`: the page now says what fails.
6. **Condensation**: "V′ is V there" is now "κ′ = κ, and V′ and V have the same elements in this level"; for κ′ < κ the reason is given.
7. **`mul_news`**: only along α > ω^ω. **`nmv`**: S changes the finite exponents only, and may have a fixed β < ω^ω in front. **`movers_uniform`**: the program gets a code of the ordinal.
8. **`rf_core`**: the points in least copies are *isomorphic to* an initial segment of (ε₀, <, ≤₁); the page said that they form one.
9. **`exists_bad`**: now with its quantifiers (for every κ some δ > κ with ω^δ = δ, for no normal V).
10. **`short_to_measure`** in section 5: the hypothesis δ′ ≥ κ′⁺ of L[V′] was missing.
11. **Strength, moving maps.** "The other calculi were not examined" was true, but the paragraph left out representation, and gave the minimal elements for β + ξ only; both were proved later (`Omr.rep_*`, `Omc.minM_iff`). Section 5 still asked for "strength from both sides", which exists for `rep S`.

## Marks

- † taken off `abs_iff`, `enx_passes`, `enx_rep`, `wf_long`, `any_ceiling`, `param_iff`, `blk_passes`, `blk_types`, `blk_few` (read by `audit-combined-6`) and off `short_fails` (theorem and its own proof read by `close-readings`; the lemmas under it were not).
- † stays on `mul_news`, `gen_least`, `ramsey_ord`, `ramsey_nor`: I found no second reader. My comparison of the page with these statements is not a reading of the definitions under them.
- The star on `least_om` was explained nowhere; the theorem is in a module now (`RoadCrossRootMainBenchContMov`), so the star is gone.

## Undefined, now defined or left out

"Can go to z while y stays"; "step" (now before its first use after the table); κ_x and κᵢ for the same points; RCA₀ in a few words, with the place where the principles are explained; "in a collapse with κ′ = κ that leaves out ordinals below κ" is now a question in full. "Good order" is no longer used.

## Order and length

- Section 0 now has "Not proved" directly after the question, in five points; "Failed" is "Refuted" and contains only what is refuted.
- The two paragraphs on strength repeated the RCA₀ page. They are now short lists of results with a pointer to `lanes/main/weak-base/EXPOSITION.md`. Seven names were dropped (`Clr.min_ex`, `Clr.one_iff`, `Mif.min_list`, `Syn.prv_iff`, `Syn.mul_prv`, `Syn.lea_prv`, `Syn.cmp_prv`); all but `Clr.one_iff` stand there.
- The open questions on one measure are a list of four. The section numbers did not change.
- The questions of rows 12, 21 and 22 of `BLOCKED-OPUS56.md`: the page mentions 21 and 22 and calls them open; 12 is not on the page.

## Checks

- `scratch/names.py` takes the names in brackets from the edited page: `Names.lean` 81, `Names2.lean` 2, `NamesW.lean` 24. All exit 0. Axioms: 105 names propext, Classical.choice, Quot.sound; 2 names propext, Quot.sound.
- The sentences were compared with the statement in Lean, in section 1 also with the plain definitions. For sections 2 to 4 I read the definitions of the closures, `Stop`, `News`, `Rf`, `DefRel`, `Emb`, not all definitions under them. No proofs were read.
- For `WeakBase` names I relied on the reading of the RCA₀ page for the meaning of the sentences.
- Not checked: *(standard)* and *(source)* facts, and the paragraph "What is standard".
- On the RCA₀ page one clause was added: the check file `PageB.lean` does not contain the two names `Lst.*`; their axioms are in `least-std/scratch/Ax.lean`.

## Suggested texts (each old text occurs once; `audit-combined-6` and `audit-sentences-2` read these statements)

**`ROADMAP.md`**

> old: (`mrb_passes`, `mrb_rep`) [Lean, not audited, N:closure-fixed]

> new: (`mrb_passes`, `mrb_rep`) [Lean, second reader N:audit-combined-6; N:closure-fixed]

**`ROADMAP.md`**

> old: negative, criterion fixed beforehand [Lean, not audited, N:mul-movers]

> new: negative, criterion fixed beforehand [Lean, second reader N:audit-combined-6; N:mul-movers]

**`ROADMAP.md`**

> old: (`its_selfE`) [Lean, not audited, N:rep-complete]

> new: (`its_selfE`) [Lean, second reader N:audit-combined-6; N:rep-complete]

**`ROADMAP.md`**

> old: `ceilingN`) [Lean, not audited, N:exponent-next]

> new: `ceilingN`) [Lean, second reader N:audit-combined-6; N:exponent-next]

**`ROADMAP.md`**

> old: `RoadCrossRootMainBenchElfCst`, not audited]

> new: `RoadCrossRootMainBenchElfCst`, second reader N:audit-combined-6]

**`ROADMAP.md`**

> old: `param_iff`: `RoadCrossRootMainBenchBysSee`, not audited]

> new: `param_iff`: `RoadCrossRootMainBenchBysSee`, second reader N:audit-combined-6]

**`ROADMAP-DETAILS.md`**

> old: `RoadCrossRootMainBenchElfCst`, not audited]

> new: `RoadCrossRootMainBenchElfCst`, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`]

**`ROADMAP-DETAILS.md`**

> old: `param_differ`) [Lean, `RoadCrossRootMainBenchBysSee`, not audited]

> new: `param_differ`) [Lean, `RoadCrossRootMainBenchBysSee`, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`]

**`lanes/main/stage-3/STATE.md`**

> old: (`wf_long`, `PlainLong`, *not audited*)

> new: (`wf_long`, `PlainLong`, second reader `audit-combined-6`)

**`lanes/main/stage-3/STATE.md`**

> old: `mrb_passes`, `mrb_rep` (*not audited*)

> new: `mrb_passes`, `mrb_rep` (second reader `audit-combined-6`)

**`lanes/main/stage-3/STATE.md`**

> old: seven more parts in `sentences-2`, not audited)

> new: seven more parts in `sentences-2`, second reader `audit-sentences-2`)

**`lanes/main/stage-3/STATE.md`**

> old: equivalences derivable as sentences in `sentences-2`, the sentences not audited;

> new: equivalences derivable as sentences in `sentences-2`, second reader `audit-sentences-2`;

