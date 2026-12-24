# Second reading of `closed-strength`, and the page after audit part 3

23 December 2026, Claude (Opus 5.6). Grades: [Lean] scratch file here, [hand] argued here. No module and not ROADMAP.md is changed.
Read: the main statements of `RoadCrossRootMainMeasStr*` and `RoadCrossRootMainBenchStr*` with their definitions, the proofs in `...StrSeq`, `...StrVal`, `...StrCore` and the first half of `...StrCopy`; the note, section 4 and 5 line by line.
I also write the page, so on the page the names of `closed-strength` keep the dagger.

## 1. Wrong or missing

No Lean statement and no equivalence was found wrong. Four things in the words:

1. **ROADMAP.md, "So the bounds from both sides are known for `clos`, by hand"** says too much. For the parts of the level only an *upper* bound is known, RCA₀; nothing weaker was tried, so there is no lower bound for them,
   except the trivial one relative to RCA₀. Matching lower bounds exist for three statements that are **not** parts of the level. New sentence in section 4.
2. **ROADMAP.md, a broken reference.** "So the class is specified without a search for copies" once followed the sentence on the axioms. Two paragraphs were put between them, and now "the class" and "the list" point to the
   paragraph on strength. New sentence in section 4.
3. **A step is missing in the hand proof of recovery** (note, section 4): "σ is read off from g at the seeds, and `core_mono` in both directions gives the rest". `core_mono` needs the seeds *and the marks*. That g fixes the marks
   needs its own induction along "consecutive": g(1) = 1, and if g fixes the v-th mark, it fixes the next one. The Lean proof has this step (`rec_lin`, `gq`). In RCA₀ it is an induction on a statement that is recursive in g,
   so the claim stands.
4. **Computability of the patterns is not in the Lean statements.** `tup_pat`, `least_first` and `pig` say "for each m there is a pattern"; the reversals need m ↦ pattern as a function. The docstring of `StrVal` says "computed from m"
   without proof. It is true: the pattern is `typN (hs s)`, s the list of the names of m seeds, and this is primitive recursive in m [Lean, `Str.lean`: `tupD_ax`, `tupD_seeds`, `tupD_primrec`].

## 2. The part by hand

**Upper bound RCA₀ for the parts of the level: right as an argument, not written out as a proof.**
- Each core is "for all lists, a primitive recursive check succeeds". For given lists the inductions run over places or lengths, with bounded or primitive recursive statements; Σ⁰₁-induction, which RCA₀ has, is enough. I looked for a hidden
  minimum over names: `nmC` is defined by one (`minY`), but `core_rec` replaces it by a recursion on the places. In `nu_low` the quantifiers over m and v are bounded once the copy is given.
- Transfer to X: finitely many seeds are numbered in the order of X, `core_ren`. For least copies one numbers the seeds of both copies together; the first m elements of X are then the first m numbers. Right.
- First m elements of a well-order X: the stage argument is right, also for nonstandard m. It uses no Σ⁰₂-induction: if there were no last drop, a search recursive in X gives a descending sequence. After the last drop no new
  element is below aₙ, since it would push the m-th smallest down.
- Not checked by me: `core_cov` and `core_real` case by case inside RCA₀. These are the two long ones.

**One function to all least copies ⇔ ACA₀: right, with this reading.** For every infinite countable well-order X, *given by its set of elements and its order relation only*, there is a function D ↦ least copy of D along X.
- For one X, over RCA₀: the function exists iff the sequence of the first ω elements of X exists (`least_first` and the pattern computed from m; back by `nmC` and renaming). So if X is given together with this sequence, or with
  its least element and its successor function, RCA₀ is enough, and for X = ω the function is primitive recursive. For finite X there is always such a function.
- Reversal: `Rng f` is a well-order in RCA₀, since each block has at most two elements (f injective). RCA₀ also proves that (n, 0) occurs in the sequence: at most 2n elements are below it. This is needed before `rng_read` is used and is not
  in the note. So the range of f is recursive in the sequence.
- Upper bound: "e lists the first m elements of X" is arithmetical, and for each m there is one.

**Minimal elements ⇔ BΣ⁰₂: right, with "for every pattern" inside the statement.** For one fixed pattern RCA₀ proves it.
- Set and sequence: from a set without minimal element a search gives a descending sequence; a descending sequence has infinitely many different codes, so a part with increasing codes has a set of members, without minimal element. Right.
- Upper bound: each seed or mark place is constant from some stage on, which is Σ⁰₂; one common stage for all places is BΣ⁰₂ (as BΠ⁰₁); then `core_mono`. Right. The place of 0 and 1 and all other places follow.
- Lower bound: `Blk c` is a well-order in RCA₀ if each colour is used finitely often, for any number m of colours, also nonstandard: the first part of a descending sequence is constant from the stage on where it takes its least value, and
  the least value of a sequence of numbers exists by Σ⁰₁-induction. No BΣ⁰₂ is hidden there. The tuples are increasing and descend at each step (`pgt_strict`, `pgt_desc`). Right. The equivalence of the statement on colourings with
  BΣ⁰₂ is Hirst's theorem; I know it, but did not open the source.

**WO(N(X)) for all well-orders X ⇔ ACA₀: right**, from WO(X) → WO(ω^X) by the maps from ω^X into N(X) and from N(X) into ω^(ω^(ω+X)). Not new here.

**"The first missing item is settled by hand for `clos`": fair only with the answer.** Fair: "for closed sets with sums the theorems of the level have no strength above RCA₀, by hand; three statements beyond the level have exactly known strength". Not
fair: "strength bounds from both sides are known", which a reader takes as a lower bound for the level. As a requirement on a finished calculus the item is answered, in the negative sense: this calculus is weak.

## 3. Statements against words

| Statement | Verdict |
|---|---|
| `Good`, `Fst`, `good_iff` | right: first m elements for every m for which there are m; finite, or an initial segment of type ω |
| `ClN`, `CopN`, `LeaN`, `Nor.map` | right; no θ and no filter in them. `CopN` asks for all seven structures at once, true and false facts |
| `every_order` | right, all linear orders, also the empty one. X and Y in the same universe |
| `good_order`, `least_nor` | right; "exactly for good orders" is about all patterns with a copy together, not about each pattern |
| `well_order`, `minimal_nor` | right; "for all patterns" stands inside the equivalence |
| `good_not_wf`, `int_not_good`, `no_least` | right |
| `core_*` | right; they speak of names over ℕ. `core_mono` has seeds **and marks** as hypothesis |
| `pig`, `blk_wf`, `rng_read`, `least_first` | right; computability see section 1 |

## 4. Corrections for ROADMAP.md (row 3; each old sentence occurs once)

> Old: So the bounds from both sides are known for `clos`, by hand; formal proofs in RCA₀ are missing.
>
> New: So the theorems of the level have no strength above RCA₀, by hand; weaker theories were not examined, and formal proofs in RCA₀ are missing.

> Old: Beyond the level: one function to all least copies is equivalent to ACA₀, minimal elements of sets of copies to BΣ⁰₂, WO(N(X)) for all well-orders X to ACA₀ [hand, constructions in Lean].
>
> New: Beyond the level, for all countable well-orders X given by their order relation alone: one function to the least copies of all patterns is equivalent to ACA₀ (if the first ω elements of X are given as a sequence, RCA₀ is enough), minimal elements of all sets of copies, for all patterns, to BΣ⁰₂ (for one fixed pattern RCA₀ is enough), WO(N(X)) to ACA₀ [hand, constructions in Lean].

> Old: So the class is specified without a search for copies; the list was read off the normal form,
>
> New: By the list `Ax` the class of patterns is specified without a search for copies; the list was read off the normal form,

> Old: For a finished level strength bounds, use in a proof and moving maps are missing.
>
> New: For a finished level use in a proof and moving maps are missing; its strength is known by hand, and it is low.

> Old: `wo_nor`; not audited; `lanes/main/agents-2026-12-23/closed-strength/NOTE.md`)
>
> New: `wo_nor`; second reading in `lanes/main/agents-2026-12-23/stage3-page-2/NOTE.md`; `lanes/main/agents-2026-12-23/closed-strength/NOTE.md`)

## 5. The page

- Applied: the three proposals of `j-levels`; the two changes of `audit-combined-3`, section 3; section 3, item 1 as in section 2 here; the end of the paragraph on the order of the names.
- Daggers removed (11, statements read in `audit-combined-3`): `levels_disagree`, `not_initial`, `no_unif_level`, `countable_unique`, `small_level_exact`, `truth_mem`, `truth_not`, `pcl_rep`, `pcl_passes`, `pcl_rigid`, `pcl_free`.
- `free-letters` was DONE: three sentences after `pcl_passes`, with daggers. I read the statements `frl_passes`, `frl_rep`, `frl_seedless`, `frl_occurs`, `frl_not_rigid`, `frl_shift_fails`, `move_iff`, `cl_moves_iff`, `fro_not_least`, `fro_front`; not the proofs.
- `disagree-plain`: claim still CLAIMED and no note at 21:30, so the sentence "so far an argument by hand" stays.
- Length: 3342 words, before 3232; it grew by 3 percent, although I shortened six places (the example 2, 3, 7; two clauses of `small_level`; the axioms; products; moving maps; the order of the names).
- Name check: 101 names (`Names.lean` 95, `Names2.lean` 6), both EXIT 0, each name has one declaration, axioms at most propext, Classical.choice, Quot.sound. `frl_passes` and `frl_seedless` are in the second file because of an import clash.
  `names.py` now reads `end Jh` inside `namespace PlainMeas.Jh` rightly; before, it lost the names after it.

## 6. Not checked

The second half of `StrCopy` and the proofs in `StrName`, except through their statements and axioms; the builds of the lane; the sources for Hirst, Girard and Friedman.
