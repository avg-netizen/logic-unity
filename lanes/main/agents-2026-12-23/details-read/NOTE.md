# details-read: ROADMAP-DETAILS.md against the statements in Lean; second reading of look-std, section 3

24 December 2026, Claude (Opus 5.6), subagent. No module and no page is changed, no new mathematics. All texts are in section 5 (old/new, each old text occurs exactly once; `scratch/texts.py DIR` checks this and patches copies). The reader is a session of the same model as the authors. I wrote some of the modules myself, among them `closure-fixed`, `exponent-next`, `exponent-lift`, `beyond-steps`, `index-maps`, `plain-iteration`, the towers of Track A, `finite-models` and `kruskal-link`; for these this is no second reading.

## 1. Errors in ROADMAP-DETAILS.md

No theorem was found wrong, and no name is lost (`scratch/missing.py`). These sentences say more than their theorems:

1. **`level_iff`** (games): "that this strategy does not win is equivalent to the existence of V". Proved for a given ample δ of uncountable cofinality, and for a V in whose filter any countably many sets have a common point.
2. **`absolute_of_apart`**: the hypothesis that one function gives the rank of W is missing.
3. **`no_absolute_of_rank`, `gap_fails`**: missing that any two measures of the rank lie below a common one; for `gap_fails` also that all of them lie below one U and that the rank has a function.
4. **`sing_los`**: missing that V is normal on κ at all levels.
5. **`level_two_kappas`**: "large δ, δ'" stands for explicit bounds, and the normality of V, V' at larger regular levels is missing.
6. **`agree_club`**: missing that all iterates of length below θ are well-founded.
7. **`closed_parts`, `gen_parts`**: proved for β + ξ and ω·ξ and m ≥ 1, and for S with least copies in all worlds; the text names no condition on S.
8. **Common lists for two pairs** (paper): "also necessary" is shown only for lists for all m together (section 2).
9. Unclear, not wrong: `size_needed` starts from a normal measure, in a paragraph that says "no large cardinal"; `short_fails` does not say which level is short; `scales_char` is only in a scratch file.

Marks out of date: 8 in DETAILS and 10 in `stage-3/STATE.md` where a second reader existed already (audits 33, C2, C4, C5, `audit-movers`, `audit-disagree`, `audit-combined-6`, `close-readings`, `kruskal-link`, commit 3ce240e).

## 2. look-std, section 3 (paper proof), read line by line

Lemma 1, Lemma 2, the claim in Theorem 1, Lemma 3 and Theorems 2, 3 are right. Four small gaps, sent to the author, who is putting the proof into Lean:

1. **Theorem 2**, "the part of X′ up to element number g of its top gap": that the first g elements exist for a nonstandard g is an induction that RCA₀ does not have. Repair without BΣ⁰₂: take the least copy of the closed tuple around β′ and ω^e for g elements e of the top gap; it is low by Lemma 1 and shows the first g elements. For g = 0 take X′ up to c′₁.
2. **β = 0**: "top gap = above c₁" is not defined; say that the whole order is the top gap.
3. **Theorem 3** needs "for all m of the model and all Θ" (the second half uses m = g + 2). For one fixed m the condition is not shown necessary. The second half does not need nonempty top gaps.
4. "`Ref.no_common` and `Ret.no_common_base` are cases of Theorem 3" is too much: they have one point, and in the first the top gap is empty.

Lemma 2 (i) was also tested by a program (`scratch/lemma2.py`): 4390 cases, no failure; without the condition "low" 128454 failures [computation].

## 3. What was compared, and how

For each name the statement and docstring were printed from the source (`scratch/index.py`, `look.py`) and read against the sentence; where the sentence is about a definition, the definition too. Proofs were not read, except where named.

- **Part "3. One measure"**: all paragraphs, from "Names of measures" to "Membership and moving maps".
- **"The test as one definition"**: the names on `mrb`, `enx`, `Cal`, `rep S`, `nmv`, the relations beyond steps, and the closing paragraphs; not each name on `mmp`, `Own`/`News`, the closure of `rep S` and the maps that respect ω·ξ, which `audit-late` and `audit-combined-6` have compared.
- **2b Mixed, ONE MEASURE (a), TRACK A, NAMES FORGOTTEN**: the main names of each paragraph.
- **RCA₀ and FINITE PROOF**: only the marks and the names listed in section 4; the long paragraphs were compared sentence by sentence by the audits they cite.
- **Not compared**: RANK, WITNESSES, CLOSURE, MIXED-MINIMA, RECOVER, stages 0+, 2a, 2c, 4, 5, the gated targets, and everything that describes a blocked row.

## 4. Statements read here for the first time by a second reader

Right, with the definitions they use: `names-absolute` (`absolute_of_few_sq`, `absolute_of_apart`, `no_absolute_of_rank`, `gap_fails`, `exists_rank_no_function`, `exists_canon_sq`); `coloured_points`, `lim_closed`, `lim_recover`, `facts_short`; `kmap_shift`; `BenchNitBase` (`zero_needed`, `free_not_least`, `self_emb`, `step_least`, `names_low`, `types_zero`); `BenchNrpGen` (all statements that DETAILS names); `plain_fails` (with its proof); `Lok.lookM_true`, `lookB_true` (with the statement of `look_core`); of `MifStd` `minD_true` (with its proof), `any_true`, `iso_true`; `crt`, `exists_seq`, `rec_ex`, `rec_fun`, `ca_iff_ranges`; `rca_main`, `nat_main`. The point that `audit-final` left to another reader holds: `rca_main` does not mention the formulas `dCod`, `dcLt`, `dRcg`, `dCov`.

Still without a second reader: the formulas `RoadWeakBaseFos*`, `RoadWeakBaseFor*` (not needed for the meaning of the sentences); the lemmas under `short_fails`; `Dis.no_agr`, `Dis.first_differ`; `finite-paper/PROOF.md` as a whole; the verdict in `use-in-proof`.

Not changed, but soon out of date: "a version in Lean, `RoadMixedRecog*`, is being written" (2b); the modules came with commit f90358c while I was reading, and their lane will have its own text.

## 5. Texts

### ROADMAP-DETAILS.md

1. **Too strong** (`Page.level_iff`): for one given ample δ of uncountable cofinality, and with a condition on V
   Old:
   > that this one does not win is equivalent to the existence of V (`level_iff`).

   New:
   > for a given ample δ of uncountable cofinality, that this one does not win is equivalent to the existence of a V that is normal on κ for L_δ[V] and in whose filter any countably many sets have a common point (`level_iff`).

2. **Missing hypothesis** (`absolute_of_apart`)
   Old:
   > or if one set tells W from the others of its rank, however many (`absolute_of_apart`).

   New:
   > or if one set tells W from the others of its rank, however many, and one function gives this rank over all normal measures (`Canon`; such a function exists for every rank below #Ω⁺ · #Ω⁺) (`absolute_of_apart`).

3. **Missing hypotheses** (`no_absolute_of_rank`, `gap_fails`)
   Old:
   > It can fail above 2^#Ω (`no_absolute_of_rank`), and also for at most 2^#Ω measures if almost all segments have too many measures of the corresponding rank (`gap_fails`; whether its hypotheses can hold together is not known).

   New:
   > It fails for some W of a rank with more than 2^#Ω measures if any two of these lie below a common measure (`no_absolute_of_rank`), and also for at most 2^#Ω measures if all measures of the rank lie below one U, one function gives the rank, and almost all segments have too many measures of the corresponding rank, any two below a common one (`gap_fails`; whether its hypotheses can hold together is not known).

4. **Missing hypothesis** (`sing_los`): V is normal on κ at all levels
   Old:
   > below a regular limit cardinal θ > κ there is a δ, the limit of an increasing κ-sequence, where it holds (`sing_los`)

   New:
   > if V is normal on κ at all levels, then below a regular limit cardinal θ > κ there is a δ, the limit of an increasing κ-sequence, where it holds (`sing_los`)

5. **Missing hypotheses** (`level_two_kappas`): "large" is explicit, and V, V′ are normal at larger levels, too
   Old:
   > For κ ≤ κ' and large δ, δ' a stage of the first structure

   New:
   > For κ ≤ κ' let θ = (2^|κ'|)⁺ and δ, δ' ≥ (2^θ)⁺, and let V and V' be normal also for levels L_μ[V], L_μ'[V'] with regular cardinals μ ≥ δ, μ' ≥ δ'. Then a stage of the first structure

6. The same sentence, end: a later theorem needs less
   Old:
   > (`level_two_kappas`, 19.14(iii) for levels) [Lean, restated from plain definitions: `TwoOrdinals`].

   New:
   > (`level_two_kappas`, 19.14(iii) for levels) [Lean, restated from plain definitions: `TwoOrdinals`]; `PlainMeas.two_kappas` needs less (ONE MEASURE (a)).

7. **Missing hypothesis** (`agree_club`): all iterates of length < θ are well-founded
   Old:
   > For a club of stages λ < θ two iterations have the same critical point λ,

   New:
   > If all iterates of length below θ of both structures are well-founded, then for a club of stages λ < θ the two iterations have the same critical point λ,

8. **Missing hypothesis** (`closed_parts`): two kinds of maps, m ≥ 1
   Old:
   > Restriction: for a property of m points that depends only on the type of their closed superset there is one finite list

   New:
   > Restriction, for these maps (β + ξ, every β, and ω·ξ) and m ≥ 1: for a property of m points that depends only on the type of their closed superset there is one finite list

9. **Missing hypothesis** (`gen_parts`)
   Old:
   > need not be minimal in every world [hand] (`gen_parts`).

   New:
   > need not be minimal in every world [hand] (`gen_parts`, for every S with least copies in all worlds).

10. **Too strong** (paper, `look-std`, Theorem 3): "necessary" is shown for lists for all m together; reader
   Old:
   > if β, β′ ≠ 0 and both well-orders go on above the largest exponent, this is also necessary. Pairs with the same patterns with a copy are a special case [hand, no second reader, `lanes/main/agents-2026-12-23/look-std/NOTE.md`].

   New:
   > if β, β′ ≠ 0 and both well-orders go on above the largest exponent, this is also necessary for common lists for all m of the model and all sets of types; for one fixed m this is not shown. Pairs with the same patterns with a copy are a special case [hand, second reader `lanes/main/agents-2026-12-23/details-read/NOTE.md`, four small gaps, no wrong step; `lanes/main/agents-2026-12-23/look-std/NOTE.md`].

11. Unclear: the example starts from a normal measure (`size_needed`)
   Old:
   > the size condition is needed, `size_needed`)

   New:
   > the size condition is needed: `size_needed` gives, from any normal measure, two families of functions at θ = ℵ₁ that disagree)

12. Unclear: which of the two levels is short (`short_fails`); reader
   Old:
   > Below κ⁺ of L[V] this fails for cofinally many lengths, already for a normal measure on all subsets of κ (`short_fails`) [Lean, not audited;

   New:
   > If the second level is shorter than κ⁺ of L[V], this fails for cofinally many of its lengths, already for a normal measure on all subsets of κ and V = V′ (`short_fails`) [Lean, the theorem and its own proof read by a second reader, `lanes/main/agents-2026-12-23/close-readings/NOTE.md`, the lemmas under it not;

13. `scales_char` is not in the library
   Old:
   > (`scales_char`, same file; from ω to ω only n ↦ a + n)

   New:
   > (`scales_char`, only in `audit-movers/scratch/Clo.lean`; from ω to ω only n ↦ a + n)

14. Reader: audit 33 has read the three; its limit
   Old:
   > (`finite_bound`) [Lean, not audited].

   New:
   > (`finite_bound`) [Lean, audit 33]. That `direct` itself is primitive recursive is not proved (the test `directTest_primrec` is).

15. Reader: audit C5, section 4
   Old:
   > (`frl`, `fro`, `RoadCrossRootMainBenchFrlDef`, `...Sub`, `...Raw`) [Lean, not audited].

   New:
   > (`frl`, `fro`, `RoadCrossRootMainBenchFrlDef`, `...Sub`, `...Raw`) [Lean, audit C5].

16. Reader: audit C2 has read both plain files (all 19 statements)
   Old:
   > (`RoadCrossRootMainPlainMeas`, `...PlainMore`); they have no other audit.

   New:
   > (`RoadCrossRootMainPlainMeas`, `...PlainMore`) [Lean, audit C2: definitions and all 19 statements; `IsIteration` determines the iterate for well-orders only].

17. Reader
   Old:
   > [Lean, definitions read by the main thread, not audited; `lanes/main/agents-2026-12-23/disagree-plain/NOTE.md`;

   New:
   > [Lean, second reader: `lanes/main/agents-2026-12-23/audit-disagree/NOTE.md`; `lanes/main/agents-2026-12-23/disagree-plain/NOTE.md`;

18. Reader (statements and definitions read here)
   Old:
   > (`exists_rank_no_function`) [Lean, not audited; `lanes/main/agents-2026-12-23/names-absolute/NOTE.md`]

   New:
   > (`exists_rank_no_function`) [Lean, second reader for the statements: `lanes/main/agents-2026-12-23/details-read/NOTE.md`; `lanes/main/agents-2026-12-23/names-absolute/NOTE.md`]

19. What the hypothesis of `exists_rank_no_function` is
   Old:
   > Under a hypothesis some rank has no function, so no measure of it has such a name

   New:
   > If any two normal measures lie below a common one and the ranks reach every ordinal below (2^#Ω)⁺, some rank has no function, so no measure of it has such a name

20. Reader (statement read here)
   Old:
   > `kmap_shift` [Lean, not audited]).

   New:
   > `kmap_shift` [Lean, statement read in `lanes/main/agents-2026-12-23/details-read/NOTE.md`]).

21. Reader (statement and definitions read here)
   Old:
   > [Lean; the main theorem `coloured_points` read by the main thread, no other audit]

   New:
   > [Lean; the main theorem `coloured_points`: second reader `lanes/main/agents-2026-12-23/details-read/NOTE.md`]

22. Reader (statements read here)
   Old:
   > (`zero_needed`, `self_emb`, `step_least`, `names_low`), not audited]

   New:
   > (`zero_needed`, `self_emb`, `step_least`, `names_low`), statements read in `lanes/main/agents-2026-12-23/details-read/NOTE.md`]

23. Reader (statements read here)
   Old:
   > whose own additions are in `RoadCrossRootMainBenchNrpGen`, not audited;

   New:
   > whose own additions are in `RoadCrossRootMainBenchNrpGen`, statements read in `lanes/main/agents-2026-12-23/details-read/NOTE.md`;

24. Reader (statements and `look_core` read here)
   Old:
   > (`Lok.lookM_true`, `Lok.lookB_true`) [Lean, no second reader, `lanes/main/agents-2026-12-23/look-std/NOTE.md`]

   New:
   > (`Lok.lookM_true`, `Lok.lookB_true`) [Lean, second reader for the statements `lanes/main/agents-2026-12-23/details-read/NOTE.md`, `lanes/main/agents-2026-12-23/look-std/NOTE.md`]

25. Reader: commit 3ce240e
   Old:
   > (`Lst.leastM_true`, `Lst.leastB_true`) [Lean, no second reader, `lanes/main/agents-2026-12-23/least-std/NOTE.md`]

   New:
   > (`Lst.leastM_true`, `Lst.leastB_true`) [Lean, second reader: commit 3ce240e and `lanes/main/weak-base/EXPOSITION.md`; `lanes/main/agents-2026-12-23/least-std/NOTE.md`]

26. Reader of `plain_fails` (statement and proof read here)
   Old:
   > second reader for `ramsey_nor` and `ramsey_ord` `lanes/main/agents-2026-12-23/audit-combined-21/NOTE.md`; hand for the verdict

   New:
   > second reader for `ramsey_nor` and `ramsey_ord` `lanes/main/agents-2026-12-23/audit-combined-21/NOTE.md`, for `plain_fails` `lanes/main/agents-2026-12-23/details-read/NOTE.md`; hand for the verdict

27. Reader of `MifStd`
   Old:
   > `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`; `MifStd` not read]

   New:
   > `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`; of `MifStd` the statements `minD_true`, `any_true`, `iso_true` read in `lanes/main/agents-2026-12-23/details-read/NOTE.md`]

28. Why `Fos*` has no reader
   Old:
   > (`RoadWeakBaseFos{List,Not,Scr,Can}`) [Lean, not audited]:

   New:
   > (`RoadWeakBaseFos{List,Not,Scr,Can}`) [Lean, not read by a second reader; for the meaning of the sentences they need not be read, `lanes/main/agents-2026-12-23/audit-final/NOTE.md`]:

29. The same for `For*`
   Old:
   > (`RoadWeakBaseForRow`, `RoadWeakBaseForParse`) [Lean, not audited, `lanes/main/agents-2026-12-23/finite-formulas/NOTE.md`]

   New:
   > (`RoadWeakBaseForRow`, `RoadWeakBaseForParse`) [Lean, not read by a second reader; the meaning of the sentences does not rest on them, since `rca_main` does not contain them: `lanes/main/agents-2026-12-23/audit-final/NOTE.md`, confirmed in `lanes/main/agents-2026-12-23/details-read/NOTE.md`; `lanes/main/agents-2026-12-23/finite-formulas/NOTE.md`]

30. Two readers have seen parts
   Old:
   > (`lanes/main/agents-2026-12-23/finite-paper/PROOF.md`) [hand, not read by anyone yet]

   New:
   > (`lanes/main/agents-2026-12-23/finite-paper/PROOF.md`) [hand, not read as a whole; sections 5 and 13 in `audit-combined-16`, section 12 in `audit-finite-2`]

31. Reader of sequences and recursion
   Old:
   > (`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean, not audited].

   New:
   > (`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean; definitions of sequences read in `audit-models`, `Lin` and `WO` in `audit-finite-2`, the statements `crt`, `exists_seq`, `rec_ex`, `rec_fun`, `ca_iff_ranges` in `lanes/main/agents-2026-12-23/details-read/NOTE.md`].

32. Reader
   Old:
   > (`break_src`; no KT(Σ)) [Lean, not audited].

   New:
   > (`break_src`; no KT(Σ)) [Lean, both statements read by a second reader, `lanes/main/agents-2026-12-23/kruskal-link/NOTE.md`].

33. Reader of `rca_main`, `nat_main` (statements read here)
   Old:
   > `nat_main` says that on ℕ trees, embedding, canonical codes and their order are those of the library.

   New:
   > `nat_main` says that on ℕ trees, embedding, canonical codes and their order are those of the library [Lean, both statements read by a second reader, `lanes/main/agents-2026-12-23/details-read/NOTE.md`].

### lanes/main/stage-3/STATE.md

1. audit 33
   Old:
   > `finite_bound` (*not audited*)

   New:
   > `finite_bound` (audit 33)

2. audit C5
   Old:
   > `fro_not_least`, `fro_front` (*not audited*)

   New:
   > `fro_not_least`, `fro_front` (audit C5)

3. read here
   Old:
   > (`coloured_points`, *not audited*)

   New:
   > (`coloured_points`, second reader `details-read`)

4. audit-movers; audit 33 for `closed_om`
   Old:
   > `closedMovers_few`, `old_all`, `closed_om` (*not audited*)

   New:
   > `closedMovers_few`, `old_all` (second reader `audit-movers`), `closed_om` (found by audit 33, statement read in `details-read`)

5. audit-combined-6
   Old:
   > On the iterates (*not audited*): `takes_iff`

   New:
   > On the iterates (second reader `audit-combined-6`): `takes_iff`

6. read here; audit-combined-6
   Old:
   > *Not audited*: `restr_not_inv`, `gen_parts`, `add_news`, `add_no_news` (`BenchNrpGen`); reason for the closure and iteration,

   New:
   > Statements read in `details-read`: `restr_not_inv`, `gen_parts`, `add_news`, `add_no_news` (`BenchNrpGen`). Second reader `audit-combined-6`: reason for the closure and iteration,

7. audit-combined-6
   Old:
   > `enx`, the next exponent (*not audited*)

   New:
   > `enx`, the next exponent (second reader `audit-combined-6`)

8. audit-combined-6
   Old:
   > `any_ceiling`, `above_eps` (*not audited*)

   New:
   > `any_ceiling`, `above_eps` (second reader `audit-combined-6`)

9. audit-combined-6
   Old:
   > (`BysSee`, *not audited*)

   New:
   > (`BysSee`, second reader `audit-combined-6`)

10. audit-combined-6
   Old:
   > (`Ctt*`, *not audited*)

   New:
   > (`Ctt*`, second reader `audit-combined-6`)

11. read here
   Old:
   > `plain_fails` (*not audited*)

   New:
   > `plain_fails` (second reader `details-read`)

12. audit C4
   Old:
   > at ω `omega_differs` (*not audited*)

   New:
   > at ω `omega_differs` (audit C4)

### lanes/main/weak-base/EXPOSITION.md

1. read here
   Old:
   > *(hand, `look-std`, no second reader)*

   New:
   > *(hand, `look-std`; second reader `details-read`)*

