# roadmap-read: reading of ROADMAP.md, and a shorter version as a draft

24 December 2026, Claude (Opus 5.6), subagent. Read as a whole: `ROADMAP.md` at commit b449033 (unchanged at 4497404), and `ROADMAP-DETAILS.md`, but in its part "3. One measure" only the beginnings of the paragraphs from "Names of measures" to "Plain definitions", and not the paragraphs on games and ideals, systems of equations, finite languages and products, products (`pcl`, `frl`, `sds`), and comparison and names. No new mathematics, neither file edited. Draft: `ROADMAP-draft.md` in this folder, 28 kB in place of 41 kB; about 8 kB of it are the parts copied word for word.

## 1. Errors and too strong sentences in ROADMAP.md

1. **Head: "every sentence that was cut stands unchanged in ROADMAP-DETAILS.md" is false.** Results of the last two days were entered only in ROADMAP.md: covering by rows (`rcov_wqo`, `not_before`, `no_relation`, `tree_rows`), `wf_measure`, `wf_long`, `takes_iff`, `closed_rep`, `whole_prv`, `every_prv`, `Kru.wo_of_ktl`, `ktl_iff`, `ktl_remark_prv`, `cov_nd_prv`, and the names of the derivable sentences for `rep S`. Texts in section 5.
2. **Row `rep S`: a sentence has lost its subject.** "that it exists on the names over every infinite well-order is equivalent to ACA₀" means the map ω·ξ; after two insertions "it" points to the set of patterns for β + ξ.
3. **Row `rep S`: "for β with a fixed number of terms", "a fixed number m ≠ 0 of points".** Proved for each *ordinary* (standard) number, one sentence for each. In a model of RCA₀ "fixed" can also be a nonstandard number, and there it is not proved.
4. **"So patterns on the points alone say nothing about the measure".** Proved for patterns made from order and the maps given by index maps, and for relations given by bounded formulas with parameters; whether such a formula holds does depend on V, as the sentence before says. The draft has the limits next to the sentence.
5. **ONE MEASURE (a), "Settled by": "answered"** stands beside a list of five open points. Draft: "closing proposed, the user decides".
6. **2b: "a shortest Mixed tape of its rank"** leaves out "over the same base".
7. **In DETAILS: `inner_fails` without the hypothesis that V is normal at all levels.** ROADMAP.md has it, DETAILS not. Text 20.
8. **Blocked rows: the line "Rows: …" does not name row 23**, though the sentence before says 23 rows. Left as it is, as told; you decide.

## 2. Out of date

- Head: "01:45 CST"; the text goes to 06:50.
- "Not audited" at `closedMovers` (read in `audit-movers`), at `takes_iff`, `two_same` and at `wf_long` (both `audit-combined-6`).
- Open questions: the library `revmat` "for the proof about RCA₀" is called less urgent; its purpose has been reached without it (`kt_cod_prv`). On `Own` the review now recommends "no" (its addition of 24 December); the roadmap does not say so.
- DETAILS still says "not audited" at six parts that `audit-combined-6` has read. Texts 4 to 6, 8, 11, 13.
- Running now, so not in the draft: `RoadMixedRecog*` (the relation on all recognized tapes in Lean), `RoadWeakBaseRcm*` (covering by rows over RCA₀), `RoadWeakBaseRet*` (restriction for one m). When they end, section 2b and the page on RCA₀ change, the draft hardly.

## 3. Too long, repeated

| Place | Words | In the draft |
|---|---|---|
| Row `rep S`, cell "Decision 7" | 645 | 3 sentences; RCA₀ in one paragraph below the table |
| Row FINITE PROOF, cell "State" | 621 | 124: missing, done, for the reader |
| "What the embeddings of `mrb` can show at most" | one paragraph | three points: the measure, the ordinals, RCA₀ |
| Row "3. calculi" | 253 | the levels are not listed a second time |
| Row 2b | 239 | about 100 |
| "Open questions to the user" | one sentence with inserted sentences | a table of the 8 questions of the review, with its recommendations |

Said two or three times: that a derivation exists and none is written down (3); that no outside reader has read the proof (3); the results on ε₀ and on the points (table, paragraph, row (b)); `blk` and `Own` (table of DETAILS, open questions); the results over RCA₀, which have a page of their own.

## 4. The draft

- **Same headings, same tables.** One change of form: in the tables of stages, active targets and queue the column "Lacks" or "Open" now stands before "Has" or "State", and the table of levels begins with those that do not pass. If you do not want this, only the columns have to be exchanged.
- New: a list "What is not proved" at the start of "Where this is going"; pointers to the five pages in words; "*Second reader*" explained; a rule in the head that new results go to DETAILS first. The last one is a proposal: without it the file will grow again.
- **Copied by script, byte for byte** (`scratch/make.py`): Rule for targets; Later; Blocked; Pruned with the row of user decisions; Decisions 1 to 9; When to change course. The same script checks that each clause with a row number occurs unchanged.
- **Checks:** 13 headings equal; every theorem name of ROADMAP.md occurs in DETAILS after the texts of section 5 (`scratch/names.py`); each fragment that is neither in the draft nor nearly word for word in DETAILS was looked up by hand (`scratch/cut.py` lists them); each old text occurs exactly once (`scratch/texts.py`).
- **Not checked:** the theorems themselves; the grades and readers in rows that I left as they were; the parts of DETAILS not read, named above; the draft cuts nothing that belongs there.
- The coordinates of a sentence can move from ROADMAP.md to DETAILS with other words; the claim is that the content stands there, not the wording.

## 5. Texts for ROADMAP-DETAILS.md

To be installed before the draft. A block after another old text means: insert there.

1. Head: what the file is for now
   Old:
   > Added here: this paragraph, the small headings (####)

   New:
   > Since then results are entered here first, and ROADMAP.md, shortened again on 24 December, says only what follows from them. Added here: this paragraph, the small headings (####)

2. Head: date
   Old:
   > State of 23 December 2026, 14:13 CST. Through A-R2459

   New:
   > State of 23 December 2026, 14:13 CST, for the parts without a later date; the parts on moving maps, named maps, RCA₀ and the finite proof go to 24 December, 07:00 CST. Through A-R2459

3. Reader of `closedMovers_few`, `old_all`
   Old:
   > every finite set is a copy of a `Closed` pattern (`old_all`).

   New:
   > every finite set is a copy of a `Closed` pattern (`old_all`) [Lean, second reader: `lanes/main/agents-2026-12-23/audit-movers/NOTE.md`].

4. Reader
   Old:
   > [Lean, not audited; `lanes/main/agents-2026-12-23/closure-fixed/NOTE.md`]

   New:
   > [Lean, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`, for `ceiling` `lanes/main/agents-2026-12-23/audit-rep/NOTE.md`; `lanes/main/agents-2026-12-23/closure-fixed/NOTE.md`]

5. Reader
   Old:
   > [Lean, not audited; `lanes/main/agents-2026-12-23/exponent-next/NOTE.md`]

   New:
   > [Lean, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`; `lanes/main/agents-2026-12-23/exponent-next/NOTE.md`]

6. Reader
   Old:
   > [Lean, not audited; `lanes/main/agents-2026-12-23/content-test/NOTE.md`]

   New:
   > [Lean, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`; `lanes/main/agents-2026-12-23/content-test/NOTE.md`]

7. From "Open questions": what is not claimed on `blk`
   Old:
   > So the first way of decision 7 can be met by a level without content.

   New:
   > So the first way of decision 7 can be met by a level without content. Requirements 4 and 5 (strength from both sides, use in a proof) are separate; nothing is claimed about them for `blk`. If decision 7 gets a condition with `Own`, the list of relations "without maps" has to be fixed with each level.

8. Reader
   Old:
   > **Along iterates** [Lean, not audited; `lanes/main/agents-2026-12-23/named-iterates/NOTE.md`]

   New:
   > **Along iterates** [Lean, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`; `lanes/main/agents-2026-12-23/named-iterates/NOTE.md`]

9. Name `takes_iff`
   Old:
   > and S x = y iff it takes κ_x to κ_y (`takes_any`)

   New:
   > and S x = y iff it takes κ_x to κ_y (`takes_iff`, `takes_any`)

10. Name `closed_rep`; reason for "excludes"
   Old:
   > and `Lies`, `Few`, `Common` hold. These clauses

   New:
   > and `Lies`, `Few`, `Common` hold. For β + ξ and ω·ξ these clauses, the five parts and finite least closed supersets are one theorem, `closed_rep`. These clauses

11. Reader
   Old:
   > [Lean, not audited, `RoadCrossRootMainBenchRpc{Abs,Typ,Two,Det,Mov,Its}`;

   New:
   > [Lean, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`, `RoadCrossRootMainBenchRpc{Abs,Typ,Two,Det,Mov,Its}`;

12. The example
   Old:
   > (Tuples of one type need not have the same images.)

   New:
   > (Tuples of one type need not have the same images: for ω·ξ the pair (0, ω^(ω+1)) has the type of (0, ω^ω) and cannot go to it.)

13. Reader
   Old:
   > [Lean, not audited, `RoadCrossRootMainBenchMms{No,Map,Hul,Rep}`;

   New:
   > [Lean, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`, `RoadCrossRootMainBenchMms{No,Map,Hul,Rep}`;

14. Names of the sentences for one named map
   Old:
   > Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀.

   New:
   > Names of the sentences that RCA₀ derives, where the text above gives only the theorem about models: for ω·ξ over ω + Y closed supersets, least copies, one comparing set, one set for occurrence, recovery, minimal elements: `Omc.supM_prv`, `leaM_prv`, `cmpPM_prv`, `occM_prv`, `recM_prv`, `minM_prv`; recovery for β + ξ: `Omc.recB_prv`; representation and isomorphism: `Omr.repM_prv`, `repB_prv`, `isoM_prv`, `isoB_prv`; `Lies` and `Few`: `Lsn.liesM_prv`, `liesB_prv`, `fewM_prv`, `fewB_prv`; for β + ξ one function to all least copies, minimal elements: `Hnd.leaF_prv`, `minB_prv`; the well-ordering of ω^X: `Hnd.pw_prv`. Tables with readers: `lanes/main/weak-base/EXPOSITION.md`, section 4. Not settled: whether the definitions of the relations by moving maps agree with the arithmetical ones below ACA₀.

15. A result that stood only in ROADMAP.md: covering by rows
   Old:
   > on critical names, patterns recover only the table data (`RoadRecoverPattern.named_invariant`).

   New:
   > on critical names, patterns recover only the table data (`RoadRecoverPattern.named_invariant`).
   > 
   > **Covering read from the rows.** Legal sources with the same rows have the same tree (`tree_rows`), so covering does not depend on the source that the parser finds [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-9/NOTE.md`; `lanes/main/agents-2026-12-23/rows-cover/NOTE.md`]. For canonical tapes there is also a relation given by a map of row positions, decided by a program (`rcovB_iff`): it is a well-quasi-order (`rcov_wqo`), and if it holds from U to V, then V is not before U (`not_before`). The map compares depth and label of the kept rows, not their entries [Lean, on ℕ, second reader `lanes/main/agents-2026-12-23/audit-combined-13/NOTE.md`; `lanes/main/agents-2026-12-23/rows-cover-2/NOTE.md`; over RCA₀ hand, `rows-cover`]. On all recognized tapes no reflexive relation that reads only depth and label of the kept rows excludes "V before U" (`no_relation`) [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-18/NOTE.md`; `lanes/main/agents-2026-12-23/rows-recognized/NOTE.md`]; with another nesting, computed from the entries, there is such a relation, and it is a well-quasi-order [hand, same note, with the repairs of its second reader; a version in Lean, `RoadMixedRecog*`, is being written].

16. What the seven parts are
   Old:
   > the level is one sentence true in every model of RCA₀ (`level_sentence`; it leaves out:

   New:
   > the level is one sentence true in every model of RCA₀ (`level_sentence`; its seven parts: every finite set lies in a copy of a datum, uniqueness, occurrence, least copies along well-orders, comparison, agreement, recovery; it leaves out:

17. Names `whole_prv`, `every_prv`
   Old:
   > on ℕ, minimal copies and isomorphisms are the usual ones (`minD_true`, `iso_true`)), and

   New:
   > on ℕ, minimal copies and isomorphisms are the usual ones (`minD_true`, `iso_true`); all sentences in one: `whole_prv` without the last, `every_prv` with it), and

18. Readers of `ramsey_ord`, `ramsey_nor`
   Old:
   > [Lean for the theorems, hand for the verdict, no second reader; `lanes/main/agents-2026-12-23/use-in-proof/NOTE.md`]

   New:
   > [Lean for the theorems, second reader for `ramsey_nor` and `ramsey_ord` `lanes/main/agents-2026-12-23/audit-combined-21/NOTE.md`; hand for the verdict, no second reader; `lanes/main/agents-2026-12-23/use-in-proof/NOTE.md`]

19. `wf_measure`, `wf_long` stood only in ROADMAP.md
   Old:
   > Well-foundedness is a hypothesis, proved if V is normal for all sets (`limit_iterates_wf`).

   New:
   > Well-foundedness is a hypothesis, proved if V is normal for all sets (`limit_iterates_wf`; for a normal measure on all subsets of κ `wf_measure`), and along all well-orders if V is normal on κ at a limit δ ≥ κ⁺ of L[V] (`wf_long`) [Lean, `RoadCrossRootMainPlainLong`, second reader: `lanes/main/agents-2026-12-23/audit-combined-6/NOTE.md`].

20. **Too strong:** a hypothesis of `inner_fails` is missing
   Old:
   > so at every ℵ_{α+κ}, α ≥ κ, if every set is in some L_d[V] (`inner_fails`)

   New:
   > so at every ℵ_{α+κ}, α ≥ κ, if V is normal on κ at all levels and every set is in some L_d[V] (`inner_fails`)

21. Names that stood only in ROADMAP.md: Kruskal
   Old:
   > eight labels, only equal ones comparable, are enough;

   New:
   > eight labels, only equal ones comparable, are enough; so KT_ℓ(3) gives the well-order of the canonical codes (`Kru.wo_of_ktl`); the printed embedding and the weaker one of the remark in that paper give equivalent statements (`Kru.ktl_iff`, as a sentence `ktl_remark_prv`) [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-11/NOTE.md`, `lanes/main/agents-2026-12-23/source-code-sentence/NOTE.md`];

22. The covering principle as a sentence
   Old:
   > they are `good_cod` and `no_descent_of_good` (`RoadWeakBaseRstMore`)

   New:
   > they are `good_cod` and `no_descent_of_good` (`RoadWeakBaseRstMore`; `lanes/main/agents-2026-12-23/finite-rest/NOTE.md`; the second as a sentence `cov_nd_prv` [second reader `lanes/main/agents-2026-12-23/audit-combined-11/NOTE.md`])

23. Why section 8 of the paper proof is not needed for this half
   Old:
   > The proof uses nothing about canon, the parser or print except that they are functions of the model;

   New:
   > The proof uses nothing about canon, the parser or print except that they are functions of the model (so not section 8 of the paper proof, because the order compares canonical sources);

24. Pointers
   Old:
   > ### FINITE PROOF
   > 
   > *Target:*

   New:
   > ### FINITE PROOF
   > 
   > All results over RCA₀, with what each needs and who has read it: `lanes/main/weak-base/EXPOSITION.md`; the finite proof in words: `lanes/main/mixed/EXPOSITION.md`, section 5.
   > 
   > *Target:*

