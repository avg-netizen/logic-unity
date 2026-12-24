# What the run of 23 to 24 December 2026 brought

From 23 December 22:09 to 24 December 22:10 CST. **State of this page: 24 December, 16:35; the run goes on.** Claude (Opus 5.6). No research of its own: every line repeats a project page or a Lean statement.

## Missing in this page

* Results that reached the pages after 16:35 are not in it.
* For the results marked "no" in section 2, no second reader has compared the statement with the text.
* All second readers were sessions of Claude, with one exception (Gemini, for one proof by hand). No person and no outside model has read the work.

## 1. The main targets

**Words.** A *tape* is a finite table of numbers; its *rank* is an ordinal computed by five rules. *Mixed* is a class of tapes that a program recognizes. *RCA₀* is a weak base theory for arithmetic with sets of numbers. *[Lean]* means checked by the proof assistant. Exact forms: [`OPEN-TARGETS.md`](../../OPEN-TARGETS.md) for the nine open targets, [`weak-base/EXPOSITION.md`](../../weak-base/EXPOSITION.md) for RCA₀.

**None of the nine open main targets was closed.** The largest result belongs to a tenth.

**Finite proof for Mixed (RCA₀).**
*New:* RCA₀ proves that a fixed case of Kruskal's tree theorem makes the standard forms of Mixed tapes a well-order. RCA₀ also proves: if no sequence of these forms descends, Peano arithmetic derives no contradiction. A true finite statement about tapes has the same consequence [Lean].
*Open:* an independent reader for the paper proof; whether the case of Kruskal's theorem is needed for the well-order. No derivation in RCA₀ is written down: Lean proves that one exists.

**1. RANK: do tapes with short rows reach all large ranks?**
*New:* a better lower bound for rows of length 5, and ranks for 11 tapes that no theorem covered before.
*Open:* the question itself, from length 5 on.

**2. WITNESSES: does the standard completion keep a chart minimal?**
*New:* only side results by Gemini; no new case is settled.
*Open:* the question; the first open case of the family studied is n = 4d.

**3. CLOSURE on I: S = K?**
*New:* where cuts end below S and S is a positive core, an exact condition for S = K; the part outside the first subcase is by Gemini.
*Open:* whether S = K. No case is excluded.

**4. CLOSURE on E: S_E = C_E?**
*New:* a sufficient condition: certain points, *walls*, come arbitrarily close to S_E. Gemini found all walls below ε₀·ω^ω, by one law for all finite exponents.
*Open:* where the next wall after ε₀·ω^ω is, whether walls come close to S_E, and the question itself.

**5. CROSS-ROOT: does a program find the name of the rank from the tape?**
*New:* the question for a wide class of tapes (`OrdA`) is the same as for a smaller one (`OrdC`). For `OrdC` one table of blocks would be enough, and Gemini has built its part below φ(ω,φ(ω,0)). The least number of rows of a tape with rank ε₀ is 5.
*Open:* the rest of that table, and the question for all tapes of rank below H.

**6. MIXED-MINIMA: does every Mixed tape have a least chart?**
*New:* for the shortest Mixed tape, an exact criterion: five statements about finite tables.
*Open:* all five. For no Mixed tape is it known whether it has a least chart.

**7. RECOVER: which maps show the same finite patterns?**
*New:* on one arbitrary point all movers show the same patterns. On two points this holds for some patterns; the rest is equivalent to a statement on finite tables, true for n ≤ 5 (Gemini).
*Open:* two points from n = 6 on; three or more points for movers not related by application.

**8. One measure.**
*New, comparison:* two iterates of the same length are comparable for all limit levels, if they are well-founded.
*New, calculi:* several calculi with moving maps have a representation theorem. No program decides which patterns with sums and three moving maps occur (Gemini, last steps by hand); with one map a program does, along ω (by hand).
*Open:* the remaining short levels; two moving maps; a calculus that says something about the measure itself.

**9. Track A: is every critical name a critical point?**
*New:* six more pairs settled, all yes, under total F (Gemini).
*Open:* the question; the first pair not settled is (0, 7).

## 2. The results behind it

"Reader" is the note of the second reader, `../<name>/NOTE.md`. "Total F" is a hypothesis that follows from the axiom I3. Modules are in `lean/LogicUnity/CrossRepo/`. To add a result, add a line under its target.

| Target | Result | Lean name, or kind | By | Reader | Hypotheses |
|---|---|---|---|---|---|
| Finite proof | RCA₀ derives: KT(Σ) → the canonical codes are a well-order | `kt_cod_prv`, `rca_main` | ours | audit-final | none |
| | the canonical codes are linearly ordered | `lin_prv` | ours | audit-final | none |
| | the first, for every base step with a constant number of rows, not 0 | `kt_stp0WO_prv` | Gemini, on our proof for a first row that begins with 3 | integrate-gemini-1 | none |
| | no descent of the codes → no contradiction in Peano arithmetic | `nd_pa_prv` | ours | reader-1 | none |
| | the same for the extension by set variables with comprehension for formulas without quantifiers over sets | `nd_u2_prv` | ours | read-gentzen-sets | none |
| | a finite form of covering is true, and implies the same for Peano arithmetic | `flm_true`, `flmAr_paAr_prv` | ours | kruskal-above-read, reader-1 | none |
| | Π¹₁-CA₀ derives KT(Σ) and the well-order | `pi1_kt`, `pi1_cod` | ours | kruskal-above-read | none |
| | covering of all recognized tapes ↔ one case of Kruskal's theorem | `cov_nt_prv` | ours | reader-1 | none |
| Mixed | the canonical tape is a shortest Mixed tape of its rank over the same base | `canonical_shortest` | ours | audit-combined-8 | base steps with `Jumps` |
| | canonical tape and comparison in polynomially many counted steps | `canonQi_cost`, `cmpQi_cost` | ours | audit-combined-14 | base ε; that the counter covers the work is by reading |
| 1 | supremum at width 5 ≥ s·ω + ω, s the supremum for one sequence of tapes | `five_double` | ours | no | none |
| 3 | S = K ↔ late copies keep certain rows | `eq_iff_core_heads_kept` | ours | read-closure-i | there is a last cut below S; for every z < S the next positive stage is below S |
| | the same for every positive core S | `posCore_lastCut_eq_iff_kept` | Gemini | integrate-gemini-3 | last cut, S a positive core |
| 4 | walls cofinal below S_E → S_E = C_E | `stageOne_eq_coreLimit_of_cofinal_walls` | ours | read-two-pins | every countable set bounded |
| | the wall after l = (ε₀·ω+3)·ω is l+ε₀·ω+3 | `next_wall_eq_l_add_D` | Gemini | integrate-gemini-1 | none |
| | the first wall after ε₀·ω^(k+2) is ε₀·ω^(k+2)+ε₀·ω+3+k, for every finite k | `wall_WT`, `not_wall_LT_lt_WT` | Gemini | integrate-gemini-4 | none |
| | from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is no wall | `not_wall_LOmTower_lt_add_omega` | Gemini | integrate-gemini-4 | none |
| 5 | names for `OrdA` ↔ names for `OrdC` | `namesA_iff_namesC` | ours, one step by Gemini | no | none |
| | names for products and powers over blocks for all epsilon numbers below φ(ω,φ(ω,0)) | `names_tabTrans` | Gemini, on our tables | integrate-gemini-4 | none |
| | names for `OrdC` from a table of blocks between φ(ω,φ(ω,0)) and C | `namesC_of_phiOmTop_gap` | Gemini | integrate-gemini-4 | that table: open |
| | no tape of the recursive class has a row of more than 6 entries; an exact lower bound for tapes one call before it | `treeIn_le_six`, `third_one_call` | Gemini, on our reduction | integrate-gemini-4 | second one: L ≥ 22, with L as in `cross-root/EXPOSITION.md` where `third_one_call` stands |
| | rank ε₀ needs 5 rows, and 5 suffice | `leastEps0` | ours, the proof uses 16 modules by Gemini | read-3 | none |
| | the main question ↔ one step at the limit tapes | `mainQuestion_iff_limitStep` | ours | no | none |
| | a test for the larger class `OrdE` that ends on every ranked tape | `ordE_test` | ours | no | none |
| | on `OrdE` an order read from the tapes, a well-quasi-order monotone for the rank | `covE_wqo`, `covE_rank` | ours | no | none |
| 6 | the shortest Mixed tape has a least chart ↔ five statements | `seed_criterion` | ours | no | a greedy chart given; exists under total F |
| 7 | one point: all movers agree | `one_invariant` | ours | read-4 | two movers given |
| | two points: agreement ↔ equal tables for all n ≥ 6 | `two_recover_iff_from_six` | Gemini | integrate-gemini-3 | two movers given |
| 8 | iterates of length θ are comparable, all limit levels | `limit_compare_theta` | ours | audit-late | both well-founded; θ regular, uncountable, above both |
| | a short level against a long measure on κ′ | `short_below` | ours | no | well-founded; κ′ regular, uncountable; a long measure below κ′ |
| | calculi with moving maps, with representation theorem | `mrp_rep`, `closed_rep` | ours | audit-movers, audit-rep | second one: maps β + ξ or ω·ξ |
| | points alone show nothing of the measure | `points_only` | ours | stage-3-final | relations defined from order and index maps |
| | sums with three moving maps: undecidable along ω | `compile3_iff_nat`, then by hand | Gemini | integrate-gemini-2 | quotes the theorem of Matiyasevich, Robinson, Davis, Putnam |
| | sums with one moving map: decidable along ω | by hand | ours | Gemini, compared in integrate-gemini-2 | quotes Presburger's theorem |
| 9 | (0,9), (0,10), (0,12), (2,12), (2,16), (2,n*) settled | `exactAt_root_0_9` and others, `GeminiTrackAExactTransfer` | Gemini | integrate-gemini-1 | total F |

## 3. What did not work or was ended

**Stopped by a safeguard** (rows of [`BLOCKED-OPUS56.md`](../../BLOCKED-OPUS56.md)). This says nothing about the mathematics.

| Row | Subject | Since then |
|---|---|---|
| 23 | RCA₀: must the first row of a base begin with 3? | done by Gemini: no |
| 24 | RECOVER, two points | partly done by Gemini |
| 25 | CROSS-ROOT: one rule for blocks at all levels | done by Gemini below φ(ω,φ(ω,0)) |
| 26 | CLOSURE on E: the first limit of walls | done by Gemini, and further up to ε₀·ω^ω |
| 27 | WITNESSES: the smallest case n = 4d | partly done by Gemini; the first case with content is open |
| 28 | Track A: transfer to further pairs | done by Gemini for this way |
| 29 | second reading of the proof on one moving map | done by Gemini |
| 30 | MIXED-MINIMA: carrying a small failure over to the shortest tape | open |
| 31 | RANK: the second tape of a family of width 5 | open |
| 32 | CROSS-ROOT: a program for the step at limit tapes | open |

After rows 31 and 32 the other trials on the same targets were ended by us; two on row 1 run again since 16:22, with the user's permission.

**Expectations that turned out wrong**
* Names cannot be found from the calls alone, for systems ranked by the same rules: a program must use the shape of the tape (`no_program` [Lean], no second reader). This says nothing against tapes.
* The proof of the settled question on I does not carry over to E (N:closure-e-transfer, no second reader).
* For closed sets with ω·ξ, the closure made with the maps that respect ω·ξ gives no calculus (`no_calculus` [Lean]).
* No proof was found that needs one of the calculi for one measure; the best candidate has a direct proof (`ramsey_ord` [Lean]).

**Computed, not proved**
* Width 5: of 2450 valid tapes with 5 rows, 145 have no rank by any theorem found.
* 42 of 336 tapes with 7 rows lie outside `OrdE`, by the proved test; 23 of them have the rank of a tape inside [Lean, no second reader], 19 have no answer.
* The rank of the beginning of a tape does not fix the rank after one more copy (5724 tapes, row 32).

## 4. Numbers

At 16:30, for all agents on this branch. `bash lanes/main/agents-2026-12-23/day-summary/counts.sh` prints them again; it counts up to 22:10 or to the time given.

| Number | Value | Command |
|---|---|---|
| commits | 897 | `git rev-list --count 1d835ea..bc2f777 -- .` |
| new Lean files | 773: 601 `Road*`, 46 `Gemini*`, 124 `Dot*`, 2 others | `git diff --diff-filter=A --no-renames --name-only 1d835ea bc2f777 -- lean` |
| last full build | 16370 jobs, exit 0, at commit 0c51e90 | `tail -2 lanes/main/agents-2026-12-23/clean-up-4/scratch/build-summary.txt` |
| modules that import together | 1732 | `wc -l lanes/main/agents-2026-12-23/clean-up-4/scratch/own.txt` |

New files are files filed in this time. Many `Dot*` and `Gemini*` files were written earlier and are not all checked; `PROVISIONAL-GEMINI.md` says which. Modules after 0c51e90 were built one by one, not yet in a full build.
