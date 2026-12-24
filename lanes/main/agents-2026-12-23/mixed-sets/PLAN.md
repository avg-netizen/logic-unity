# mixed-sets: which finite sets of critical names are charts of Mixed tapes (plan)

24 December 2026, Claude (Opus 5.6), subagent. Nothing here is in Lean yet unless a theorem is named. "Computed" means `scratch/`: rows derived from rows by applying one word to another, on *places* only; no value of a critical point occurs. Base ε. A *Mixed set* is a set that is a chart of some Mixed tape.

## Short answer

1. **I have no definition of the Mixed sets with a reason of its own, and I advise against announcing one.** What can be written down on points is the grammar of the terms once more (section 2).
2. The strong form of your item 4, "no description on points can work", is **false**, for a cheap reason: whether a set is Mixed depends only on which rows hold on it, and it can be decided by going through the finitely many valid tapes of the right length. But that uses the parser.
3. What is true instead: **the points do not show the tape.** Each chart of a Mixed tape is also a chart of a valid tape that is not Mixed (A), and there are two Mixed tapes with different ranks such that every chart of the first is a chart of the second (B). So "a set belongs to Mixed" says less than it seems, and a set has no rank.
4. Proposal: prove 2 and 3 in Lean (small), and change the second of the three theorems in the paragraph for the user (section 4).

## 1. What the parser demands, and where it can be read

The parser (`decode`, `descend`, `readMove`) compares the table, literally, with rows that it prints itself. It never asks whether a row is true.

| Demand | On the points? |
|---|---|
| The tape begins with the stem and the five rows of the seed (`prefix_take`) | That these eight rows *hold*: yes. That they are *the rows chosen*: no, see A |
| 8 rows, or at least 24 (`beyond`, base ε) | Yes, the number of points. Consequence: C |
| At each place one row of a prescribed shape: the base steps, longer after each *raise* | That such a row holds: yes. That it is the one in the table: no |
| A link `(0,1,2,c,n,n+1)/3` names an event c of the same piece | That it holds for c: yes. Which c is named: **no**, see B |
| A block is a copy of the tape of q or of a kid, with 3, 4, … moved to a, b, b+1, … | The rows of the copy: yes; it even is a chart, see D. That the block *begins here and ends there*: only through the table |
| First, longest or missing: the parser has no such demand on true rows | (`readS` speaks about sections of the table, not about truth) |

**A. The fifth row.** Row 4 gives a word k: 0→3, 1→4, 2→5, row 5 a word h with critical place 3 and 3→4→5→6. Then h·k has critical place 0 and 0→4, 1→5, 2→6. So `(0,1,2,4,5,6)/3` holds on every chart of a Mixed tape. Put it in place of row 5: the tape stays valid and has the same length, all charts of the old tape are charts of the new one, and the new one is not Mixed, by `prefix_take`. [hand; computed, `der.log`]

**B. Links.** *Lemma.* Let 0→1→2 hold, let `(0,1,2,c,e,e')/3` and `(0,1,2,e,n,n')/3` hold with c < e < e' ≤ n < n'. Then `(0,1,2,c,n,n')/3` holds. *Proof.* Let g be the word of the second row, k that of 0→1→2, f that of the first row. p = g·k has critical place e and e→n→n'. So p·f has critical place 0 and 0→c, 1→n, 2→p(e') with n < p(e') ≤ p(n) = n'. If p(e') lies below n', the last point can be raised (`raise_row`). ∎ [hand]
So a link that names a link e may as well name what e names. *Example:* the terms *move s s (s) w* with w = 012 and w = 011. The tapes have 47 rows and differ in the last one only: `(0,1,2,46,47,48)/3` against `(0,1,2,25,47,48)/3`. **Every chart of the first is a chart of the second**, and the first has the larger value (x·ω^ω against x·ω² in the word) [computed, `link.log`]. Repeated: every Mixed set is a chart of a Mixed tape in which all links name kids [hand; the nested case only looked at].

**C. Beginnings.** If F is total, a Mixed tape with 24 rows has a chart. Its first 11 points form a closed set (`Clo`) that is not Mixed, since no Mixed tape has 9 rows. So no condition of the kind of `Clo`, one demand at each place that does not depend on the number of points, describes the Mixed sets. [hand]

**D. Parts.** In every block tested (nine copies of the seed in three tapes; in six larger tapes one sub-term each, of 24, 30 or 46 rows) the points 0, 1, 2 together with the block are a chart of the tape of the sub-term: also the three rows of the stem hold there, which the table does not list. [computed for these, `der.log`, `part3.log`; in general a conjecture]

## 2. Candidates for a definition, and decision 7

| Candidate | Reason | Verdict |
|---|---|---|
| (i) For each place a row that holds can be chosen so that the table is Mixed | none | the question itself, with the parser |
| (ii) Built from charts of the seed by steps on sets: a part that is a Mixed set, base steps, parts for q and the kids, links | the grammar of terms | could be made exact, D is its first half; **not independent**: the steps are read off from *move* and *raise*, which were chosen for functions on ordinals and not for embeddings |
| (iii) The relation "c before n": some word has critical place 0 and sends 0→c, 1→n | independent: it is about maps, and by the proof of the lemma it is transitive | says something about all closed sets; I see no way from it to Mixed |

I apply to my own candidates the test that I applied to B's: is the reason older than the theorem wanted? For (ii) it is not. That would be a representation theorem of the grammar for itself. For (iii) it is, but no theorem on Mixed follows.

## 3. Claims, first step, what would refute them

| | Claim | Hypothesis | Lines | Chance |
|---|---|---|---|---|
| 1 | Two lists with the same rows (`SameRows`) are both Mixed sets or both not; "Mixed set" is decidable | none | 60 | 95 % |
| 2 | A: each chart of a Mixed tape is a chart of a valid tape of the same length that is not Mixed | none | 100 | 95 % |
| 3 | B: the lemma, and the two tapes with different ranks | none for the inclusion and the ranks; that charts exist needs total F | 200 | 90 % |
| 4 | C: a closed set that is a beginning of a Mixed set and is not Mixed | total F, which follows from a large cardinal | 80 | 90 % |
| 5 | D in general, by induction on the term | none | 600 to 1200 | 55 % |

The estimates are guesses; my last one was much too high. **First step:** the lemma of B, since 2 and 3 use the same tool (a word applied to a word, read on rows). **What would refute:** for 3, a chart of the first tape on which the last row of the second fails; for 5, a sub-term with a stem row that fails on some chart. A row that is merely not derived does not refute anything: with two rounds of derivation row 3 is missing in all six larger tapes, with three rounds it is there.

I propose 1 to 4, and 5 only if you want (ii) as a theorem on parts, without calling it a representation theorem.

## 4. The sentence for the user

Now (`audit-closed/NOTE.md`, section 5): "Second: the sets that belong to Mixed can be recognized from their points and movements, not only from the way the table was written." Proposed, once 1 to 4 are proved:

> Second: a description of the sets that belong to Mixed which has a reason of its own. A program can decide whether a set belongs to Mixed, but only by trying tables. The set does not show its table: each such set also fits a table outside Mixed, and there are two Mixed tables of different rank such that every set that fits the first also fits the second. We have no such description, and it is possible that there is no natural one.

## 5. Limits, and what was not checked

- **Row 11, stopped there:** whether B also settles `TypesC` for Mixed tapes. By `no_type` it would be enough to have a chart of the second tape that is no chart of the first and becomes one when its last point is raised. That compares least last points.
- Rows 12 and 18 were not reached. The ranks in B are compared by the library's order of Mixed terms, not by an order on rows of all valid tapes.
- The lemma was also tested on names below 8, 11 and 14 with my own tables (`lemma.log`): 0, 3 and 10 cases, no failure. **All have e' = n**, so the step with `raise_row` is untested by numbers; the example of B has e' = n too.
- The derivations use the generator `skel.py`/`star.py` of `rows-cover` and `rows-recognized` for the tapes, and trust it. `skel.py` also gives the order of the two values in B. In Lean both would come from the library.
- No safeguard stop.
