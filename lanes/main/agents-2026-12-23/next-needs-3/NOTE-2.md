# What the 134 inbox modules change for the nine main targets, and what is free

25 December 2026, 00:25 CST. Claude Opus 5.6, lane C, order `next-needs-3`. Reading only: no proof, no Lean run. `NOTE.md` in this folder is an
older note by another agent (24 December, 16:22; both its targets are done) and is unchanged.

**Weak points.**
- **Only two of the nine targets have a free step of their own: 1 (RANK) and 8 (One measure, part (a)).** For the other seven, the smallest open statement I found lies in a blocked row. Steps 3–5 below do not move a main target.
- Grades come from `integrate-dot-1`, `integrate-gemini-7` and the pages; I did not compare the new statements with their modules again.
- The four modules on E named under target 4 were read only through their unsigned note; nobody has checked them.
- Steps 1 and 3 are ideas from this reading. I found no earlier trial in ROADMAP, DETAILS, OPEN-TARGETS or the cross-root pages, and did not search the 2271 notes for one, except by the words "Bashicu" and "BMS" (hits A-R796, A-R804, not opened).

## The nine targets

| Target | What the new theorems change | Smallest open statement now | Free for us |
|---|---|---|---|
| 1 RANK (W) | Dot: the call with every number of aims on valid tapes with stable prefix whose tails meet `RowsFit` (`close2_grow`, `over_grow`); D₂ has a rank iff the 19 rows + 2^(m+1) moved copies have one, for every m (`D2_rank_iff_stripes`). Gemini: 11 of the 23 tapes of width 6 give no rank above width 5; 12 are left, 9 of them limit tapes | a rank for that one family; its last row reads a pair and an older alias at once (rows 3, 31) | **yes**: bounds for R (steps 1, 3) |
| 2 WITNESSES (F) | all n < 32 for d = 4 (`every_d4_lt_32`, under total F); the two-source argument stops at d = 8 | the triple for d = 4, n = 32; for d ≥ 8, n = 4d (rows 2, 8, 27) | no |
| 3 CLOSURE on I | Dot: if S is no positive core, then for the last cut a and the point b, either b is a positive core or one lies between, with rows of every finite width. No case is excluded | b a positive core; the two alternatives (rows 4, 6) | no; also parked without a new idea |
| 4 CLOSURE on E | walls up to ε₀·ω^(ω·2+1). Unchecked (`e-wall-limit-omega-sq`): S_E = C_E follows from one wall at each limit of walls; the wall after ε₀·ω^(ω²) | if the check holds: the wall at a general limit of walls; otherwise the cases of `left_three` (rows 5, 26) | no; the check itself is step 5 |
| 5 CROSS-ROOT | names below φ(ω+1,0) (`names_tabOmPlusOne`); a call can lead out of `OrdE` (`call_leads_out`); the a·ω law is false in general | a computable table from φ(ω+1,0) to C (13, 25); `LimitStep` (32); `Finds` for `OrdC` (1) | no |
| 6 MIXED-MINIMA | one word cannot carry a small failure to 4 and 256; necessary laws at places 7–10 | the five statements of `seed_criterion` (rows 11, 30) | no |
| 7 RECOVER | no edge, or one point: invariance for any finite number of points | two points with equal tables for n = 6 (rows 12, 24) | no |
| 8 One measure | nothing | (a) `ShortRest` (`all_iff_rest`); (b) rows 21, 22, 29 | **yes**: (a), step 2 |
| 9 Track A | the two known ways to a yes at (0,7) are excluded; tables up to κ₄ do not decide `Inv` | (0,7) (rows 20, 28) | no |

## Free steps, by how much they would move a main target

1. **A general lower bound for R by matrices (target 1).** Look for a computable, order-preserving map from the standard Bashicu matrices with three or more rows to valid tapes that takes expansion to calls. Together with well-founded tapes it would replace single attained ranks by one law. First stage, small: two rows, by program, against the known ranks. *Difficulty: high; that the first stage fits is open, and a failure there ends the step cheaply.* Limits: no new single rank, and not D₂'s family (row 31); if the map needs a rank for a tape there, stop.
2. **`ShortRest` (target 8 (a)).** Are its hypotheses consistent together, and if so, is every well-founded iterate of length θ a level of L[V′]? First stage: does a short level with a well-founded iterate below a long V′ lie in L[V′]? That would suffice. *Difficulty: medium to high; earlier rounds found neither proof nor counterexample.* No other part of the programme is known to need (a), and closing it is before the user (question 7), so ask first.
3. **Compare Qi's tapes with the outside iBLP segment (target 1, reading and program).** Its well-order below D = I[0][3][0] is proved in Lean without large cardinals (`iblp030`, checked in `outside-z2`). Do its diagrams and its operation agree with valid tapes and calls on a common part? If so, ranks there follow from one theorem. *Difficulty: low for the comparison, unknown for a transfer.* The order type "Z₃" is on paper only and must not be used. No licence for the whole: cite, do not copy.
4. **"A standard matrix covered by another is not larger", as finite combinatorics** (`patterns-matrices`, section 8, no. 2). It would give the well-order of the two-row matrices from Carlson's theorem in a weak theory. *Difficulty: medium.* Moves components 5 and II-3, none of the nine. Best after `matrix-lower`, which is running.
5. **Check and file the four `JointPinsClosure*` modules on E** (`WallLimit`, `TransfiniteEngine`, `OmegaMulTower`, `OmegaSqCompression`; not committed, note unsigned). *Difficulty: low; one agent, one build.* No progress of ours, but it decides what the smallest open statement of target 4 is. It needs an agent who only compares statements and does not go on into rows 5 and 26.

**Not proposed.** An upper bound for R under a weaker hypothesis than a normal measure: it may be near (`ranked_of_erdosOmega` exists, and
`rank_lt_posStageOneI` needs only a certificate), but "weaker rank hypotheses" is in the block shelved by the user. The hypothesis of `patterns-matrices`,
section 6, for N = 3 bears on the parked WALLS3. Both are for the user to reopen. Running already, not counted: `matrix-lower`, the size bound for the names
of gamma-upper, `finite-tapes-exact`, `kt-upper`.

## Only for another agent

- **Dot:** the family of D₂ (row 31); the raised family for d = 4, n = 32 and d = 8 (row 27); the two cases on I (row 4).
- **Gemini:** the table from φ(ω+1,0) to C (row 25); `CovECovAAgree` and `OneCopy`, whose drafts are unfinished (rows 18, 32); equal tables for n = 6 (row 24); (0,7) (row 20); the general limit of walls on E (rows 5, 26). Results stay provisional until checked.
- **Either:** the seed statements (rows 11, 30), where an impasse is on record, so only with a new idea.
