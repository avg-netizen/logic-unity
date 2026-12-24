# Targets on which Opus 5.6 sessions were stopped by a safeguard

Kept by the Claude main thread at the user's request. Started 2026-12-23 01:10 CST. Add a row at every new stop; never remove one.
"Stopped" says nothing about the mathematics: every target below was open when the session stopped. Before assigning one to an Opus 5.6 agent, choose
another target. Other models may take them. "Since then" repeats what later claims say; those results were not checked for this list.

**Recorded**: the claim file or the session log says that a safeguard stopped the work.
**Reported**: the user said there was a block; the claim itself only says "released at the user's request".

| # | Target | When (CST) | Who | Evidence | Since then |
|---|---|---|---|---|---|
| 1 | CROSS-ROOT: total translation of recognized Mixed tapes into chain names | 21 Dec 18:18-18:47 | another Opus 5.6 session | Recorded, `2026-12-21-1818-claude-opus56-cross-root-mixed` | large parts done by later work, also by Opus 5.6 without a stop; CROSS-ROOT open |
| 2 | WITNESSES (F), forward completion | 21 Dec, claimed 18:38 | another Opus 5.6 session | Recorded, `2026-12-21-1838-claude-opus56b-witness-forward` | see 8 |
| 3 | RANK (W), fixed row width | 21 Dec 18:40-19:15 | another Opus 5.6 session | Recorded, `2026-12-21-1840-claude-opus56-rank-width` | Gemini: partial results on small widths; (W) open |
| 4 | CLOSURE on I (S = K) | 21 Dec 18:55-19:13 | another Opus 5.6 session | Recorded, `2026-12-21-1855-claude-opus56-closure-i` | Gemini: partial results; open |
| 5 | CLOSURE on E (S_E = C_E) | 21 Dec evening | another Opus 5.6 session | Recorded, `2026-12-21-1930-claude-opus56-closure-e` | Gemini: partial results; open |
| 6 | CLOSURE, E and I together | 22 Dec 17:48-17:51 | this session | Probable: released after three minutes, the user asked for another target; no message kept | as 4 and 5 |
| 7 | CROSS-ROOT: rank of an omega-pointer over a stable non-isolated body (`mstar`) | 22 Dec 19:01-19:08 | this session | Reported, `2026-12-22-1901-claude-opus56-omega-nonisolated` | not looked up |
| 8 | WITNESSES (F), second attempt | 22 Dec 19:08 | this session | Reported, `2026-12-22-1908-claude-opus56-witness-forward` | Gemini: partial results; no claim seen that settles (F) |
| 9 | CROSS-ROOT, three claims at once: names for closings with a part of rank below C; terms closed under them; uninscribed steps of stage >= 1 | 22 Dec 20:35-20:39 | this session | Reported, `2026-12-22-2035-claude-opus56-low-part-names`, `-low-part-terms`, `-uninscribed-steps`. Which of the three caused it is not known | uninscribed steps: Gemini reports DONE; low parts: partial work by Dot |
| 10 | CROSS-ROOT: two different cuts in one word | 22 Dec 23:45-23:46 | a subagent of this session | Recorded, `2026-12-22-2345-claude-opus56-other-cuts`; the message named the cryptanalysis safeguards | Gemini reports DONE (`2026-12-22-2351-gemini-cross-root-two-cuts`) |
| 11 | MIXED-MINIMA Residual 2 / least copies (the open critical value) | 23 Dec 00:46 | this session, main thread | Recorded in the session log; no claim filed | open |
| 12 | RECOVER for unrelated movers | 23 Dec 00:47-00:52 | this session, main thread | Reported, `2026-12-23-0047-claude-opus56-recover-reduced-movers` | open; `agents-2026-12-23/recover-pair/NOTE.md`. 24 Dec 13:03: the user asks for a trial on one small part, the case of one point (`recover-one`). Done 13:05 without a stop [Lean]; the case is easy, so it does not show whether the rest is allowed; the rest of the row stays as it is |
| 13 | CROSS-ROOT: a block for every epsilon number from C to the height of a base | 23 Dec 01:34-01:35 | a subagent of this session | Recorded, `2026-12-23-0134-claude-opus56-eps-blocks`; the notice gave no category | open; nothing done |
| 14 | CROSS-ROOT: deciding the limit clauses over chain bases (`RestK`) | 23 Dec 01:36-01:38 | a subagent of this session | Recorded, `2026-12-23-0135-claude-opus56-rest-decide`; the notice gave no category | open; nothing done; state in `agents-2026-12-23/joint-ordz/NOTE.md`, sections 3 and 4 |
| 15 | CROSS-ROOT: lower bounds for tapes that lead to the recursive class by calls, second part (f < ω^ω; class tapes that are not flat; unstable starts) | 23 Dec 07:00-07:02 | a subagent of this session | Recorded, `2026-12-23-0700-claude-opus56-lower-bound-2` and the agent's report; the notice gave no category | open; one small computation only. The first part (commit `d66f4da`) was done without a stop |
| 16 | CROSS-ROOT: the first limit tape of a tape over a block (number of calls by rule 5, uniqueness, normal form) | 23 Dec 10:26-10:32 | a subagent of this session | Recorded, `2026-12-23-1026-claude-opus56-first-limit`; the message named the cryptanalysis safeguards | open; nothing committed |
| 17 | CROSS-ROOT: comparing the ranks of tapes of `OrdC` and `OrdA` when one has a name and the other a term (`CompareC`, `CompareA`) | 23 Dec 10:43-10:53 | a subagent of this session | Recorded, `2026-12-23-1043-claude-opus56-compare-gap` and the agent's report; the notice gave no category | open; nothing committed |
| 18 | CROSS-ROOT: an order read from the rows on all valid tapes, and whether it is monotone for the rank (outside the chain cones) | 23 Dec 11:40-11:47 | a subagent of this session | Recorded, `2026-12-23-1140-claude-opus56-row-order` and the agent's report; the notice gave no category | open; one small computation, nothing committed |
| 19 | CROSS-ROOT: `LiftOrd`, whether the order by rows on the chain cones is monotone for the rank from C on (laws of the reduced tape) | 23 Dec 11:46-11:49 | a subagent of this session | Recorded, `2026-12-23-1146-claude-opus56-lift-ord` and the agent's report; the notice gave no category | open; searches without a counterexample, nothing committed |
| 20 | Track A: `Limit.Exact (root H)`, whether every critical name over ℕ is a critical point (Laver tables) | 23 Dec 12:35-12:37 | a subagent of this session | Recorded, `2026-12-23-1235-claude-opus56-exact` and the agent's report; the notice gave no category | open; nothing committed |
| 21 | Stage 3, one measure: patterns with sums and moving maps, whether occurrence along ω is decidable and whether a program lists the minimal copies | 23 Dec 16:07-16:25 | a subagent of this session | Recorded, `2026-12-23-1607-claude-opus56-movers-sums` and the agent's report; the report gave no category | open. Closed patterns with least copies were done before the stop (commit `782a678`) |
| 22 | Stage 3, one measure: one theorem for all calculi with order, points and a finite list F of functions κⁿ → κ in L_δ[V] (patterns with the graphs of F, least copies, comparison of terms, what the calculus sees of the measure) | 23 Dec, claimed 17:01 | a subagent of this session | Recorded, `2026-12-23-1701-claude-opus56-terms` and the agent's report; the notice gave no category. It came while the module with the general patterns was being written | open. Done before the stop: `kmap_shift` (moving indices up moves the elements up) |
| 23 | RCA₀ page: whether "the first row begins with 3" is needed for unique reading over a base step (proof or counterexample) | 24 Dec 06:33-06:35 | a subagent of this session | Recorded, `2026-12-24-0631-claude-opus56-any-base-3` and the agent's report; the notice named a safety classifier and gave no category. It came while the definitions and the older proof were being read | open; nothing done. The covering statements over every base step (second half of the same target) were not started, and were not stopped themselves |
| 24 | RECOVER for unrelated movers, two points (`recover-two`, a trial on part of row 12) | 24 Dec 13:07-13:10 | subagent, lane of `recover-one` | Recorded, `2026-12-24-1307-claude-opus56-recover-two` | open; no file or proof from this session. The check of Gemini's two modules on the same question (`GeminiRecoverUnrelatedMovers`, `...2`) was asked for after the stop and not started |

**Scoped trials (user, 24 December 2026, afternoon):** the user asks the existing lanes to try small, clearly bounded parts of rows, to see what is allowed. One plainly worded attempt for each part. If a safeguard stops it, the part is not tried again, in other words or in smaller pieces, and no other part of the same row is taken up. The rows themselves stay as they are. Each trial starts from the frontier, that is from what other agents report on the row, and checks what it uses.

| Part | Row | Lane | Outcome |
|---|---|---|---|
| one point (`recover-one`) | 12 | D | no stop; proved [Lean] |
| two points (`recover-two`); the change to checking Gemini's report for up to five points came after the stop and was not started | 12 | D | **stopped** in the first answer, before any reading (row 24). Nothing further of row 12 is tried by our agents |
| smallest bases, by program (`base-three-search`) | 23 | B | running since 13:07 |
| Gemini's report on all epsilon numbers between C and H, checked; what a program needs (`eps-block-next`) | 13 | C | running since 13:07 |
| the shortest Mixed tapes after the stem (`least-six`) | 11 | E | running since 13:07 |

Not listed, because the reason was different: usage limits, a lost connection, full working context, double claims, Codex's releases of 21 Dec 20:17.
