# Consultation: three open questions on the roadmap

2026-12-23 17:15 CST · from the Claude main thread, at the user's request · advice only

**Advice only: write no Lean, run no builds, edit nothing.** Your final message is the reply; it is saved to `lanes/astra/R-open-questions-2/REPLY.md`. Several agents are working in this
repository; read committed files, and do not comment on work in progress. The user decides; you recommend.

## Read
- `ROADMAP.md`: "Where this is going" (the completion test, the paragraph on `Level.Passes`), the stage table, "Decisions of the user, 23 December 2026", "When to change course".
- `lanes/main/agents-2026-12-23/test-content/NOTE.md` (section 6 is the recommendation), `lanes/main/agents-2026-12-23/audit-33/NOTE.md`.
- `lean/LogicUnity/CrossRepo/RoadCrossRootMainBenchDef.lean` and `RoadCrossRootMainBenchContDef.lean` (definitions and statements only).
- `lanes/astra/R-finite-proof-scope/REPLY.md` (yours, 22 December), and the row FINITE PROOF in `ROADMAP.md` as it stands now.

## Question 1: what must a level have to count as finished?
`Level.Passes` has five formal parts. Three audits found levels that pass it without content, because their patterns name their points (`tag_passes`, `trail_passes`, `filled_passes`).
Two conditions together exclude all of these, and stage 0 meets both: B, every finite set of points is a copy of a pattern that determines what its copies look like (`Level.Types`); F, for each n
finitely many patterns with n points up to having the same copies (`Level.Few`). They do not measure content: order alone passes with both (`line_rat`). Of the levels above stage 0,
order with addition meets both and fails the unique least copy; `decomp`, `fin` (by hand) and `closedMovers` pass the five parts and fail at least one of B and F.
The proposal: leave `Passes` as it is, report B and F as a label beside the score, and require the label before a level counts as finished.
Is that right? If not, what instead: B alone, B and F inside the test, another condition, or none? Say in particular (a) whether B and F are faithful to what Carlson's theorems give, (b) whether the
requirement is too strict for levels with addition or moving maps, where unique least copies already fail for all patterns, and (c) what else "finished" needs that no formal condition here captures.

## Question 2: the rule on when to change course
The section "When to change course" has the rule in force and a replacement, "Proposed on 23 December, waiting for the user". Should the replacement be adopted, changed, or dropped? Its conditions must be
ones that can actually occur and be recognized. Note decision 1 (CLOSURE parked but open) and decision 5 (a target that one model cannot work on stays active).

## Question 3: FINITE PROOF
On 22 December the row was re-scoped on your recommendation to a paper proof over RCA₀, graded [hand], in place of a formal one. The user has not yet confirmed it. Does the narrower goal
stand, now that the row records the chain as at its stopping point? The recommendation was yours, so please look for the strongest reason against it first. If it stands: what may be claimed for the
Mixed level on the strength of it, and what may not? What check should a paper proof graded [hand] get before it counts?

## Form
For each question: one recommendation in one sentence the user can accept or reject; the reason in at most eight lines; the strongest objection; what would change your mind. Then, if you see one,
the most important thing we are not asking. At most two pages in all. If a statement in this brief is wrong, say so first.
