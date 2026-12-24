# Does an open item depend on Gemini's results on uninscribed steps and two cuts?

24 December 2026 · Claude (Opus 5.6), subagent · rows 9 (part) and 10 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1338-claude-opus56-check-uninscribed`.

**Answer: no. The two modules were therefore not opened or checked.** Nothing is said here about whether they are right.

## Missing

- No verdict on `GeminiCrossRootUninscribedSteps` and `GeminiCrossRootTwoCuts`: statements, hypotheses, headers and memos are unread.
- The answer rests on our own files as they stand today: a text search, and our record of the reductions. It is not a theorem that these shapes can never matter.

## Why

- **Lean:** no module in `lean/LogicUnity/CrossRepo` imports or names either file, apart from the two files themselves. No statement in `RoadCrossRootMainOpen` mentions uninscribed steps or two cuts.
- **`NamesC`:** what is recorded as missing is a table of blocks for the epsilon numbers from ζ_ω on and below C (`namesC_of_zetaOm_gap`). Neither topic occurs there.
- **`NamesA`:** for the wider classes behind `OrdA` both shapes were left out on purpose (`wide-class`, `wider-letters`, `wide-reader`). No recorded step towards `NamesA` uses them.
- **`MainQuestion`:** it is about all valid tapes of rank below H, so it covers these shapes too. But a law for two special shapes neither settles it nor is a step in a recorded reduction. It would add at most one more class of tapes with names.
- **`AllRanked`:** the known results are by the number of rows, by class, or from a normal measure. None uses the two topics.
- **ROADMAP:** the CROSS-ROOT row only gives the status ("another model reports a proof, not checked by us"). `STATE.md` lists both among the open shapes. `next-needs`, section 2, lists the two proofs under "no idea or no user exists".

**When a check would be worth the time:** if someone wants to extend the class of tapes with names by these shapes, or to enter the two results on a page.

## Texts

One thing in `STATE.md` is out of date: both modules have been in the repository since commit cf86875 (23 December). They are still not checked. Each old passage occurs once.

1. Old: "for the uninscribed steps Gemini reports a complete one, not filed and not checked: `lanes/main/BLOCKED-OPUS56.md`, entry 9"
   New: "for the uninscribed steps Gemini reports a complete one, filed as `GeminiCrossRootUninscribedSteps`, not checked; no open item depends on it, N:check-uninscribed: `lanes/main/BLOCKED-OPUS56.md`, entry 9"
2. Old: "(Gemini reports a result on two different cuts in one word, not filed and not checked: entry 10 there)"
   New: "(Gemini reports a result on two different cuts in one word, filed as `GeminiCrossRootTwoCuts`, not checked; no open item depends on it, N:check-uninscribed: entry 10 there)"
3. `PROVISIONAL-GEMINI.md`, old: "| `GeminiCrossRootUninscribedSteps` | uninscribed steps done |"
   New: "| `GeminiCrossRootUninscribedSteps` | uninscribed steps done. Not checked; no open item depends on it (N:check-uninscribed) |"
4. `PROVISIONAL-GEMINI.md`, old: "| 10 | `GeminiCrossRootTwoCuts` | done |"
   New: "| 10 | `GeminiCrossRootTwoCuts` | done. Not checked; no open item depends on it (N:check-uninscribed) |"
