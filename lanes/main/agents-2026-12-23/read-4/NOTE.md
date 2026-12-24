# read-4: second reading of `recover-one` and `least-six`

24 December 2026 · Claude (Opus 5.6), subagent; I wrote neither result · claim `read-4`. No safeguard stopped this work. A reading only; nothing is extended, and nothing is said about two or more points.

## Errors first

**No error in Lean, and no false sentence on the pages.** Four wordings can be misread:

1. ROADMAP-DETAILS, MIXED-MINIMA: "Under `Leveled` a least chart of it begins …" sounds as if there were one. Proved is: *if* there is a least chart, it begins so (`gain_six` has `Least … ys` as a hypothesis).
2. The header of `RoadMixedLeastSix`: "and no chart of the seed has a smaller sixth address" holds under the same hypothesis, that a least chart exists. Without it this is open; the note says so in section 3, the header does not. (The module is not changed.)
3. ROADMAP-DETAILS, RECOVER: "show the same patterns on one arbitrary point" could mean the same point for both movers. Proved is: for each pattern, some point for the one exactly if some point for the other. The two points may be different ordinals.
4. ROADMAP, row RECOVER: "on arbitrary points they do not" is about actions in general; the example in Lean is the initial model, already with one point. For two movers of limit ranks it is false with one point. The row does not say which it means.

**Not checked by me:** what Dougherty's paper says about v. The pages take this from older notes, and the author of `least-six` did not open the paper either.

## 1. `RoadRecoverOne`

**Definitions.** The Mixed page (`mixed/EXPOSITION.md`) does not define mover, pattern or "shows"; it only calls RECOVER open. The definitions are those of the target, in `RoadRecoverPattern` and `JointPinsRankLaws`:
- A *mover* of o is an element of `(universeAlgebra ho).A`: a map of V_o to itself that preserves all visible relations and moves something. o is 0 or a limit (`IsSuccPrelimit`).
- A *pattern* on ι is a relation "less" on ι and for each program a relation on ι. It carries no labels.
- A tuple of ordinals below o *shows* it for the programs in W if order and equations w(x_i) = x_k hold exactly where the pattern says so. `Observes`: some tuple shows it. This is the full class of RECOVER, not the class on critical names.

**In my words** (`ReadOne.lean`, `mine`): for each x < o there is x′ < o′ such that for *all* programs w at once, w fixes x under z exactly if w fixes x′ under z′. I derived it from `one_invariant` with W = all programs. `back`: my statement, in both directions, gives the theorem for every W. So `one_invariant` says this and no more.

**Hypotheses:** two movers, nothing else. **Empty cases:**
- If there is no mover, the statement is empty. It does not claim that one exists; that is an assumption of the strength of I3. For o = 0 there is none (`none_at_zero`).
- The statement on one point is not empty when movers exist: the generator fixes one point and moves another (`both`).
- A pattern that says "x < x" is shown by nobody; `one_iff` has this as its first condition.
- W may be infinite. The older theorem on a·v and v needs a finite W.

**Proof read:** `fixed_iff` uses that the critical sequence of a mover is cofinal in o; `one_iff` then uses that the number of the critical point of a program comes from the tables. Neither uses more than the module says.

**Verdict:** holds as stated. The note is honest about how little one point says.

## 2. `RoadMixedLeastSix`

**The list.** In my words (`ReadSix.lean`, `list`): over every base T, each Mixed term gives a tape with at least 8 rows; it has exactly 8 only if it is the tape written out there; every other has at least 22 rows and the rows of one base step more (24 over ε).
- The statement is over all *Mixed* tapes, not over all valid tapes. The three-row stem is valid and shorter (an example in the file).
- `parsed_shortest` does speak about all lists of rows with at most 8 rows: the parser accepts exactly this one.
- All of it is proved; no search by program enters. `shortest_iff` needs only `Segment T`, the version for the parser needs `Jumps T F`.

**The least chart.** Without any hypothesis:
- behind 0,1,2,4,256 a sixth number t passes the test exactly if some word has critical index 4 and sends 4 to 256 and 256 to t (`six_iff`);
- each such t is at least 2^(2^2059) (`four_far` with `triple_two_four`; `v_big` for the least one).

Under `Leveled`:
- there is a least such t, called v (`v_exists`);
- if the tape has a least chart, it begins 0,1,2,4,256,v (`begins`);
- so a single chart with a sixth number below v would show that there is no least chart (`refute`).

Not proved, and not claimed in the note: the value of v; that no chart has a sixth number below v; that a least chart exists. Everything above holds without knowing v.

**The correction on `floorChart`.** Right, and without a hypothesis. The seventh number of every chart is at least tw(C2 16), with tw n = 2^(2^n) (`seventh`); that of `floorChart` is tw(C2 8), which is smaller. So `floorChart` is no chart (`correction`). It is still a lower bound for all charts (`still_below`). The old theorem `gain_least_of_admitted` is true, but its hypothesis is false. `mixed-minima/STATE.md` already carries the correction.

**Verdict:** holds as stated, except for the wording in point 2 above.

## 3. Texts

Each old passage occurs once in its file.

1. ROADMAP-DETAILS, RECOVER. Old: "**One point [Lean, no second reader yet]** (`RoadRecoverOne`; note `lanes/main/agents-2026-12-23/recover-one/NOTE.md`): any two movers, at any two limit ranks, show the same patterns on one arbitrary point (`one_invariant`),"
   New: "**One point [Lean, second reader N:read-4 (Claude, Opus 5.6)]** (`RoadRecoverOne`; note `lanes/main/agents-2026-12-23/recover-one/NOTE.md`): any two movers, at any two limit ranks, show the same patterns on one point, which may be a different ordinal for each of them (`one_invariant`),"
2. ROADMAP-DETAILS, MIXED-MINIMA. Old: "Under `Leveled` a least chart of it begins [0,1,2,4,256,v],"
   New: "Under `Leveled` any least chart of it, if there is one, begins [0,1,2,4,256,v],"
3. ROADMAP-DETAILS, MIXED-MINIMA. Old: "[Lean; `RoadMixedLeastSix`, N:least-six, no second reader yet]"
   New: "[Lean; `RoadMixedLeastSix`, N:least-six, second reader N:read-4 (Claude, Opus 5.6)]"
4. ROADMAP, row RECOVER. Old: "on arbitrary points they do not [Lean, with hypotheses, Details]."
   New: "on arbitrary points this fails for actions in general [Lean, with hypotheses, Details]; two movers of limit ranks agree on one point [Lean, second reader N:read-4]."

No change needed: `mixed/EXPOSITION.md` (the seed is the shortest Mixed tape, with eight rows; the question of least charts is open), row 11 of `PROVISIONAL-GEMINI.md`, the correction in `mixed-minima/STATE.md`.

Files: `scratch/ReadOne.lean`, `scratch/ReadSix.lean`; both check, only propext, Classical.choice, Quot.sound. They are reading files, not part of the library.
