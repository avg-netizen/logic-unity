# zfc-iblp: (Wm) holds; D and all tapes below D have a rank without a large cardinal

25 December 2026 · Claude (Opus 5.6), lane C. Continues `iblp-trial/NOTE.md` and `iblp-trial/HAND.md` (sections and lemmas are cited from there).
D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7), S = (0,1,2)(0,1,2,3)(0,1,2,3,4). "Diagram" = diagram of the outside system iBLP; a tape and a diagram are different things.

**Result.**
1. **(Wm), the last open statement of `iblp-trial`, is true.** Its core, the law (W), was checked by Lean in a private changed copy of the outside file (section 2). The step from (W) to (Wm) is by hand, a few lines.
2. **So D and every tape reached from D by calls and by cutting has a rank, with no large cardinal and no other hypothesis.** By hand, on top of the outside theorem (section 3 lists what rests on what).
3. **The proof gives more than that:** every tape that some diagram below D *covers* has a rank, also when D does not reach the tape. Among the at most 393 five-row tapes without a theorem (`zfc-review`), 37 are of this kind (section 4).

## 1. Missing, and weak points

1. No proof of point 2 is in our Lean. The covering lemmas (`HAND.md`, sections 2 to 5) are by hand, from two authors who read each other's part; nobody else has read them. Three statements of ours in this matter were false before.
2. (W) was compiled in a **changed copy**, not in the published file. The published file does not state (W). Whoever wants to cite it must repeat the change (section 2) or ask the author.
3. The change was read by nobody but me. The checker used for the replay is the kernel of the same toolchain.
4. The outside operation is the one of the Lean file, without condition (3) of the published Def. 13. Nothing here depends on whether both agree.
5. The 37 tapes come from one program of mine (`scratch/cover5.py`). Every covering was checked again at the start and along random calls by the older program `ladder.py`. The diagrams used occur in the lists of two programs (C++ and Python).
6. No value of a rank, no lower bound, no order type. The type "Z₃" of the outside paper is not established and not used.

## 2. (W) and (Wm)

*Way* of x: x, the last point but one of row x, and so on. **(W)**: in every diagram reached from D, all points of a row lie on the way of its last point. **(Wm)**: the same for a row just after its completion by marks.

**The idea.** The outside proof works with boards: a diagram with a route. The conditions on a board say that the route is the way of its tip, and that rows above a point of the route use only points of the route below it. Rows are added to a board in three
forms only (two points, three points, "work rows"). In each form the last point but one of the new row is the tip, and all its points are on the route. That is (W) for the new row. So (W) can be carried along by the same induction.

**What was done.** Outside file: hzyhhzy, laver-table-results, commit `e293216`, `iblp/030/lean/IBLP030.lean`. In a copy in its own folder on the T14:
- the inductive predicate `Sound` got one more clause, (W) for the diagram, and `Sound.nil`, `Sound.ofFull` and three patterns were adapted;
- `Usual.single`, the lemma that adds a row, got the two facts above as hypotheses; they are supplied at its three uses (`two.single`, `three.single`, and `Duet.single` for the work rows, where the file already has both as `parent` and `refs`);
- the root got (W) for D; 18 lines of the original changed, about 85 lines of my own added. **Definitions of rows, diagrams, `op`, `Path`, `D`, boards and the game are untouched** (looked at line by line with `diff`).

Result, new theorem at the end of the copy: `ways030 : ∀ X, Path D X → Ways X`, where `Ways X` is (W) for X. The whole file compiled (Lean 4.33.1, 64 s, in the sandbox without network), no error, no `sorry`;
replayed from nothing with `leanchecker --fresh`, exit code 0; axioms `propext`, `Classical.choice`, `Quot.sound`. The original checkout is unchanged. Nothing of the file is in this repository.

**From (W) to (Wm), by hand.** Let s be a row with last point N after its completion by marks, in a call on a diagram X reached from D. All finished rows, with the whole family of s, are the beginning of `op X n` for some n, so (W) holds for them.
- If s gets no native completion, s is itself such a row.
- Otherwise the last member N+t of its family contains all points of s. Row N+i contains N+i−1, so the way of N+t runs N+t, …, N+1, N, and then to the last point but one of row N, which is that of s (`HAND.md`, (2c)).
  A point x < N of s is on the way of N+t, so on the way of the last point but one of s. ∎

(Rec), (M5), (M7), (N), (S') are not needed any more. They remain tested and unproved.

## 3. Which tapes get a rank, and what it rests on

**Theorem.** Let T be a valid tape such that
- (a) no old row of T is left to complete: for every row with an odd number ≥ 5 of entries, there is no point strictly between its pivot and the next point on the way of the next point ((Full) in `HAND.md`);
- (b) T is covered, with ladders, by some diagram X that is reached from D (`HAND.md`, section 5).

Then there is no endless run of calls from T, and T has a rank.

*Proof.* `HAND.md`, Lemmas 4 to 8, prove that every call of T is covered by a diagram reached from X in at least one step. They use of T only (a) and (b), not that D reaches T; I went through them again for this. (a) is kept: after rule M every
copied row is completed, so the last point but one of the new next point is the new pivot; under rule 4 rows are only moved, points below the control pivot stay. X is accessible by `acc030`. From there to a rank: `ranked_iff_acc` (ours, Lean). ∎

**Corollary.** D satisfies (a) and covers itself. So **D, and every tape reached from D by calls and by cutting off last rows, has a rank**. P = S(2,3,4,5)(2,3,4,5,6) is one of them and had a rank before (`above_ranked`).

| Step | Grade |
|---|---|
| D is accessible for the outside operation (`acc030`); copies exist; marks behave as in (Strict) | outside [Lean], built and replayed by us (`outside-z2/NOTE.md`); (Strict) is put together from four statements there |
| (W) | [Lean], changed private copy, section 2 |
| (W) ⇒ (Wm); Lemmas 1 to 8; the theorem | [hand] |
| accessible ⇒ rank | [Lean], ours |
| our reading of the outside operation (`iblp.py`) | compared with it on 60 runs |

**In Lean since 25 December** (`zfc-iblp-lean/NOTE.md`): all rows marked [hand], for tapes without rows of 2l+2 > 4 entries and step l; the outside facts are hypotheses there. Later the same day (`zfc-facts/NOTE.md`): the condition on rows is dropped, the 37 tapes of section 4 are in Lean, and the outside facts are proved in the private copy.

No large cardinal, no total F, no choice beyond Lean's. This does not go against `zfc-lower`: that note is on the statement for *all* valid tapes.

## 4. How far it reaches

**Named tapes** [computed, `cover5.py K names`, diagrams with up to 10 rows]: covered are D, P, `p_omega`, `p_prime`, `p_EP`, C8. No covering found for `p_start`, `p_init`, fig. 17, `p_BO`, the ε₀ figure; these lie above D.

**Tapes with five rows** [computed]. All diagrams with at most 9 rows reached from D were tried (89,418). 184 five-row tapes are covered, the same number with at most 8 rows as with 9.
- **37 of them are on the list of the at most 393 without a theorem**: 18 of width 5 (145 were open), 19 of width 6 (234). None is reached from D itself (`cone5.py`). List with diagram and map: `scratch/cover5.txt`.
- Examples: S(2,4,5)(2,5,6), S(0,1,2,4,5)(1,5,6), (0,1,2)(0,1,2,3)(0,1,3,4)(0,1,3,4,5)(4,5,6).
- Left: at most 356, 103 of them because (a) fails.
- The 636 runs started from covered tapes with 4 and 5 rows (up to 25 random calls each) had no failure.

**The first tape for which it says nothing** is still the smallest open one, (0,1,2)(0,1,2,3)(0,1,2,3,4)(1,4,5)(2,5,6): no covering by a diagram with at most 9 rows. That none exists at all is not proved. The reach is thin elsewhere too: only 28 of the 112 valid tapes with 4 rows are
covered, though all of them have ranks. So covering by diagrams below D is one more tool, not a frame for all tapes.

**Does the outside method go further up?** Not as it stands (my reading):
- D is a special root. It has no board of its own. The proof only shows that all D[n] have boards, with a mark of the same position and a growing number. To go on above D one needs D itself as a board, with a mark above all of these.
  The system of positions has just two large ones and ends with the upper of them. So a further level of positions would have to be built, with the reflection facts for it. That is the core of the proof and not a small change.
- What does carry over: the board calculus, the row families and the record of marks are stated for any board. Diagrams that only put copies of things ≤ D one after another need no new level, I think; not written out.
- The outside project itself says (on paper, in Chinese, not in Lean) that D is the first standard diagram outside its ordinary invariant, that copies still exist up to I[0][3][1][1], and that the first standard diagram whose copy is **undefined** has 65 rows.
  So above that one the outside operation is not even total, and this way ends there at the latest, unless the system is changed. Existence of copies is not a well-order.
- **Later version:** none found. The newest commit of the project on GitHub on 25 December has the title of the one we have (`e293216`). I did not search other projects.

Nothing is said here on D₂ = P(4,5,6,7)(4,5,6,7,8) (row 31 of the blocked list).

## 5. The search that was ordered first

`scratch/deep.cpp`: all diagrams with at most K rows, for **every** index of a call. The program of the last round (`xmarks.cpp`, exhaustive mode) used index 1 only for most rows, so its set was too small (50,048 against 76,766 at K = 9, both counted without calls inside the first
three rows). Now complete for K ≤ 11 (2.9 million diagrams, with those calls). `scratch/cones.cpp` then searched around rows with marks of trace length 3 and 4, 4.6 million more diagrams, among them about 1.9 million cases in which the trace leaves the copied part.
No failure of (W), (M5), (M7), (N), (S'). One case never came up: a trace of length 3 or more whose first point below the control pivot is a source of the control row. With section 2 the search is only a check, and (W) does not depend on it.

## 6. Where to go on

1. **A second reader for `HAND.md`, sections 2 to 5, and section 3 here.** This is now the only thing between the outside theorem and the ranks. A settled main target, so a reading is worth it.
2. Then Lean, as in `iblp-trial/NOTE.md`, section 8, with these hypotheses: `Acc` for D, (U), (Strict), (W). All four are now theorems about one operation, so they can stand as one structure that the outside file fills. Own definitions, no outside code.
3. More tapes: `cover5.py` for 6 rows; and tapes where (a) fails (complete the old rows first?).
4. Before anything is published: the licence question, and the author would have to be asked about (W). Nothing was sent.

**Suggested text (not entered).** For `zfc-review/NOTE.md`, table of section 1, a new line: "| D = P(4,5,6,7) and all it reaches; every tape covered by a diagram below D, among them 37 with five rows | `zfc-iblp`, [hand] on outside [Lean] |".
For `HAND.md`, section 0: "(Wm) is proved, see `zfc-iblp/NOTE.md`, section 2".

On the T14 the copy, its script and its log stay in `~/outside/work/W/`. No program is running.
