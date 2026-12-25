# zfc-iblp-lean: the covering proof in Lean

Lane C (Claude Opus 5.6), 25 December 2026. Grade: [Lean] **relative to a structure of outside facts, which is a hypothesis**; no `sorry`, standard axioms.

> *Added 25 December 2026, later:* see `../zfc-facts/NOTE.md`. Points 1, 3, 4 and 5 below are settled there: `Facts D` is proved in a private copy, `Slim` is dropped from the modules, the 37 tapes are in Lean. Point 2 stands. The copies in `scratch/` still have `Slim`.

## 1. What is missing

1. **The outside facts are assumed, not proved.** `RoadIblpFacts.Facts D` has six fields (section 3). No Lean file connects them with the outside file: that file has its own definitions with lists, ours has finite sets, and nobody has proved in Lean that the two operations agree. So "D has a rank" is not a closed Lean theorem.
2. **(W) is not a published statement.** It is proved only in our private changed copy of the outside file (`zfc-iblp/NOTE.md`, section 2).
3. (Strict) is our wording. The outside statements that should give it are named in section 3; I read them and compared, I did not derive it in Lean.
4. **One more condition than in the hand theorem**: `Slim`, no row with 2l+2 > 4 entries and step l. D and all tapes reached from it satisfy it. I expect that it can be dropped, because T never completes such rows; not done.
5. That a given tape is covered (condition (b)) is shown in Lean only for tapes that satisfy the facts themselves, such as D. The 184 tapes of `cover5.py` are not in Lean.

## 2. What is proved

`RoadIblpRuleE.lean`:

- `covered_ranked`: `Facts D`, P valid, slim and settled (condition (a)), and P covered with ladders by a diagram reached from D ⟹ P has a rank.
- `rawD_ranked`: `Facts D` ⟹ the raw tape D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7) has a rank.
- `below_D_ranked`: the same for every tape reached from D by calls.

"Tape", "valid", "call" and "rank" are the existing definitions of the project (`RawBLP`, `RawValidCallOrder`).

| Module `RoadIblp…` | Content | In `iblp-trial/HAND.md` |
|---|---|---|
| `Rows`, `Marks` | completion by marks: old pairs stay, new pairs, pivot and next point stay | Lemma 3 |
| `Native`, `Ladder` | native completion, table of the family | (2a) to (2d) |
| `Diagram` | diagrams, the operation, ways; (W) ⟹ (Wm) | sections 2, 4 |
| `Scan` | the whole scan as one statement on places | |
| `Facts` | the outside facts; (Strict) ⟹ what Lemma 3 needs | |
| `Ways`, `Rungs`, `Cover` | ladders stay ladders; the covering survives the completions | Lemmas 5, 7 |
| `Copy` | the bare copy | Lemma 4 |
| `Call`, `Limit`, `Rank`, `D` | rule M, limit rule, dropping, end of all runs, D covers itself | Lemma 8, theorem |
| `Raw`, `Order`, `RuleM`, `RuleE` | raw tapes, order of completion, both rules on raw tapes | Lemma 6, corollary |

## 3. The hypotheses and the outside statements

File `IBLP030.lean` of `laver-table-results`, commit `e293216`; cited, nothing copied.

| Field of `Facts D` | Outside statement |
|---|---|
| `acc`: D is accessible | `acc030` |
| `shape`: points up to the own place, step, short, medium or step 1 | `sound030.ofPath`, `Sound.rows` (`Shape`) |
| `marks`: marks are points of their row | `Sound.indexed` (`Checked.window`) |
| `ready`, (U): copies exist | `Sound.always` (`Allowed`, `Ready`) |
| `stage`, (Strict), at every stage of every expansion (`MarkFacts`): `base` | `Bare.raisedShape` |
| … `window` | `RawStars.window` |
| … `slim`: no marks in long rows | `Shape` and `Checked` of the finished row |
| … `look`: the record read lies between the source and the point after it | `Bare.lookup` |
| … `strict`: inserted points are new and distinct, as an equation of cardinalities | `Shape.inc` of the last row of the family |
| `ways`, (W) | `ways030`, private changed copy only |

Tests, not proofs: our Lean operation agrees with `iblp.py` on 60 random runs from D (1020 rows, 629 marks; `scratch/Ev.lean`). On the same runs `shape`, `ready` (up to 2 copies), `ways` and `stage` (1 and 2 copies; 4752 stages, 33 with a record that is not empty) never fail (`scratch/EvFacts.lean`).

## 4. What Lean changed in the hand proof

No gap was found, and no statement had to be corrected apart from the extra condition `Slim`. Three things are not needed:

- **(Q) and Lemma 1.** The last point but one of a tape row always lies in a pair, so by (F2) its image is a point of the row of X, and by (W) it is on the way.
- **(Wm).** It is proved (`way_before_native`), but the ladder lemma uses (W) of the finished diagram only.
- **"X completes nothing" in Lemma 8.** The covering allows completions on the side of X.

## 5. Where to go on

1. Fill `Facts D` from the outside file. This has to be done outside the repository, in the private copy on the T14: translate its lists to our finite sets, show that the two operations agree on reached diagrams, then each field.
2. Drop `Slim`: `Shape.kind` is used for T only at medium rows (`Comp.site`); a weaker shape for T should do.
3. Coverings of single tapes by `decide`, for the 37 open ones among the 184 of `zfc-iblp`.

The modules in `lean/LogicUnity/CrossRepo/` are the valid ones; the copies in `scratch/` differ only in the import lines.
