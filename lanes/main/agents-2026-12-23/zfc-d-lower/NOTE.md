# zfc-d-lower: does a rank of D give a lower bound by the ordinal of Z₃?

Lane C (Claude Opus 5.6), 25 December 2026. Continues `zfc-facts/NOTE.md`.
D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7), S = (0,1,2)(0,1,2,3)(0,1,2,3,4). R(X) = height of the iBLP diagram X under iBLP steps. T_r = Π²_r-CA₀ (three sorts, as in [Z]). TA = all true arithmetical sentences.
[Z] = zball-bz/IBLP-PTO-Lean, commit `22a16f5`: **read, not built by us**.

**Answer: no.** The comparison runs the other way: it bounds ranks of tapes from above.
1. The order type of the iBLP diagrams below D is |Z₃| [Z, read], and it is about the same D.
2. But the rank of the *tape* D is smaller than R(D[2]) [Lean, private copy], and R(D[2]) = |Π²₁-CA₀| [Z, read]. That is far below |Z₃|.
3. So "D has a rank" does not give the well-order of the diagrams below D, not even over Z₃ + TA [hand, from 1 and 2 and lemmas of [Z]].
4. Whether Z₃ proves "every valid tape has a rank" stays open. It cannot be answered by one tape covered below D, and it is harder than the question of `zfc-one-tape` for Z₂ (section 4).

## 1. Missing, and weak points

- Everything on Z₂, Z₃ and T_r rests on [Z], which I only read. It has 2,356 modules of its own; I looked at the statements and at a few definitions.
- Sections 3 and 4 are by hand, one author, no second reader.
- The bound `below_D_rank_lt_R2` needs `Facts D`, so it has the same weak point as `zfc-facts`: (W) only in our changed copy.
- I did not show that no other simulation of iBLP by tapes exists. I only show that D does not provide one.

## 2. Where the plan fails

`op_T` says that the outside iBLP operation and **our iBLP operation** agree. It does not speak about Qi's calls. The link between tapes and diagrams is the covering: *each call of a covered tape leads to a tape covered by a diagram strictly below*. This gives

> height of the tape ≤ height of the diagram.

The other direction would need tapes that carry out iBLP steps. A tape does less: M copies one block once, and only up to the next point; many copies come only from limit rows. An iBLP step makes any number of copies at any row, and its marks complete the copied rows again.
At D this is visible at once: the last row (4,5,6,7) is no limit row, so D has a single call, M, and M(D) is already covered by D[2].

**Lean** (`RoadIblpHeight.lean`, from `Facts D`; standard axioms, official build, `leanchecker` on the T14):

| Statement | Name |
|---|---|
| a settled valid tape covered by a reached diagram X has rank ≤ height of X | `rank_le_height` |
| the same for the height of the tree of calls, where every call counts | `calls_le_height` |
| Qi's rank ≤ height of the tree of calls | `rank_le_calls` |
| D and every tape reached from it by calls: rank < height of D[2] | `rawD_rank_lt`, `below_D_rank_lt` |
| height of the calls from D ≤ height of D[2], plus 1 | `rawD_calls_le` |
| S(2,3,4,5): rank < height of that diagram | `rawFour_rank_lt` |

**Lean in the private copy** (`scratch/LinkHeight.lean`, sha256 `78b277fcd36a2e5a55e62a13f4ec53d482bfb9aa7820ac03874415c086387428`, place C of `zfc-facts/NOTE.md`): the same without hypothesis and with the outside height R in place of ours (`below_D_rank_lt_R2`, `D_calls_le_R2`), and R(D[2]) < R(D) (`R2_lt`).

## 3. Questions (a) and (b)

**(a) What R(030) is** [Z, read]. `R X` is the rank of accessibility of X under iBLP steps; `strict_rank` says that it is the order type of the diagrams before X in the lexicographic order of keys. 030 is `IBLP.D`. The project uses the same file `IBLP030.lean` as we do (its sha256 is the one in `zfc-facts/NOTE.md`), so its D is ours by `D_T`. "Standard against sound" is no obstacle, since everything concerns diagrams reached from D.

| Diagram | R | Name in [Z] |
|---|---|---|
| S(2,3,4,5) = 01 | \|T₀\| = \|Z₂\| | `ca_all` with r = 0, `from01` |
| P = S(2,3,4,5)(2,3,4,5,6) = 02 | \|S₀\|, recursion along all countable ordinals | README, `strong_at_two` |
| D[n+1], n ≥ 1 | \|T_n\| | `pi2_ca` |
| D = 030 | \|Z₃\| | `z3`, `z3_order` |

**(b) The implication fails** [hand].
- T₁ + TA proves that every D[2][u] ends (`child_termination 0`). M(D) is covered by D[2], so each of its calls is covered below some D[2][u]. The other five facts are true Π⁰₁ sentences, so they are in TA, and the covering argument goes step by step and is computable. Hence **T₁ + TA proves that D has a rank.**
- If T_r + TA proved that the diagram D ends, then R(D) < |T_r| (`witness_above`). But |T_r| < R(D) (`ca_below_z3` with `z3`). So no T_r + TA proves it, and by compactness Z₃ + TA does not.
- So Z₃ + TA proves "D has a rank" and not the well-order below D. **No theory contained in Z₃ + TA proves the implication.**

## 4. Question (c)

**One tape below D is not enough** [hand]. Let T be a settled valid tape covered by a diagram reached from D. Then for some r, T_r + TA proves that T has a rank. *Reason.* The first call leads strictly below the covering diagram, so below some D[n]; for a limit tape already the covering diagram, cut at the image of the last row, lies below D, because its last row begins with 0 and that of D with 4. Then as in section 3. The same holds for finitely many tapes.

**What would be needed.** Let h be the supremum of the heights of the trees of calls of all valid tapes, and suppose all have ranks. By the usual argument for Σ¹₁ sentences (Kreisel [literature]), Z₃ with all true Σ¹₁ sentences does not prove "every valid tape has a rank" **if and only if** h ≥ |Z₃|. Since |Z₃| > |Z₂|, this would give **a single tape of height above |Z₂|**. So the question for Z₃ contains the open question of `zfc-one-tape`, with height in place of rank.

**Use for lane D.**
- For unprovability the height of the tree of calls is the right measure. It is at least Qi's rank, since every M and every deletion counts too. A single tape of height ≥ |Z₂| is enough.
- Every tape covered by a diagram strictly below S(2,3,4,5) has height < |Z₂|, so it is excluded; the tape S(2,3,4,5) has rank < |Z₂|. P, F and D are not excluded.
- The tape G of `zfc-one-tape`: undecided. Covering diagrams with up to 6 further rows do not exist, neither below S(2,3,4,5) nor below D (`scratch/grow.py`; one program). The same for `p_BO` with up to 7 further rows. `p_omega` is covered below S(2,3,4,5), so it is excluded.

**A small test of simulation** [computed, `scratch/sim.py`]. Weak embedding = first points and pairs are kept; marks and ladders are ignored. In the runs from D (index 1 and 2 at limit rows, stopped above 60 rows) D[1], D[2] and D[2][1] occur, D[1][2], D[2][2], D[3] and D[3][1] do not. The same from S(2,3,4,5); from P only P[1] occurs. This fits section 2 and proves nothing.

## 5. Where to go on

Not with D. First the question of `zfc-one-tape` for Z₂. The missing piece is a tape in which a row that is not a limit row is copied many times, or a proof that this cannot be. Without such a tape there is no reason to expect more than |Z₂|.

## 6. GeminiTrackAInvPullback

Verified and filed in `lean/LogicUnity/CrossRepo/`. On the T14, one thread: `lean` exit 0 in 84 s, peak 14.0 GB; `lake build` and `leanchecker` exit 0, peak 11.0 GB (`scratch/pull.sh`). Axioms of the 20 theorems it prints: the three standard ones. The file is the same as in the inbox, and the statements are those of the memo. It settles a part of row 20 only; nothing of row 20 was taken further.
**The full build must take it out of the official run on the main machine**, where it was stopped at 6 GB and at 16 GB; build it on the T14 with one thread.
