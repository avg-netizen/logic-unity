# closure-e-walls: from one wall of E to a larger one

24 December 2026, Claude (Opus 5.6), subagent. Part of blocked row 5. Module: `lean/LogicUnity/CrossRepo/RoadClosureEWalls.lean`; walls are defined in `RoadClosureETwoPins`.

**Verdict.** There are walls above ε₀·ω+2, and all walls below (ε₀·ω+3)·ω are known; none of them is the largest. A wall p always gives the larger walls p+1 and, on the ordinals, p+1+q for every wall q. The step fails only at limits of walls, and there one thing is missing: that no row with a higher roof moves an entry between the limit and the next guarded point. S = C stays open.

## 1. Missing and uncertain

- **No wall at or above (ε₀·ω+3)·ω is known.** This point is a limit of walls. I did not decide whether it is itself guarded, nor where the next guarded point is.
- **The step at a limit is not proved and not refuted.** If it worked at every limit of walls below S, then S = C would follow (`gap_stuck`). If it fails somewhere, S = C may still hold.
- **In general it is open whether a wall p has `PinnedDownIn (p+1)`.** It is proved below (ε₀·ω+3)·ω, and reduced elsewhere under a hypothesis (section 4).
- I did not compare the moved rows of section 3 with the three cases of N:check-closure-e; that was outside the target.
- No second reader yet.

## 2. Which points are walls

Write D = ε₀·ω+3. Every point below D·ω is D·n + r with r < D. A hard wall r is a point such that no point ≤ r reaches past r.

- **D·n + r is a wall iff r is a hard wall** (`wall_iff`) [Lean].
- The hard walls r < D are those below ε₀ (0, 1, 2, …, ω+1, …) and ε₀·ω+2. Nothing in [ε₀, ε₀·ω+2) is one, since ε₀ reaches ε₀·ω+2.
- So D·n + ε₀·ω+2 is a wall for every n (`wall_mul`), and these are cofinal below D·ω. The next wall after ε₀·ω+2 is ε₀·ω+3.
- The laws of A-R1606 already give `PinnedDownIn` at the points D·n, hence the walls of `wall_mul`. New is the exact list.

## 3. From a wall to a larger one

- **Successor** (`wall_succ`): works for every wall, in any well-order. The guard of p with p+1 added guards p+1.
- **Addition** (`wall_add`): for a wall p, p+1+q is a wall iff q is. It rests on `wall_shift`: the rows above p are the rows from 0 on, moved by p+1. A-R1606 had this shift from `LowerCut (p+1)`; here a wall is enough.
- **Limit** (`wall_or_moved`): let walls be cofinal below l, and let t ≥ l be guarded by points up to t. Then t is a wall, or some row with roof above t moves an entry from xᵢ to yᵢ with l ≤ xᵢ < yᵢ < t. Entries below l cannot move, because of the walls there, and t cannot, because of its guard.
  - In particular l itself is a wall iff it is guarded by points up to l.
  - Guarded points t are cofinal below S (they are the least tops) [hand], so the guard is always available above l. Only the rows are in the way.
  - It does work at l = ε₀: the next guarded point is ε₀·ω+2, and it is a wall [hand, from section 2 and the older theorem that hard walls are cofinal below ε₀].
- **A point between two walls** lies between a limit l of walls and the next wall. Either some positive map lowers it, for every finite set of points up to it, or a row with a higher roof moves an entry at or below it. Example: every point of [ε₀, ε₀·ω+2).
- **If S < C** (`gap_stuck`): there is a limit l < S of walls with no wall in [l,S), and for every guarded t in [l,S) there is a moved row as above.

## 4. Pins at the successor against walls

- `PinnedDownIn (p+1)` says exactly that every e ≤ p is guarded by points up to p (`pinnedDownIn_iff`). It implies that p is a wall. This is more than (P) of A-R1604, which allows demands realized anywhere (N:read-two-pins).
- By N:read-two-pins, p is a wall iff p is guarded and `RelCut` holds at the next point. A wall asks for a guard of p only, not of the points below p.
- **Below (ε₀·ω+3)·ω the two are the same** (`wall_iff_pinned`) [Lean].
- **If walls are cofinal below S**, then at a wall p < S every e ≤ p that is pinned by any finite set is guarded by points up to p (`guard_of_pin`) [Lean, ordinals]. So there the difference is only whether all points up to p are pinned at all.
- Without that hypothesis the converse is open.

## 5. Checks

Official build, exit 0, `scratch/build.log`. 12 printed theorems, each at most propext, Classical.choice, Quot.sound. leanchecker, `scratch/kernel.log`. No `sorry`. No safeguard stop. Every named theorem of sections 2 to 4 is in Lean; the few hand remarks are marked.

What rests on others: `pinnedDownIn_succ_of_hardWallE_lt_eps0`, `reach_eps0_to_eps0_mul_omega_add_two` and `lowerCut_add_of_succ` (Gemini lane, A-R1606 and before), used through Lean, proofs not reread.

## 6. Texts

**ROADMAP-DETAILS.md**, CLOSURE, "Tried". Old (occurs once):

> Whether walls are cofinal below S is open (`RoadClosureETwoPins` [Lean], N:closure-e-two-pins, second reader N:read-two-pins).

New:

> Whether walls are cofinal below S is open (`RoadClosureETwoPins` [Lean], N:closure-e-two-pins, second reader N:read-two-pins). If p is a wall, so are p+1 and p+1+q for every wall q, and all walls below (ε₀·ω+3)·ω are known; they are cofinal there. At a limit l of walls the next guarded point t is a wall unless a row with roof above t moves an entry between l and t; if S < C, this happens at some l < S for every guarded t in [l,S) (`RoadClosureEWalls` [Lean], N:closure-e-walls, no second reader yet).

**BLOCKED-OPUS56.md**, lower table. Old (occurs once):

> | 5 | E | running since 14:14 |

New:

> | 5 | E | no stop; yes: p+1 and p+1+q, all walls below (ε₀·ω+3)·ω listed; open only at limits of walls, where a row with a higher roof may move an entry before the next guarded point |

**`RoadClosureETwoPins.lean`** (comment only, not changed by me). Old: "`(P)` alone, at successors cofinal below `S`, gives `S = C`; `(L)` is not needed." New: "`PinnedDownIn q` for successors `q` cofinal below `S` gives `S = C`; `(L)` is not needed. This is more than `(P)` of A-R1604." Old: "`(P)` at an immediate successor of `p` makes `p` a wall." New: "`PinnedDownIn e` at the immediate successor `e` of `p` makes `p` a wall."
