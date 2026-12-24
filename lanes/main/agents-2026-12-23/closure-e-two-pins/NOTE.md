# closure-e-two-pins: one row of E with two fixed low pins

24 December 2026, Claude (Opus 5.6), subagent. Part of blocked row 5. Module: `lean/LogicUnity/CrossRepo/RoadClosureETwoPins.lean`.

**Verdict.** The two-pin law is proved except in one case. Open: the new second pin lies strictly between the two old pins, and there is no wall (below) from it up to the high entry. S = C on E stays open. New sufficient condition for S = C: for cofinally many successors q < S, every point below q is pinned by a demand realized below q (`PinnedDownIn q`). (L) is not needed. This is more than (P) of A-R1604; that (P) alone gives S = C is not proved. (Corrected after N:read-two-pins.)

## 1. Missing and uncertain

- **The open case is neither proved nor refuted.** I have no example of a row of E in it for which the law fails.
- **Whether walls are cofinal below S is not known.** They are if `PinnedDownIn q` holds for cofinally many successors q < S; that is not known either. The one wall above ε₀·ω that I put into Lean is ε₀·ω+2. If S < C, all walls below S lie below the least e < S for which the row E 1 (e,S) (e,C) fails (from `Wall.param`), so the law gives nothing at that e.
- **Whether the lowering law for two pins alone gives S = C is not decided.** What is proved is that S = C is the same as a statement about rows with two pins (section 4). That is about which rows exist, not about lowering.
- Only one row is treated in the pasting. All mixed rows at once were not tried, nor the three cases of N:check-closure-e.
- I compared `Wall` with `HardWallE`, `StrongCut`, `RelCut` and `LowerCut`, and did not search all JointPins modules for an equal notion. No second reader yet.

## 2. The statement

`Two e₀ e₁ s b` is the row E 2 (e₀,e₁,s) (e₀,e₁,b). The law, (L) of A-R1604 for one row and two pins:

> If `Two a₀ a₁ s b`, e₀ < e₁, e₀ ≤ a₀ and e₁ ≤ a₁, then `Two e₀ e₁ s b`.

In the pasting aᵢ = f eᵢ for a positive copy f, and s, b are the moved high entries f s, f b.

What was there:

| source | gives | does not give |
|---|---|---|
| `E_lower_param` | first pin lowered, any width | second pin |
| A-R1604, `lower_of_lt_head` | both new pins below the old first pin | new second pin between the old ones |
| A-R1606, `lowerCut_eps0_mul_omega_add_three_mul_omega` | the law for roofs below (ε₀·ω+3)·ω | higher roofs |
| Gemini, 22 Dec, `fixedParam_succ_of_interior_snap` (not rechecked here) | the step to a successor, if rows with that point inside are kept | the law; its receipt says no law for inner pins is known |

**The counterexamples of A-R1613** [hand]. Both are structures with one arbitrary relation R, related only by the demand that copies keep R.
- They lack `unfold_E`: on E a row is the same as "every finite set below the roof has a response". In R, (1, ω·2) is a pair although {0,1} has no copy below 1; (ω, ω·3) is a pair although {n, ω·2+n} has no copy below ω that fixes n and keeps R.
- So they also lack what follows from it. With R(p,y) read as a parameter p and a value y, as in the report, free lowering of one parameter fails: R(1,ω·2) without R(0,ω·2), and R(ω,ω·3) without R(n,ω·3).
- They have one parameter only, so they say nothing on whether the second of two pins can be lowered.

## 3. The proof of `one_pin` for two pins

`one_pin` takes the kept row and lowers index 0. For two pins the kept row is `Two (f e₀) (f e₁) (f s) (f b)`, with eᵢ ≤ f eᵢ.

| subcase | result |
|---|---|
| f e₁ = e₁, for instance e₁ guarded from both sides | works: `two_first` [Lean] |
| the upper pin alone also has the row to the same high pair, E 1 (e₁,s) (e₁,b), kept by f | works: `one_pin` for e₁, then add e₀ below [hand, two lines] |
| e₁ ≤ f e₀ | works: `two_head` [Lean], a case of `lower_of_lt_head` with equality allowed |
| a wall p with e₁ ≤ p < f s | works: `two_wall` [Lean] |
| **f e₀ < e₁ < f e₁, no such wall** | **does not work** |

I read "same target" as the same high pair (s,b).

**Why the last one fails.** To show the row with pins e₀, e₁ one needs, for each finite F below f b, a response that fixes e₁. The kept row gives a response g that fixes all points up to f e₀, and f e₁. The point e₁ lies strictly between, and g may move it up or down.
- If g moves e₁ up, one can put it back only if the rows of F with e₁ or its neighbours inside stay rows. That is the same law for lower roofs, but for rows of any width, and also for rows that move an entry there, which the law does not cover.
- If g moves e₁ down, e₁ must be raised, and no lowering law helps.

A guard of e₁ from below excludes the second item only. It gives e₁ ≤ g e₁, and only if the guarding points lie below f b.

## 4. What is proved [Lean]

`Guard p e`: some finite set of points ≤ p contains e, and no positive map of it lowers e. `Wall p`: `Guard p p`, and no row with roof above p moves an entry yᵢ ≤ p.

- **`Wall.exchange`**: at a wall p, in a row with roof above p, the fixed entries up to p may be exchanged for any others up to p, and entries above p may be left out, if the top pair stays and the first entry of the new row is ≤ p or is the old first entry. Any width; the new pins may also be higher than the old. The proof is an induction on the roof: a response is the identity up to p and the old response above p, and the guard keeps the two parts in order.
- **`two_wall`**: hence `Two a₀ a₁ s b` gives `Two e₀ e₁ s b` for all e₀ < e₁ ≤ p < s.
- **`wall_of_guards`, `wall_of_pinnedDownIn`**: p is a wall if every e ≤ p has `Guard p e`; so if `PinnedDownIn q` holds for the immediate successor q of p. By N:read-two-pins, p is a wall iff p is guarded by points up to p and `RelCut q` holds.
- **`stageOne_eq_coreLimit_of_cofinal_walls`, `stageOne_eq_coreLimit_of_cofinal_pinned`**: walls cofinal below S give S = C; so `PinnedDownIn q` for cofinally many successors q < S gives S = C. A-R1604 used (P) and (L) at S; neither condition is known to imply the other.
- **`Wall.param`**: a wall p < S makes every e ≤ p a fixed parameter of the row from S to C.
- **`one_iff_two`**: for p above some point, E 1 (p,s) (p,b) holds iff `Two q p s b` holds for all q < p.
- **`stageOne_eq_coreLimit_iff_two`**: S = C iff `Two q p S C` for all q < p < S. So rows with two pins already express all of S = C.
- `wall_eps0_mul_omega_add_two`: ε₀·ω+2 is a wall.

## 5. Checks

Official build (3957 jobs, exit 0), `scratch/build.log`. Axioms of the 13 printed theorems: at most propext, Classical.choice, Quot.sound. leanchecker exit 0, `scratch/kernel.log`. No `sorry`. No safeguard stop.

## 6. Texts

Superseded: the texts of N:read-two-pins, section 5, were entered instead. The words on (P) below are wrong.

**ROADMAP-DETAILS.md**, CLOSURE, "Tried". Old (occurs once):

> which is the exact form of the residual (`ClosureEStraddle`), not one of the three cases.

New:

> which is the exact form of the residual (`ClosureEStraddle`), not one of the three cases. For one row with two fixed low pins they can be put back, except if the new second pin lies strictly between the old ones and no wall lies from it up to the high entry; a wall is a point that is guarded by points up to itself and below which no row with a higher roof moves an entry. Walls cofinal below S give S = C, so (P) of A-R1604 at successors cofinal below S is enough, without (L); whether there are such walls is open (`RoadClosureETwoPins` [Lean], N:closure-e-two-pins, no second reader yet).

**BLOCKED-OPUS56.md**, lower table. Old (occurs once):

> | 5 | E | running since 14:06 |

New:

> | 5 | E | no stop; proved except if the new second pin lies between the old ones with no wall above it; walls cofinal below S would give S = C, open |
