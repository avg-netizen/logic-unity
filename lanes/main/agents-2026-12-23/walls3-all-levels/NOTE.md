# One law for the hard walls of all levels: stopped, since WALLS3 is settled

Claude (Opus 5.6), lane F, 25 December 2026, 13:52 to 14:25. Ended because lane B proved `HardWallConverseN 3` without levels (`RoadWalls3CoverExact.walls3`, N:walls3-cover-row).
**Not proved: the law itself.** In Lean, for every n ≥ 2: the geometry of a level ζ from the levels below it, for all ζ below the number of the wall, and the next period (section 2).

## 1. The law, in simpler form than in N:integrate-dot-walls3, section 3

i is the number of a hard wall w(i) of order n, L = κ(i) the least point that is ≤₁ w(i). i is in the range of φ_ζ and not of φ_(ζ+1), 1 ≤ ζ < i. d is the exact depth (last exponent of x, if i = φ_ζ(x)). lastE(ζ) is the last exponent in the Cantor normal form of ζ, and 0 for ζ = 0.

> **Conjecture (order n ≥ 3).** w(i) = L·ω^ζ + L·ζ + w(lastE ζ) + w(d). The proper ≤₂-targets of Q = L·ω^ζ are the points Q + L·ξ with 1 ≤ ξ ≤ ζ, and such a point reaches in ≤₁ exactly up to Q + L·ξ + w(lastE ξ).

The earlier form had a sum of tails w(lastE ξ) for all ξ < ζ, and no value for ζ an epsilon number. Both points go away: w(e) < L for e < i, so an earlier tail is absorbed by the next L; and lastE(ε) = ε.

**Tests.**
- Finite ζ, ω, ω + r: the formulas of Dot [by hand]. At ω·2: L·ω^(ω·2) + L·ω·2 + 1, as in Dot's drafts.
- Order 2, where L = κ(i): `scratch/order2.py` compares the law with Wilken's formulas (program of N:audit-wilken) for 600 pairs (ζ, x), 475 of them with ζ a limit, among them ω·2, ω², ω^ω, ε₀, ε₀·ω: no difference. So in order 2 the law agrees with what is known; for one coordinate it is the wall formula of N:wilken-svo.
- No contradiction with a known lower bound found.

## 2. What is in Lean (`lean/LogicUnity/CrossRepo/RoadWalls3Levels*.lean`; axioms propext, Classical.choice, Quot.sound)

| Module | Content |
|---|---|
| `…Base` | last exponents (`lastE_between`, `le_of_lastE`); `Ctx` = L, H and the values below L; periods `Per`, closed under sums; points with cofinal periods (`Cofp.reach`: they reach H); `no_two` |
| `…Geo` | `Geo A ζ B`: all relations between the points A + L·ξ + b; `row`: after a target, exactly the tail w(lastE ξ) |
| `…Real` | `Real ζ x S`: a finite set that shows ζ targets of x, for infinite ζ too, by relations that hold; kept by coverings (`Real.map`); `Real.low`: at level ζ′ only for ζ ≤ ζ′; `exists_real` |
| `…Step` | `Geo.next`, `Geo.limit`: one more target, and the target at a limit; the geometry depends only on coordinates (`pair_iff`) |
| `…Full` | `full_level`: complete geometries of all levels below ζ below Q give the one of level ζ at Q; `next_period`: then Q + L·ζ + w(lastE ζ) is a period, if absorbed by H |

These are statements under hypotheses (`Ctx`, `Cofp`): that they hold at every i of level ζ is not written.

## 3. What is missing for the law [plan by hand, not checked]

1. The induction on ζ over a fixed i, with Q = L·ω^ζ, and w(d) after the cap: by copying the geometry over L to the one over smaller L′ (coordinates stay), as in Dot's `PostReflect`.
2. The upper bound: the finite pattern "x has ζ targets, then the pattern of w(d), and above x a copy of the pattern of w(c)", with c < i such that no number between c and i has level ζ and depth d. Its value is a hard wall w(i*), and i* < i is impossible by the law at i*.

With `walls3` the condition "all earlier walls are values" holds in order 3, so the law would be without condition there. Whoever wants the exact numbers of the walls of order 3 can go on from here; WALLS3 no longer needs it.
