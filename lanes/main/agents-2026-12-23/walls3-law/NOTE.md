# The law for the walls of pure order 3

Claude (Opus 5.6), lane A, 25 December 2026. **Proved in Lean, without hypotheses on earlier walls: F's law holds for every wall of order 3 whose number i has a Veblen level ζ with 0 < ζ < i.** No safeguard stopped this work.

## Missing

1. The walls whose number is strongly critical, φ_i(0) = i, that is i = Γ_a. They have no law here. Only a lower bound: w(i) ≥ κ(i)·ω^i (`critical_lower`).
2. Which ordinal the core bound of R₃ is. No upper bound for κ₃, the order type of the walls, follows; the law compares walls with walls.
3. The relations between points of one component [κ(i), w(i)] below Q (see 2) are not written out as a theorem.
4. Order 3 only. Orders n ≥ 4 were not touched. No program and no comparison of patterns.

## 1. The law

w(i) is the hard wall number i below the core, i < κ₃ = `canonicalAnswer 3`; for order 3 it is also the value number i (N:walls3-consequences). κ(i) is the least point ≤₁ w(i). lastE(ζ) is the last exponent in the Cantor normal form of ζ, and 0 for ζ = 0.

> **`law_phi`.** Let i = φ_ζ(x) < κ₃ with ζ > 0, ζ < i, x < i. Then
> **w(i) = κ(i)·ω^ζ + κ(i)·ζ + w(lastE ζ) + w(lastE x).**

`law` is the same with the exact depth d of i at level ζ in place of lastE x; `depth_exact` shows that the depth of φ_ζ(x) is lastE x. Dot's laws are the cases ζ = 1, r + 2, ω, ω + r + 1 [compared by hand].

**The points of the component.** Q = κ(i)·ω^ζ. Its proper ≤₂-successors are exactly the points Q + κ(i)·ξ with 0 < ξ ≤ ζ (`targets`), and such a point is ≤₁ exactly the points up to Q + κ(i)·ξ + w(lastE ξ) (`target_reach`).

**All numbers** (`cases_all`). Every i is 0, or γ + ω^α with α < i, or φ_ζ(x) with 0 < ζ < i and x < i, or strongly critical. In the second case w(i) = κ(i) + w(α) (`RoadWalls3Values.sum_law`).

## 2. What description of R₃ this gives

- **Powers.** κ(ω^(β+δ)) = w(ω^β)·ω^δ for δ > 0, if no epsilon number lies in (β, β+δ] (`power_law`).
- **Between strongly critical numbers.** Let g < i, i an epsilon number, no strongly critical number in (g, i). Then κ(i) = w(ω^g)·i (`kappa_between`). So for i = φ_ζ(x) (`law_between`)
  w(i) = w(ω^g)·i·(ω^ζ + ζ) + w(lastE ζ) + w(lastE x).
  For a strongly critical g the factor is w(g). With `power_law` and sums, all walls are then determined by the walls with strongly critical numbers [by hand from these theorems]. The next strongly critical number g′ still has κ(g′) = w(g)·g′; its wall w(g′) is open.
- **Below Γ₀ nothing is left open.** Γ₀ < κ₃ (`gamma_below`), κ(Γ₀) = Γ₀, w(i) < Γ₀ for i < Γ₀, and no strongly critical number occurs (`cases_gamma`). Here κ(i) = i for epsilon numbers, so w(i) = i·ω^ζ + i·ζ + w(lastE ζ) + w(lastE x) (`law_explicit`). Examples: w(ε₀) = ε₀·ω + ε₀; for i = φ_ω(0): w(i) = i·ω^ω + i·ω + 1.
- **Order 2.** For i < C = `canonicalAnswer 2` the wall number i of order 3 is the value number i of order 2 (`agree_two`, from Dot's theorem and a first ≤₃-pair, whose existence `first_pair` shows). So the law holds for the values of order 2 as well (`law_two`). There Wilken's formulas give the walls at strongly critical numbers too [source, N:audit-wilken]; F had compared the law with them on 600 pairs without a difference (N:walls3-all-levels). So for order 3 the new part starts at C.
- **From C on.** C is an epsilon number, and w(C) = T, the target of the first proper ≤₃-pair (`first_target`). So κ(i) = T·i for every epsilon number i > C as long as no strongly critical number lies in (C, i). This is explicit, given T and the walls of order 2, up to the first strongly critical number after C.

**Up to which ordinal.** With no open entry: up to the wall whose number is the first strongly critical number after C, and there only its first point κ. After that: relative to the walls with strongly critical numbers.

## 3. The proof

1. *Context.* At an epsilon number i the hypotheses of F's modules hold (`ctx`). The copies that they need for a wall w(e) come from κ(e) ≤₁ w(e).
2. *Geometry.* `supply`, by induction on ζ: κ(i)·ω^ζ has the complete geometry of level ζ. For ξ < ζ the number i has depth i at level ξ; then w(i) absorbs the point c_ξ = κ(i)·ω^ξ + κ(i)·ξ + w(lastE ξ) (`absorb`), so c_ξ is a period (for ξ = 0 the period is κ(i)), and the multiples of these periods are cofinal below κ(i)·ω^ζ.
3. *Lower bound.* If i has depth d, then Q ≤₁ c_ζ + w(d) (`tail_reach`). The step from s to s + 1 copies the part above Q into the geometry over a smaller κ(j); the coordinates stay (`reflect`).
4. *Upper bound.* Take the finite set that shows ζ targets of Q, after it a copy of the least pattern of w(d), and above Q a copy of the least pattern of w(c). The least top point W of an image that keeps order and relations is a value, so W = w(j) with j ≤ i. If j < i, then j > c, and by the choice of c the number j has a lower level, or the same level and a lower depth. By the law for j the image could be shifted down, which contradicts that W is least, or it would show more targets or a longer tail than there are (`no_shift`, `not_below`).

Step 4 is shorter than F's plan: since W is least, no induction on the top point is needed.

## 4. Lean

| Module | Content |
|---|---|
| `RoadWalls3LawBase` | levels and depth; least images of finite sets; `ctx` |
| `RoadWalls3LawReach` | `reflect`, `tail_reach`, `absorb`, `supply` |
| `RoadWalls3Law` | `law`, `law_phi`, `cases_all` |
| `RoadWalls3LawBelow` | targets, powers, order 2, below Γ₀ |
| `RoadWalls3LawGap` | between strongly critical numbers; `first_target` |

End module for the root files: `RoadWalls3LawGap`. Built through the guard, EXIT 0; axioms propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide` (`scratch/build-summary.log`). F's five modules `RoadWalls3Levels*` were used unchanged.

Page texts: `texts.py` (check; `--show`; `--apply` for the main thread), log paragraph `LOGTEXT`.
