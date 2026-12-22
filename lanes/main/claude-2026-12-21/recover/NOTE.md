# RECOVER, full class: application does not change the finite patterns of a mover

2026-12-21 19:43 CST · Claude main thread · [Lean] · continues [the RECOVER lane note](../../agents-2026-12-21/round2/recover/NOTE.md), whose [hand] step this proves.

Setting as in the lane note: a pattern is an order on finitely many unlabelled points and, for each program code, the graph of that program on the points; `Observes C v W P` says some tuple of arbitrary points shows P for the programs of v with codes in W. For movers (`universeAlgebra ho`) the points are the levels below the rank.

## Proved

[RoadRecoverApply](../../../../lean/LogicUnity/CrossRepo/RoadRecoverApply.lean), for movers a, v of one limit rank, a finite index type and a finite set W of codes:

- `app_reflects`: a pattern shown by a · v is shown by v.
- `app_observes_iff`: a · v and v show the same finite patterns. (The other direction is the lane's `observes_app`, which holds for every action.)
- `left_iterate`: the same for a₁ · (a₂ · (… · v)).

[RoadRecoverApplyFactors](../../../../lean/LogicUnity/CrossRepo/RoadRecoverApplyFactors.lean), with the decomposition of A-R2361:

- `along_observes`: p ⋆ v and v show the same finite patterns, for every increasing p.
- `reduced_observes`: every mover v shows exactly the finite patterns of its reduced mover w (the unique w with all positions essential and v = p ⋆ w).

Proof of `app_reflects`: take a level j with all points of the given tuple below a(j), and codes c_w of the programs of v on level j. "Some tuple of levels inside D has order and graphs P for the coded maps c_w" is a formula in D and the c_w (`form_some`, from the existing `Form` constructors); a sends c_w to a code of the program of a · v on level a(j) (`Horizon.represented`), the formula holds at (a(V_j), a(c_w)), and a reflects it (`Strong.form`).

Checks: `lake build LogicUnity.CrossRepo.RoadRecoverApplyFactors`, 10911 jobs; the five axiom lists are propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`.

## What this does and does not settle

- The full class is constant on each orbit of left application, and its value at a mover is a function of the reduced mover only. So the positions a mover omits are invisible to finite patterns; the lane's `separation` (g against g · g in the initial model) has no analogue among movers of one rank.
- **Still open:** whether two movers that are not related by left application (two reduced movers for one generator; movers of different ranks) show the same finite patterns. The argument above needs a to be elementary on the rank where v lives; there is no map between two unrelated movers to play that role.
- Infinite W or infinitely many points are not covered (the formula must be finite).
