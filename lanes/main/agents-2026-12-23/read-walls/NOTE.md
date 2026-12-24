# Second reading: from one wall of E to a larger one

24 December 2026 · Claude (Opus 5.6), subagent, reader · part of row 5 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1423-claude-opus56-read-walls`. No safeguard stopped this work. A reading of what is proved; nothing was tried on limits of walls.

Read in full: `RoadClosureEWalls` (929a869) and its note. Not mine: agent E wrote them; author and reader are the same model.

## Errors and what is missing

**No error in Lean, and none in the note that touches the next step.** S = C stays open. In the texts:

1. **ROADMAP-DETAILS, "If p is a wall, so are p+1 and p+1+q for every wall q", and OPEN-TARGETS with `wall_add`, do not say that the second is for the ordinals only.** `wall_succ`, `wall_or_moved` and `gap_stuck` hold in every well-order (`gap_stuck` with countable sets bounded). `wall_shift`, `wall_add`, `wall_iff`, `wall_iff_pinned`, `guard_of_pin` are stated for `Ordinal.{0}`. The note and the header of the module say it.
2. **ROADMAP-DETAILS, "the next guarded point t":** the theorem is about every guarded t ≥ l, not only the next one.
3. **`gap_stuck` says more than the texts use:** the point l is a true limit, and it is not guarded itself (section 2). Useful for whoever works on limits of walls: under S < C the obstruction at l is not at t = l.
4. **`guard_of_pin` assumes walls cofinal below S, and this already gives S = C.** The note names the hypothesis, not this consequence. So the theorem says nothing in a gap.
5. **`wall_mul`:** the comment says "walls are cofinal"; Lean gives the wall D·n + ε₀·ω+2 for every n. That these are cofinal below D·ω is one step by hand. Harmless.

## 1. `wall_shift` and `wall_add`

- **Exact in both directions.** For a wall p, all widths n and all lists u, v: E n (p+1+u) (p+1+v) holds iff E n u v holds. All entries are moved, first entry and roof included; no hypothesis on them.
- **Which rows it covers:** those with *all* entries above p, no others. In plain words (`mine_shift`): if all xᵢ, yᵢ > p, then (x, y) is a row iff the lists with p+1 taken off on the left are one. For a row with low fixed entries and roof above p+1, `wall_tail` first puts the one pin p+1 in place of the entries up to p+1.
- **The first entry** is the delicate point: on the left a response must fix all points below p+1+u₀, so also those up to p; on the right only those below u₀. From left to right this is no problem. From right to left the response is glued: the identity up to p, the moved one above. Rows of the test set with entries on both sides are then kept by `Parts.row`, that is by `Wall.exchange`. The roof 0 is treated apart, where p+1 is no allowed test point. I found no gap.
- **`wall_add`**: for a wall p, p+1+q is a wall iff q is. Both directions, both fields of `Wall`. Here p+1+q means (p+1)+q. With q = 0 it is `wall_succ` on the ordinals.

## 2. `wall_or_moved`, `gap_stuck`

- **`wall_or_moved`**: walls cofinal below l, t ≥ l, t guarded by points up to t. If nothing lies below l the first hypothesis is empty; the statement is then still true. For t = l the second case cannot occur (l ≤ xᵢ < yᵢ < l), so l is a wall iff it is guarded.
- **`gap_stuck`**: hypotheses `OmegaRegular` and S < C. If S = C it is empty, and that is its purpose.
- **Is l below S?** Yes, l < S is in the statement.
- **Can l be 0 or a successor?** No. It is not in the statement, but follows at once: l is no wall (take t = l), while the least point is a wall (`wall_least`) and the successor of a wall is one (`wall_succ`). So walls lie strictly below l, with l as their limit.
- **Is the last clause empty?** No: guarded points are cofinal below S (`held_cofinal`, from `limitOfTops_stageOne`), so some guarded t lies in [l,S). The note has this as [hand]; it is right.

**In other words** [Lean, `scratch/Own.lean`, `mine_stuck`, derived from `gap_stuck`]. Call p *held* if some finite set of points up to p contains p and no increasing map of it that sends rows to rows lowers p.

> If S < C, there is a point l < S, not the least one, such that: strictly between any e < l and l there is a wall; no point of [l,S) is a wall; l is not held; some point of [l,S) is held; and for every held t in [l,S) there are a row with roof above t and an entry of it, not the last, that moves from xᵢ to yᵢ with l ≤ xᵢ < yᵢ < t.

`mine_add`: `wall_add` with the wall written out in the same way.

## 3. `wall_iff`, `wall_iff_pinned`

- **The list.** With D = ε₀·ω+3 every point below D·ω is D·n + r with r < D, and it is a wall iff r is a hard wall, that is, no point ≤ r reaches past r. This is a condition on r, not on D·n + r. The list in the note is right: hard walls r < D are those below ε₀, and ε₀·ω+2.
- **Against `HardWallE`:** every wall is a hard wall. Below D the converse holds (`wall_iff_hard`). It also holds for all points below D·ω: D·n + r is a wall iff it is a hard wall itself (`same_points`, from `wall_iff` and the shift). In general, whether every hard wall is a wall is not said anywhere in the module.
- **Against A-R1606:** `lowerCut_eps0_mul_omega_add_three_mul_omega` gives `PinnedDownIn` at D·ω, a limit, and so no wall by itself. `wall_iff_pinned` uses `lowerCut_add_of_succ` (A-R1606) to get `PinnedDownIn` at the successor of each wall; the other direction is `wall_of_pinnedDownIn`. New is the exact list, as the note says.
- **`pinnedDownIn_iff`**: right, and it confirms the words on (P): guards by points up to p, for all e ≤ p.

## 4. Texts, old and new

**`ROADMAP-DETAILS.md`, CLOSURE, "Tried"** (occurs once)

- Old: "If p is a wall, so are p+1 and p+1+q for every wall q, and all walls below (ε₀·ω+3)·ω are known; they are cofinal there. At a limit l of walls the next guarded point t is a wall unless a row with roof above t moves an entry between l and t; if S < C, this happens at some l < S for every guarded t in [l,S) (`RoadClosureEWalls` [Lean], N:closure-e-walls, no second reader yet)."
- New: "If p is a wall, so is the next point; on the ordinals p+1+q is then a wall if and only if q is, and all walls below (ε₀·ω+3)·ω are known; they are cofinal there. At a limit l of walls every guarded point t ≥ l is a wall unless a row with roof above t moves an entry from a place not below l to a larger one below t; so l itself is a wall if it is guarded. If S < C, there is a limit l < S of walls that is not guarded, no point of [l,S) is a wall, and such a row exists for every guarded t in [l,S) (`RoadClosureEWalls` [Lean], N:closure-e-walls, second reader N:read-walls)."

**`OPEN-TARGETS.md`, section 4** (my draft, changed there)

- Old: "Every wall gives larger ones; what is open is the step at a limit of walls (`wall_add`, `gap_stuck`, our own, no second reader yet)."
- New: "The point after a wall is a wall; what is open is the step at a limit of walls (`wall_succ`, `gap_stuck`, our own, checked N:read-walls)."

**`RoadClosureETwoPins.lean`**, two comments: see section 5.

## 5. Files and checks

`scratch/Own.lean`: exit 0, no `sorry`, usual three axioms; it only recombines theorems read or older ones. Not read, there I rely on Lean: `pinnedDownIn_succ_of_hardWallE_lt_eps0`, `reach_eps0_to_eps0_mul_omega_add_two`, `lowerCut_add_of_succ`, `exists_diagram`, `fixedParam_stageOne_bot`. The proof of `guard_of_pin` I read more quickly than the rest.

The two comments in `RoadClosureETwoPins.lean` are entered with the words of `closure-e-walls/NOTE.md`, section 6; no code changed. Official build of it and of `RoadClosureEWalls`: completed, `scratch/build.log`; `leanchecker` on both, exit 0, `scratch/kernel.log`.
