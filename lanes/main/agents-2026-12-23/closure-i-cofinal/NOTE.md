# CLOSURE on I, cuts cofinal below S: is there an exact form with late copies?

24 December 2026, agent A (Opus 5.6). Claim `2026-12-24-1434-claude-opus56-closure-i-cofinal`. Scoped trial on part of blocked row 4; no safeguard stop. Follows `closure-i-head`.

## What is missing

* **S = K stays open here, and the case has not become smaller.** The exact form exists, but it is the known obstruction (the matrix of replies) in other words; this is proved (`interior_iff_broken`). So I stopped there.
* **Heads that are no positive core are not excluded.** The cofinal cuts only restrict them, and that restriction is Gemini's (`escapeAt_head_dichotomy`), not new.
* The step from a late copy to one row with one high point rests on `cut_interval` and `Cut.descend` (ours, older). New is only that they are put together for late copies; by search, no module states it.
* No second reader yet.

## Answers [Lean, `RoadClosureICofinal`]

`Late F t g` and `low g` are as in `closure-i-head`: g is a signed copy of the points of F from S on, to places between t and S; `low g` leaves the points below S where they are. A row `ys ++ [S]` is **broken** if it is false, but `ys ++ [y]` is true for y arbitrarily late below S.

**1. What do the cofinal cuts give for the heads?** The head p of a broken row escapes at S, and is one of two (`Broken.head`):
  * a positive core below `stageJump`, or
  * no positive core; then `posNext (posNext p) = S`, `posNext p` is at least `stageJump` and above all positive cores below S, and p is above all cuts below S that are positive cores.

**2. Is there an exact form?** Yes, and here more is true than in class I:
  * `changed_iff_broken`: for g late enough, the rows over F that change under `low g` are exactly the rows `ys ++ [y]` with S <= y and `ys ++ [S]` broken. The right side does not mention g.
  * So all late copies change the same rows (`late_same`), and always from false to true (`changed_gains`).
  * `eq_iff_every_late_copy`: S = K iff for every finite F *every* late enough copy keeps all rows over F.

  What the cuts do: with a cut q between the points of F below S and the late places, a true row with head below S has all points but the last below q. So only one high point is left in a row, and S itself can stand for it. Below S the truth of `ys ++ [y]` can only be lost as y grows, so it settles.

**3. The known form.** `gap_iff_broken`: S < K iff there is a broken row. `interior_iff_broken`: `InteriorObstruction` holds iff cuts are cofinal below S and there is a broken row. One broken row is enough; the points of F need not be repaired together.

**Also, for every positive core S** (`eq_iff_heads_kept`, no cuts needed): S = K iff for every finite F and every t < S some late copy above t keeps all rows over F whose head is a positive core below S or has `posNext (posNext p) = S`. This covers the last-cut case with `stageJump` < S too, which `eq_iff_core_heads_kept` did not. It is nearly the same proof. In class I it was enough to take F from the last cut on; here F is any finite set.

## Difference between the two cases

| | cuts cofinal below S | last cut, S a positive core |
|---|---|---|
| rows that can change | one high point, which may be taken to be S | not limited to one high point by the proofs |
| different late copies | change the same rows | not known to |
| a failure is | one broken row | a finite set that no late copy serves |

The right column says what is proved, not that the left column fails there.

## Checks

Official build `Build completed successfully (4475 jobs)`, kernel replay with `leanchecker` exit 0; all eight theorems: propext, Classical.choice, Quot.sound. From Gemini `escapeAt_head_dichotomy` is used directly, in `Broken.head`, and through it in `gap_iff_broken` and `interior_iff_broken` (there only for convenience: that the head escapes needs `escape_iff` alone). Its module was read in N:check-closure-i.

## Texts, old and new

**`OPEN-TARGETS.md`, section 3, part 1**
Old: `Gemini (`stageOneI_posStage_classification`, checked N:check-closure-i) |`
New: `Gemini (`stageOneI_posStage_classification`, checked N:check-closure-i). Equivalent to a failure: one row that is false with last point S, but true with last point y for y arbitrarily late below S (`gap_iff_broken`, our own, no second reader yet) |`

**`ROADMAP-DETAILS.md`, CLOSURE, "Done"**
Old: `at a limit of cuts S = K iff no request escapes;`
New: `at a limit of cuts S = K iff no request escapes, that is, iff no row is false with last point S and true with last point arbitrarily late below S (`gap_iff_broken`, `RoadClosureICofinal` [Lean], N:closure-i-cofinal, no second reader yet);`

**`BLOCKED-OPUS56.md`, row of `closure-i-cofinal`**
Old: `| 4 | A | running since 14:34 |`
New: `| 4 | A | no stop; yes, and all late copies change the same rows, but it is the matrix of replies in other words (`RoadClosureICofinal`); heads that are no positive core are restricted, not excluded; S = K open. No further small step here |`
