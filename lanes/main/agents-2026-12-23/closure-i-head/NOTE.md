# CLOSURE on I, class I: can the head of the false row be a positive core in [a, S)?

24 December 2026, agent A (Opus 5.6). Claim of today on `closure-i-head`. Scoped trial on part of blocked row 4; no safeguard stop. Follows `closure-i-core`.

## What is missing

* **S = K is not decided in class I**, and such a head is **not excluded**. It is shown that excluding it, in the form below, is the same as proving S = K in class I with a last cut. So this step is not smaller than the case.
* The rows below are not literally the gained rows of `closure-i-core`. There the copies are positive, and a false row becomes true. Here the points from S on are moved by a signed copy, and the row changes its sign; the direction is fixed for the row found but not known. For the gained rows a head at S or later is still possible.
* That a is the last cut is used only to get the finite set F from a on, hence a <= p. `Covers b S` is not used further.
* The step b in the row: not reached (last section).
* Whether the case occurs is still unknown.

## What is proved [Lean, `RoadClosureIHead`]

F is a finite set, t < S. **A late copy** (`Late F t g`): g is a signed copy of the points of F from S on, with all values between t and S. Late copies exist for every F and t (`late_exists`, from `signed_stage_cofinal`, ours). `low g` is the identity below S and g from S on. **A changed row** (`ChangedRow F g xs l p`): a strictly increasing row over F of length at least l+2, with head p < S and a point at S or later, whose sign is not the same after `low g`.

1. **`changed_head`.** Let S be a positive core. For every F there is t < S such that for every late copy g above t: `low g` is increasing on F, and every row over F whose sign changes under `low g` is a changed row in the sense above, so its head p is below S; and p is a positive core or `posNext (posNext p) = S`.
2. **`core_head_changes`** (class I, `stageJump` = S). If F has no signed copy below S fixing its points below S, there is t < S such that every late copy above t changes a row over F whose head is a positive core below S. In particular F contains a positive core below S.
3. **`core_head_row`** (class I, S < K). There are a last cut a, the step b and the finite F as in `last_cut_row`, and **one** row over F with head p a positive core, a <= p < S, such that for every t < S some late copy above t changes the sign of this row.
4. **`eq_iff_core_heads_kept`** (class I, a the last cut). S = K if and only if for every finite F from a on and every t < S there is a late copy above t that keeps the sign of all rows over F whose head is a positive core below S.

In plain words: a head that is a positive core below S is not a possibility to be removed, it is where every failure in class I shows. Rows wholly from S on, and rows with any other head below S, can always be kept.

## Why (by hand)

* Rows wholly from S on are kept by g because g is signed. Rows wholly below S do not move.
* Head p < S no positive core: p reaches only a bounded part below S. If two points of the row are at S or later, the row is false before and after the move. If only the last one is, the sign of the row is constant for last points above `posNext (posNext p)`, which is below S in class I.
* Head p a positive core: p reaches every later point, so neither argument starts. The next positive stage of p is p itself, so class I (all next positive stages of points below S are below S) says nothing about its rows. With cuts cofinal below S one could put a cut between the points below S and the moved points; with a last cut a <= p there is none.

## The exact configuration left, and what would exclude it

One row with head p a positive core in [a, S), some points at S or later. Its sign with the high points in place differs from its sign when they are moved by signed copies as late as one likes. If the row is false in place, it is true at those late places; if it is true in place, it is false there.

Excluded by: *for every finite F from a on there are arbitrarily late copies g of its high points that keep all rows over F whose heads are positive cores in [a, S)*. By 4 this is S = K in class I, no less. A proof for one row at a time would not be enough, since g has to serve all rows over F at once.

## The step b

Not short, so not done. For the row of `LastObstruction` it is there already when the boundary c is b+1: the row has a point in [b, c), which is b [hand, from `SplitRow.low`]. For the rows here nothing forces it: F without b can already have no signed copy that fixes all its points below S, and then a changed row can avoid b.

## Used, and checks

Dot: `bound_strictly_before_core`, `global_reach_iff`, `core_of_reach_core`, `fact_head_reach`. Gemini: `stageJump_eq_stageOneI_iff`, `posCoreI_stageOneI_iff_forall_posNext_le`, `classI_leastFailParam_purely_negative`; the proof of `terminal_stable` is that of a private lemma in the same module (`GeminiClosureIPosCoreLastCut`, read by E today). Ours: `signed_stage_cofinal`, `LastCut.least_step`, `LastCut.step_arrays`.

Official build `Build completed successfully (4474 jobs)`, kernel replay with `leanchecker` exit 0; the four theorems: propext, Classical.choice, Quot.sound. Nearest results in the library: `CutLimit.core_iff` (cuts cofinal, no request escapes) and `signed_stage_no_loss` (S at most the least positive core); neither covers this case. Newness was checked by search only.
