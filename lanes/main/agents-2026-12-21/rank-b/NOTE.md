# RANK (b) — tapes of bounded row length lie below one display start; the calibration R = sup bₙ is a question about row width

21 December 2026 · Claude lane rank-b (Fable 5.2) · [Lean] Candidate A · Components 4, 6, 8 · Roadmap Active 2, test (b)

**Status.** Not decided. Reduced to one statement about tapes alone, with no displays in it, and every rank attained so far placed below b₇.

Notation: R = `allRankSup`, U = `stableSup`, bₙ = `Bare.start t n`, w(n) = `Bare.width t n`, sup bₙ = `Bare.stage t`, for `t : Bare.Available` (displays of every finite size in some ordinal image systems; `Full` implies it). The width of a tape is the largest length of its rows.

## Proved

[RoadRankBNarrow](../../../../lean/LogicUnity/CrossRepo/RoadRankBNarrow.lean)

- `narrow_cert`, `narrow_calls`: **let T be any ordinal image system and v a display of n + 1 points, n ≥ 2. Every valid tape whose rows have length at most n has a certificate in T with top below v 0, and its literal call height is below v 0.** There is no bound on the number of rows. Only the reflection axiom and the one fact on all n + 1 points with step 1 are used; no image axiom, no bounded cut, no measure.
- `chain`, `Inv`: the mechanism. Reflecting that fact with F = ys ∪ {v 0, …, v (n−1)} fixes the points ys below v 0, shifts v (i+1) to v i and sends v 0 to a new point between ys and v 0. Iterating gives arbitrarily long increasing lists below v 0 in which every increasing sublist of at most n entries is a fact at every legal step.
- `narrow_width`, `narrow_start`, `narrow_rank`: for such tapes, call height < w(n) ≤ b₍ₙ₊₁₎, and rank < b₍ₙ₊₁₎.

[RoadRankBDecide](../../../../lean/LogicUnity/CrossRepo/RoadRankBDecide.lean)

- `calibrated_iff`, `calibrated_tapes`, `calibrated_iff_width`: R = sup bₙ ⟺ every bₙ < R ⟺ every bₙ is at most the rank of a valid tape ⟺ R is additively principal and every w(k) < R.
- `calibrated_stable`, `unstable_refutes`: R = sup bₙ forces R = U; if U < R, some bₙ is above every rank.
- `Reaches n`: the valid ranked tapes of width at most n have ranks cofinal in U.
  - `Reaches.width`, `Reaches.refutes`: **if `Reaches n` for one n ≥ 2, then U ≤ w(n) and R < b₍ₙ₊₂₎.** One display start is above every rank.
  - `calibrated_bounded`, `calibrated_not_reaches`: **if R = sup bₙ, then for every n ≥ 2 all ranks of valid tapes of width at most n are below w(n) < R**, so no width reaches.
  - `never_reaches`: if no width reaches, then R = U (from A-R2057, no display hypothesis).
- `Thin`, `base_below`, `height_le_first`, `base_lt_start`, `height_lt_start`: for every supported base `Jumps T F` whose rows have length at most 6, the first value of F above C and the Mixed height `height F` are at or below the first point of every display of seven points, and below b₇.
- `thin_eps`, `Thin.large`, `Thin.diag`, `thin_tower`, `thin_second`, `known_below`: the epsilon base, `largeRows`, the diagonal of RANK (a), its finite iterates and their limit are thin. So **H, the height over the diagonal base, every finite diagonal and the second diagonal are all below b₇** (epsilon base).
- `start_one`: b₀ = 0 and b₁ = 1.

Build: `lake build LogicUnity.CrossRepo.RoadRankBNarrow LogicUnity.CrossRepo.RoadRankBDecide` passes (5963 jobs, `build.log`; the lines for these modules are in `axioms.log`). All 22 `#print axioms` lines show only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

## What this says about the target

The witnesses of H, of the height over the diagonal base and of the finite and second diagonals of RANK (a) all have rows of length at most 6, and b₇ is above all of these ordinals, hence above every rank below them (in particular every rank of the Mixed language). These lower bounds do not approach sup bₙ; they do not pass the first point of a seven-point display. I did not check the width of other named tapes in the repository; none is known to have rank above these.

The two outcomes of test (b) now read:

- **Calibration holds** only if tapes of width n are bounded strictly below R for every n. Then R is approached only by tapes of unbounded width, and no constructor with rows of bounded length (all present ones) is cofinal in the ranks.
- **Calibration fails** as soon as one width is cofinal in U, with the explicit start b₍ₙ₊₂₎.

## Not proved

- Whether `Reaches n` holds for some n. This is the residual, stated below.
- If no width reaches: whether w(n) < R for every n, and whether U is additively principal. Both are still needed for calibration (`calibrated_iff_width`). The first needs an image system with an (n+1)-point display at a bounded cut below R; none has been built from tapes.
- No upper bound for R. No comparison of sup bₙ with D, S or K beyond the known chain.

## Residual

> **(W)** Is there an n such that for every x < U some valid ranked tape, all of whose rows have length at most n, has rank above x?

It mentions no display and no large cardinal. Yes settles test (b) negatively [Lean, `Reaches.refutes`]. Calibration needs No for every n [Lean, `calibrated_not_reaches`], and No for every n gives R = U [Lean, `never_reaches`].

First case to test: n = 6. A falsifier of `Reaches 6` is an ordinal x < U above the rank of every valid tape of width 6; a witness is a width-6 family cofinal in U.

[hand] In Qi's rules only two row shapes produce rank: the successor rows of length 5 and the limit rows of length 6, both beginning 0, 1, 2. Longer rows are transient and act only by copying. Tapes of width at most 4 have rank 0, since no successor, limit or suitable row can appear among their descendants. This is why width 6 is the natural test, and it gives no proof either way.

## Tried and dropped

- A negative answer from call height: `calls P` exceeds the rank only by transient steps, and for deletion-free stable roots by less than ω (`calls_bound` in `BOPathProjectionOverhead`), so it separates nothing unless R fails to be principal.
- A positive answer by a term model (points = ranks, facts = rows of ranked tapes): reflection must answer finite sets drawn from several tapes at once, which needs a merger of tapes into one tape. That is the open CROSS-ROOT problem, so it was not started.
