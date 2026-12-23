# RANK, second round: the stable supremum is closed under addition once linked tapes are ranked; (W), an upper bound and R = U are still open

21 December 2026, 19:18 to 19:50 CST · Claude, inbox only · [Lean] Candidate A · Roadmap Active 2 (RANK)
Paused at 19:50 CST at the user's request after this round. Claim `claims/2026-12-21-1920-claude-rank-width-2.md` is kept and marked paused.

**Not decided:** (W), an upper bound (a') for R or for narrowSup 6, and R = U. No roadmap settling condition is met.

Notation: U = `stableSup`, R = `allRankSup`, `lam P` = the linked copy of a tape P (first round), H = "every valid stable linked tape over the stem has a rank".

## Checked files

| File | State |
|---|---|
| `ClaudeRank2Linked.lean` | Whole file checks, exit 0, no `sorry`, standard axioms (`check-linked.log`). It is the first round's `OpusRankWidthLinked.lean` with the namespace renamed and one name corrected. |
| `ClaudeRank2Sum.lean` | New. Whole file checks, exit 0, no `sorry`, no `native_decide`, 14 axiom lines all `propext, Classical.choice, Quot.sound` (`check-sum.log`). It imports `ClaudeRank2Linked`. |

The first round's `OpusRankWidthMove.lean` was re-checked unchanged (exit 0) and is not copied here.

How they were checked: `work/mk.sh <Module>` runs `lean` on `work/src/LogicUnity/CrossRepo/<Module>.lean` against a link farm of the repository's built library in `/tmp/claude-rank2-farm`, so that the second file can import the first. Nothing was written into the repository, nothing committed. To file them, copy both to `lean/LogicUnity/CrossRepo/` and `lake build LogicUnity.CrossRepo.ClaudeRank2Sum`; that build has not been run.

## Repair

`stableSup_eq` failed only on the name `BOPath.Projection.value_eq`. The lemma is `RawNumericLeaves.value_eq`. With that the theorem is proved as stated: under H, U = `sSup linkedRanks`.

## Proved in `ClaudeRank2Sum`

`body P` is `lam P` without the two base rows. It is isolated (`body_isolated`), so `RawIsolatedProduct.add_isolated` attaches it above any valid stable tape.

No hypothesis:
- `attach`, `stable_add_iso`: if x < U and y is below the rank of some valid stable tape `base ++ D` with D isolated, then x + y < U.
- `iso_add`, `iso_principal`: for every n, the supremum `isoSup n` of the ranks of valid stable tapes `base ++ D`, D isolated, rows of length ≤ n, is closed under addition.

Under rank existence for linked tapes only:
- `sum_tape`: from valid stable U of rank b and valid stable P of rank a with `lam P` of rank c, a valid stable tape of rank b + c ≥ b + a, with no row longer than those of U and `lam P` (`sum_width`).
- `stable_add`, `stable_principal`: H ⟹ U is closed under addition. `stable_mul_omega`: H ⟹ x < U gives x·ω < U.
- `narrow_add`, `narrow_principal`: for n ≥ 6, rank existence for linked tapes with rows of length ≤ n ⟹ `narrowSup n` is closed under addition.
- `isoTop_eq`: H ⟹ the isolated tapes alone give U.
- `principal_iff`: H ⟹ (R is additively principal ⟺ R = U).

With displays of every finite size (`Bare.Available`):
- `ranked_of_available`: every valid tape has a rank. So H holds (`available_linked`) and U is additively principal (`available_principal`).
- `calibrated_iff_stable`: **R = sup bₙ ⟺ R = U and every bare width w(k) is below U.** In `RoadRankB.calibrated_iff_width` the clause "R is additively principal" is exactly R = U. The rank-b note listed "is U additively principal" as not proved; in the display setting it is now proved.

## Found while reading, not new theorems

- The closure results of the first round (`closed`, `closed_iter`, `ladder_bound` in `OpusRankWidthMove`) are about `blockSup n`: linked, stable **and deletion-free** tapes. Only `blockSup n ≤ narrowSup n` is proved. So closure of `narrowSup n` or of U under the diagonal iterates is **not** proved by the two first-round files together; what is proved for `narrowSup n` and U is the addition above (and ·ω for U).
- `lam P` has a deletion whenever P has one, so `lam` does not turn a stable tape into a `Block`. A row that cannot be copied is dropped when it becomes last, but before that other rows can point to it and copy it. [hand] So such rows may act as stored data, and "narrowSup n = blockSup n" may be false. I found no proof either way.
- "R > U forces stable tapes of one bounded depth and width to be cofinal in U" is already A-R2057 (`BOPathProjectionUniform.equal_of_width_bounds`, `equal_of_depth_bounds`). I re-derived it and add nothing.

## Hand remarks on (W), not proved

- A row of length L and step l, when last, copies the block from its entry L−l−2 to its entry L−l−1 and replaces a fixed number of pointers in it: l−1 for L = 2l+1, l−2 for L = 2l, l for L = 2l+2. A block whose rows point to k rows at or above the head of the copying row and below the block needs a row with k such replacements, or the copy is undefined. Rows of length ≤ 6 replace at most 2.
- Completion of a length-5 row along a chain of u ancestors gives rows of length up to 2u+5 whose replaced pointers are that chain and whose targets are the rows completion has just inserted. A general long row instead names targets that already exist. That is the only structural difference I found between the long rows an unstable short tape produces and arbitrary long rows.
- The 8-row tape `gainLimit` has rows of length ≤ 6, is stable, and has rank C; `p_BO` reaches about the same rank only through completions of every length. So row length is not a measure of strength below C, and I would not assume it is one above C.
- None of this gives an invariant bounding `narrowSup 6`, and none gives a simulation of long rows by short ones.

## Residual

1. (W), (a'), R = U as in `ROADMAP.md`. Unchanged.
2. New and precise: is `narrowSup n = blockSup n` for n ≥ 6 (under rank existence)? Yes would give `narrowSup n` every closure property of the first round and reduce (W) for stable tapes to blocks. It needs a way to remove deletions, or a tape with deletions whose rank is at least `blockSup n`.
3. Closure of U under multiplication and under x ↦ ω^x. The proofs in `BOPath.Above` need deletion-free tapes; only + and ·ω go through for isolated tapes.
