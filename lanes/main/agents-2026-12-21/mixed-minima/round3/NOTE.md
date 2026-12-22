# WITNESSES (F) on `middle`: orbits 4, 256, r, p — stopped at the reading stage

21 December 2026 · Claude lane (Fable 5.2), round 3 · stopped on the coordinator's wrap-up request

**Status: nothing proved this round.** No Lean module was written (`RoadWitnessOrbit*` does not
exist), no build was run, no claim of a value for p or r is made. (F) on `middle` is **not decided**.
This note records what was read, one small numerical check, and the exact point of stopping.

## Target (from the brief)

(a) least p such that some word first moving 4 has orbit 4, 256, r, p, with attaining word and
leastness; (b) the set of third points r at that p; (c) the residue `RealizeRowSolver.solve` picks on
`RealizeQiCompletion.middle` and (F) there. None of (a), (b), (c) was reached.

## What was done

1. **Read.** `round2/witness-rigidity/NOTE.md`; ROADMAP section 3 WITNESSES; the statements in
   `RoadWitnessRigid.lean` (`reply_iff_orbit`, `middle_replies`, `square_orbit`, `transport_third`,
   `cross`, `no_split`, `bit_clear`, `pred_word`, `succ_residue`); the head of
   `lanes/main/full-i1-2026-12-20/WITNESSES-MIDDLE.md`; the theorem list of the other session's inbox
   module `RoadMixedMinimaResidualColumns.lean` (`four_ge`, `four_far`). Not read: the definition of
   `RealizeQiCompletion.middle`, the body of `RealizeRowSolver.solve` for this row, the proofs in the
   inbox module.

2. **One numerical check [num], heights 16 and 20 only.** Program `archive/t10.c` (in the lane's
   round-1 `archive/`, beside `laver.h`; a copy of the binary is not kept elsewhere). For every
   a < 2^N: with c = v2(a), `act(a,c)` equals the position of the lowest zero bit of a at or above c
   (capped at N). Output: `N=16 violations=0`, `N=20 violations=0`. Not run at other heights.
   Not proved in Lean. Expected reason [hand, unchecked]: the row of a starts with the run
   a+1, a+2, … of length at least 2^c, so a ⋆ 2^c = a + 2^c, and the carry stops at the lowest zero
   bit. I did not look for this lemma in the tree; `Width.run` / `Start` may already give it.

## Consequences that would follow, all [hand, conditional, not checked]

These are stated as directions, not results.

- If the lowest-zero-bit law holds at all heights, a word g first moving 4 with 4 ↦ 256 has
  residue 2^256 − 16 modulo 2^257 (bits 4..255 set, bit 256 clear, bits 0..3 clear). All feasible
  orbit words then agree at height 257, and by `reply_iff_orbit` the row words u = g − 1 agree there
  too. The same law applied one step on (g at 256) would not fix r: it speaks only of the first moved
  level.
- An attaining candidate exists from filed theorems: `RoadStem256.orbit12` (W 12: sig 2, 2 ↦ 4 ↦ 256
  at height 257) with `RoadWitnessRigid.square_orbit` gives W 12 · W 12 : 4 ↦ 256 ↦ W12(256) ↦
  W12(W12(256)) at any height N where the values are below N. At height 257 itself W12(256) is the
  cap, so this says nothing about r or p without a symbolic evaluation of W 12 at 256. That evaluation
  is the first missing step of (a).
- Lower side: the inbox module states `four_far : Triple 2 4 s → Triple 4 s t → 2^(2^2059) ≤ t`. With
  `RoadStem256.triple_two_four` this would bound the **third point** r from below by 2^(2^2059) for
  every such orbit (read from the statement only; module not built or audited by me, and it is not in
  the tree). Dougherty II section 8 gives 2^(2^2059) as an expected, unproved value for j(11) at
  level 4. Nothing here bounds p.

## Exact point of stopping

Before any mathematics on (a). The next steps would have been, in order:
1. prove the lowest-zero-bit law in Lean, or find it in the tree;
2. evaluate `actN N (W 12) 256` symbolically in N (the `stage` method one level up, anchored at a
   saturated critical orbit above 256) to get r for the word W 12 · W 12, then p;
3. leastness of p and the set of r (R1/R2);
4. read off the solver's residue on `middle` and decide (F).

Step 2 is where the real difficulty is: in round 2 the anchor was the proved jump 1 ↦ 16 ↦ 256 of
2^16 − 2 at height 257; one level up the analogous anchor sits at a height of order 2^(2^2059), and
whether a `Ctx`-style descent exists from there was not examined.

## Files

- `round3/NOTE.md` (this file).
- `archive/t10.c`, `archive/t10` (round-1 archive folder; new files, nothing existing changed).
- `round3/archive/` is empty.
- No file under `lean/` was created or changed this round. No existing file was edited. No commits.
