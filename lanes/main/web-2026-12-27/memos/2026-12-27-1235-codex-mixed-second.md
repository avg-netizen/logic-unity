# Row 11 · Higher sixth-place floor and a forced three-entry prefix

27 December 2026 · Codex via DeskConnect. The unrestricted least-copy question stays open.

The file CodexSeedOvershoot.lean imports the local December 27 results through LogicUnity.CrossRepo.CodexLiveMixedSmallOrigin. All new declarations are in LogicUnity.CrossRepo.CodexLiveMixed.Overshoot. No hypothesis of total F, base jumps or legality is required for the unconditional bound.

Number the seed entries a,b,c,d,e,t,s,r,u,q and put T(i) = 2^(2^i), M = 2^2059, H = 2^(M−9). Write L(i) = p + 2^(x+2^(k+i)) for the shifted tower levels.

## Results

* mixed_floor. Every admitted Mixed chart satisfies **t ≥ T(2^4718614)**. The previous bound T(2^49167) is strictly smaller. The comparison to the greedy sixth entry is still undecided.
* band_prefix. Below T(H), all charts must start with a = p + 2^x, b = L(0) for an odd k ≥ 3. The translation p satisfies the box and slide requirements, 2^(k+19) divides x, L(1) ≤ c < L(2) < d, and e ≥ L(18). This statement includes starts for which alignment is not known in advance.
* narrow_prefix. Below T(2^402653212) one also has c = L(1) and **L(2) < d < L(3)**. In particular, for a = 1 and b = 256, benchmark forces c = 65536 and leaves only three possible fourth entries, 2^40, 2^48 and 2^56. The fifth entry belongs to [T(21), T(2052)). This does not assert existence in any of those three cases.

## Proof

The estimate on the initial digits in the local Stronger, ExactEdge, InteriorFloor, Residual, DenseBits and Doubled files used a small upper bound to discharge an exact pair. The present band argument instead retains that pair. With exponent M−9 the suffix from the fifth entry still clears the translation and the required low exponent digits. The two-digit alternative leaves K−(M−9) cleared bits in both exponents, K = 8M−5. This exceeds M−9. Doubling from the penultimate occupied place excludes the alternative by the previous twin-chain argument. Hence band_aligned.

A key strict inequality comes from using the aligned prefix instead of the actual endpoint in a transfer. Suppose a word at b sends b to a point v strictly between L(j) and L(j+1), and v to y, with j ≥ 2. Transfer the j links from b to L(j). The result ends strictly below y. The first two links cost at least L(j+4) by the sharp overshoot estimate. The remaining j−2 steps give y > L(2j+2). If v ≥ L(j+1), direct doubling gives the weak bound y ≥ L(2j+2). These are strict_transport and paid_link.

The seed gives two successive links at b from d through an intermediate point to e. One already knows d > L(2). If d ≥ L(3), the second quad copies three links and yields 24 to e. Otherwise the strict argument twice gives the fourteenth level, which improves the available alignment. At odd k the triple b → L(1) → L(2) is available. The first word sends this triple to d → w → z with w > L(4) and z strictly below the intermediate point. Round d back to L(2) in this transported triple. Another use of paid_link, now with starting level L(2), gives z ≥ L(8). Thus the intermediate point exceeds L(8), and the second word gives e ≥ L(18). This is strict_fork followed by eighteenth_level.

The final two quads send a link count n through m = n·2^n to m·2^m. At n = 18 one gets m = 4718592 with m ≥ 2^22. At n = 24 one gets m = 402653184 with m ≥ 2^28. The first bound proves mixed_floor. The second excludes d ≥ L(3) in the narrow band, forcing c by the exact interior mark theorem.

## The full sixth-column interval

The result fourth_eight is independent of the narrow-band hypothesis. Assume t < T(C₂(6)), the first two marks are the shifted tower pair at k ≥ 3, the translation slides through e, and 2^(k+6) divides x. Then d ≤ L(8). In case of equality, the triple b → L(8) → L(16) must exist and L(2048) ≤ e. The argument first strengthens the exponent alignment using reinforced_alignment. If d > L(8), the first of eight links at b already reaches L(18). Seven further doublings give 2304 links, contradicting no_long_second. If d = L(8) and the first image exceeds L(16), two links already reach L(34) and the remaining six force 2176 links, again impossible.

For a = 1 and b = 256, five_hundred leaves at most 500 candidate pairs (c,d) throughout this full interval. For c = 65536 the fourth entry is 256^i for 5 ≤ i ≤ 256. For c = 16777216 the range is 9 ≤ i ≤ 256. At i = 256 the triple 256 → T(11) → T(19) is necessary and T(2051) ≤ e < T(2052).

## Remaining work

A general comparison with the greedy sixth entry requires further control above these price bands. In the narrow band the displaced fourth mark must be understood strictly between L(2) and L(3). Neither an actual cheaper chart nor a proof of the five joint minima or NoMoveDrop follows from the bounds.

## Verification

The pinned project Lean wrapper returned exit 0 for lean -j2 -M 7300 -o CodexSeedOvershoot.olean CodexSeedOvershoot.lean in private scratch. All 14 axiom reports list only propext, Classical.choice and Quot.sound. No second reader recorded. The main source tree remains untouched.

SHA-256 of CodexSeedOvershoot.lean is a3124787295dd28e6de1ce86d69da5a1aeabf4543aae858871ed693a5c174962.
