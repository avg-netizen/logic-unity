# Row 11 · Four later lower bounds and the seed price test

27 December 2026, Codex via DeskConnect. Component 3, MIXED-MINIMA. Claim in claims/2026-12-27-0525-codex-seed-tail.md. No other lane's files touched.

## Outcome

The four later seed places have stronger absolute lower bounds on every Mixed chart. There is also a strictly larger family of lower bounds at the fixed stem. A single cheap enough truncated projection would refute the row under total F. The second file gives exact finite price tests at arbitrary origins for any of these projections. There is no witness below the fixed bounds in this delivery, and no proof that all five comparisons hold. Row 11 remains open.

Both modules use namespace LogicUnity.CrossRepo.CodexSeedTail. They import the existing project directly and can be integrated independently. The device Lean wrapper checked each file with -j2 -M 6800 and an output olean in private scratch. Exit 0 on both, no warnings. All printed axiom dependencies were propext, Classical.choice, Quot.sound. No independent second reader yet.

## CodexSeedTailChains.lean

Import LogicUnity.CrossRepo.CodexMixedDecFloor. Only the final rejection tests require Leveled. Number places 1 through 10 and call their entries a,b,c,d,e,t,s,r,u,q. In Lean, read is zero based.

Write T(i)=2^(2^i), C(0)=0, C(i+1)=C(i)+2^C(i), L(i)=T(C(2^i)), using the existing tower, C2 and liftCount. Set n(m)=2^C(2^m), D(n)=C(2^(2^n)), B(n)=T(2^D(n)), A(m)=B(n(m)), K(m)=L(L(m)+1).

* chain_budget. For any admitted seed, any positive n and any Chain d e n z, B(n) ≤ z. No upper limit on n and no totality hypothesis.
* tail_price. For the same seed and any Chain t s m z, A(m) ≤ z. The chain may be empty.
* seed_tail, mixed_tail. For any admitted seed and for any admitted chart of any M.tape T, s ≥ A(0), r ≥ A(1), u ≥ A(2), q ≥ A(4). No legality, base or totality assumption. strengthened and separation show L(L(m)) < A(m) < K(m) at every m. This improves the old absolute bounds. Keep any older bound including an additive first-place term as an independent inequality.
* fixed_price, fixed_tail. With the admitted seed starting 0,1,2,4,256, K(m) replaces A(m) in the preceding seed estimates. No greedy hypothesis is required.
* refute_seed. Under Leveled, any Project seed xs containing one of the four entries strictly below its own K bound (Under xs) rules out a least seed. The greedy chart would have to be least and already has the fixed stem. Under the same hypotheses, refute_each excludes a least chart for each legal M at every base with Jumps T F. With Jumps epsStep F, refute_all rules out MainBench.MixedLeast.

### Argument

The extra link in bonus comes from inserting a middle triple at the first step of a nonempty chain. A suffix of length n−1 contributes 2^n−2 more links by suffix_double. At the fixed stem this pays for 2^n+1 links based at 2 starting at 4. At general origins, suppose z < B(n). Use the largest power of 256 no greater than b−a. The chain down to b has D(n) links, and doubling gives 2^D(n) links at a. origin_bits forces alignment at twice the scale. If d stays in the block, high_chain retargets its chain, then bonus forces the contradiction. If one of a,b,c is in the middle band, crossing followed by doubling also pays for one extra link. Thus a starts the block, b lies in its second subblock, and c exits. The boundary for b supplies two extra quads. Strict interior uses interior_floor. The later indices 0,1,2,4 come from the existing tail_chains with the last triple derived by application from the seed words.

## CodexSeedTailAtlas.lean

Import LogicUnity.CrossRepo.CodexOriginsTransfer. P(A,B,C,D,E) denotes CodexOrigins.price p A B C D E in the depth-four sourceTable p. It asks for the least third image at C of a word of critical index A sending A to D and B to E, with an out-of-range sentinel when missing.

For an increasing candidate bounded by p, every projected prefix of length 6 through 10 is equivalent to the inequalities through its final place. This is accepts_iff together with front_iff, seven, eight, nine, ten. No assumption of Leveled or a fixed start is used.

| Through place | New inequalities |
|---|---|
| 6 | P(a,b,c,b,c) ≤ d, P(a,b,c,c,d) ≤ e, P(a,b,c,d,e) ≤ t |
| 7 | P(d,e,t,e,t) ≤ s |
| 8 | P(d,e,t,t,s) ≤ r |
| 9 | P(t,s,r,s,r) ≤ u |
| 10 | P(a,b,c,s,u) ≤ q |

The incomplete rows impose no additional checks. In particular, last_partial carries the first two images d,e of the earlier stride-three row across the quad at d twice, then the quad at t once. This gives images s,r, with the first three origins fixed. Raise the final image to u. two_images uses exact composition for the incomplete stride-two row.

For zero-based k=5 through 9, offers p k enumerates the increasing k-entry prefixes bounded by p. Append just one value per prefix, the maximum of the next price and one plus the preceding entry. Retain it if this quote is within the cap and the enlarged prefix passes. quote_min and offer_below prove that no feasible prefix is lost. No search over all replies for each fixed prefix is needed. Table reuse here is mathematical. The Lean definition makes no memory or runtime guarantee.

* mixed_cap. Under Leveled and Jumps T F, for any legal M, offers p k is inhabited iff some admitted M.tape T chart has entry k at most p. This does not cap the later entries.
* local_minimum. Under the same hypotheses, any nonempty offers p k gives the actual least attainable entry k, minimumPrice p k, across all charts of this tape. Later entries are unrestricted. Each coordinate is attained individually. These need not be the same charts.
* five_cuts. Under Leveled and Greedy v w x y z, for the list G beginning with the fixed stem and ending v,w,x,y,z, existence of a least seed is equivalent to emptiness of offers (G[k]−1) k at all five k. One positive hit suffices for a negative answer. Neither later entries nor an upper bound on them need to be calculated for this hit.
* price_exact. If pool seed p is nonempty, minimumPrice p k equals RealizeTapePointwise.low seed p k, without Leveled. ready_iff identifies this cap condition with nonemptiness of offers p 9.
* assembled, joint_iff, least_output. Under Leveled at any such whole-chart cap, proposed p equals the pointwise envelope. The seven price inequalities and increasing order at that vector give joint p. The seed has a least chart iff joint p is true, and proposed p is then least.
* all_minima, positive_iff. Add Jumps T F. The same five minima apply at every legal M. A positive joint test is equivalent to existence of some legal Mixed term with a least chart. verdict_iff packages this with a cap test. At an insufficient cap verdict p returns none.
* exact_mixed. Under Leveled with Jumps epsStep F and a nonempty pool seed p, MainBench.MixedLeast is equivalent to joint p = true together with CodexMinimaTransfer.NoMoveDrop.

The original general finite envelope criterion belongs to RealizeTapePointwise. The new result here eliminates all partial-row checks in the seed, gives the four later explicit lookups and removes the final coordinate from each prefix search. The sizes forced by the first module preclude a direct evaluation at useful caps. There is no numerical evaluation or inference of joint compatibility from individual attainability. The general no-drop condition for Mixed moves remains open.

