# Arc 1: one value of F for a whole bounded-width raw tree

Here F is Laver's function in the dyadic table quotient, not the ordinal-valued gain hierarchy. Assume F is total. Fix a valid tape P and a positive integer B. Call an edge B-controlled if it is a literal raw call (any unary call, or E(P,m) with 1 ≤ m ≤ B), optionally followed by taking a prefix of length at least two.

One initial natural-number chart and one entry F(B + |P|) suffice for **all** B-controlled paths from P. The width may change at each E edge. Every path has length strictly below 2^(F(B+|P|)+1), every tape Q on it has |Q|+1 ≤ F(B+|P|), and every literal numeric evaluation f(Q,m) with 1 ≤ m ≤ B satisfies 2^f(Q,m) ≤ F(B+|P|), with stack fuel 2^(F(B+|P|)+1). The bound is on depth and output, not number of operations or an ordinal rank. In particular this applies to bounded-width descendants of p_BO and of its gain-2 child; the entry is for the root, not for the potentially bigger descendant.

## Why the same witness works

The first three pins c,x,y support a lining of length B. It can be shortened without moving either endpoint. To remove one link, write the final pair as a sending c to z to z', and b sending c to z' to y. Put t = b·a. The application law gives crit(t) = z', t(z') = b(z), t(b(z)) = y, and t fixes z. Approximate the composition t∘t∘a on the initial segment through z by one word. The word has critical point c and sends c to z to y, removing the intermediate link. Repeat to any positive width m ≤ B.

An E edge uses the shortened m-lining, but the old B-lining remains available because the three low pins do not change. M preserves the same pins. Deletion, successor syntactic edges, and prefix cuts restrict the chart. The cap never increases. At each literal call the natural-number dyadic key decreases strictly; a prefix cut never increases it. This is a simultaneous simulation, not a union of separately terminating fixed-input evaluator runs.

## What would still prove raw rank

Under total F a bad path must use unbounded E widths on every tail. Even on a first-bad-prefix spine, the widths **needed** to reach the next unique bad prefix cannot be bounded on any tail. Taking deliberately bigger E children does not explain this obstruction.

Separate finite depth for all width ceilings does not imply well-foundedness by itself. For example, let E(L_k,m) return M_k when m ≥ k and a terminal state otherwise, and let M(M_k)=L_(k+1). Each bounded-width subgraph terminates, but choosing m=k creates an infinite path. This is a quantifier control, not a counterexample in Qi's rewrite system. One possible sufficient missing lemma is that any raw counterexample admits one bounded-width cut spine. Another route would be a single well-founded cap/action construction that can use all widths.

## Testing the ordinal lift

The actual shift by application of u_2 sends each generator orbit pin κ_j, j≥2, to κ_(j+1) and carries the source fit for B to B+1. The fixed-shift direct limit cannot embed in a well-order: the stage-B copies of κ_2 descend strictly. A moving shift by u_(B+1) also carries the fits and its **orbit rail** has a limit of order type ω+ω. This alternative therefore passes the order-only test. But its source chart starts 0,1,ω,ω+1, and even the second base row /1 requires an increasing action sending 1 to ω and ω to ω+1. On the full ordinal segment there is nowhere to send 2. Extra points and enough room between moving pins are essential. This does not refute a lift on a larger carrier with the appropriate intervals and observer, or Total F ⇒ general_i1.

Lean: AppLiningShorten, AppDyadicBoundedPaths, AppOrbitGluing.


The numeric-only control in `QiEvaluatorBoundedCuts` already gives bounded-cut accessibility on stable tapes from a successful numeric run. The dyadic result above is a different witness: it directly controls every valid chart, tape size, and numerical output with one F entry, without a stability assumption in the path theorem. See `I1-BO-NUMERIC-GROWTH.md` for the stronger BO/gain-two comparison.

`AppLimitCapacity` gives the explicit width requirement at **every** valid limit, not only the first nested example: for some a≥3 and b>0 with a+b=|P|, the child at positive width m has |E(P,m)|+1=a+b·2^m. No fixed natural cap can fit all those children, even if their charts are reselected independently. On an ordinal carrier, if the child charts agree at one fixed pin γ, a cap for all children must be at least γ+ω. This rules out increasing the finite observer without changing the shape of the semantic cap.

There is a second, independent moving-rail obstruction in `AppMovingObserverBarrier`. Transport one word by the genuine applications u_(B+1), and take its iterated self-applications. Left distributivity transports the entire family. At every stage these words have distinct critical points on successive moving orbit pins, but every **fixed** finite Laver observation is eventually top for all of them. Merely giving the rail more ordinal room does not repair those observations. A stage-dependent observer still might work. A cap above the entire transported self-application orbit would also need to restrict same-cap left application: retaining every active self-application gives an infinite descending chain.

## Constructive repair: move the observer with the cap

`AppMovingObserver` shows that an actual word t transports the observer at L to the observer at t(L). Its row at t(L) has first-hit period exactly 2^L, not just at most 2^L. The increasing first period is an exact embedding of the smaller Laver table, and for any words u,v the order of their reads at L agrees with the order of t·u,t·v at t(L). Thus the failure of **fixed** eventual coordinates is not a failure of all observers.

In reverse-depth coordinates d = 2^L − value, every coordinate d < 2^crit(t) is fixed. At L = crit(t) this is the whole observer. A dyadic boundary 2^s with s<L maps to 2^t(s), and its finite offsets d are transported exactly once 2d < 2^crit(t). The period bound making the latter work is uniform in the boundary: a row at depth 2^s+d, d<2^s, hits top within 2d, by projection to the last d residues of the smaller table. These are actual table computations in Lean, not arbitrary order embeddings.

## Uniform semantic lift of all raw calls

`AppMovingRawLift` uses this moving system to lift **every** raw path, not just paths with a predetermined width ceiling. A state holds a stage and a real capped dyadic word. Promotions are genuine left applications by u_(stage+2): they transport all rows and keep the three low pins aligned with the next canonical chart. At a literal call with index j, first promote to a stage with a lining of length at least j+1, shorten it without changing endpoints, and apply the checked edge theorem. Limit steps use two actual same-cap applications. M uses one. The remaining clauses drop the cap. The next state again has the same aligned first three pins.

Consequently total F implies raw rank **if** these moving semantic states are accessible at the realized roots. No extra chart-existence, width, or edge-simulation hypothesis is hidden there. What is open is well-foundedness of the moving order, including caps and the interiors of reverse-depth intervals under arbitrarily many promotions. The finite dyadic observers do not prove this by themselves. The results neither prove nor refute Total F ⇒ general_i1.

`AppFirstMovingCap` proves that the moving semantic order is well-founded for **all states through the first moving cap**. Below it, promotion fixes the cap and its ordinary dyadic fuel; at it, promotion preserves the exact reverse depth and hence the ordinal key ω+depth. A smaller cap enters the lower stratum. This does not cover any realized raw state of the uniform construction: its third pin is precisely that first moving cap and its literal final cap is strictly above it. Thus the open well-foundedness is at genuinely higher moving caps, not at the first boundary.

At every higher rail cap, `AppHigherMovingShoulder` also proves an initial segment of the **same-cap** order well-founded. Writing p = 2^(first moving critical), depths below p keep their finite key, and depths p+d with 2d<p keep ω+d. The relation includes all same-cap predecessors in this segment, not just selectively matched edges. It makes no claim about a drop to an intermediate cap.

The literal step-three limit gives a decisive test of this repair. Its cap word has critical point at the first pin and maps the **third** pin (the first moving critical) to the final cap. Its row at that observer has first-hit period p. `AppLimitObserverWall` proves that its reverse depth lies **outside** the entire proved shoulder: 2·(depth−p)≥p. This includes the actual first nested limit, whose every E child also has a checked lift. Hence extending the observer just a finite shoulder beyond the first moving power cannot prove even the literal limit rule by the new order; a larger stratum is needed.

The period-capacity calculation can be sharpened. If a dyadic row of critical exponent c has first-hit period 2^k at level n>k, its reverse depth is at least 2^(k+1)−2^c. Repeated projection rules out the lower half of each remaining dyadic interval between 2^k and this bound. This uses the exact quotient period-capacity theorem from the Lineages finite tables, not numerical enumeration.

Applied to the literal step-three limit, the width-one lining gives an actual same-cap chain J → h → h·h, with h=J·l. Here u is the initial copied pin and v the penultimate pin. The observer depth of h·h is exactly 2^v; the depth of h is at least 2^(v+1)−2^u; the parent's depth is strictly greater still. This tests the actual application comparison against the moving observer, including the exact dyadic boundary—not just a relabeled ordinal chart. Checked in `AppObserverDepthLower`.

`AppMovingCapFrontier` localizes any remaining counterexample to one **fixed finite orbit bound**: the root for a tape of length L lies at offset L−1 and every semantic predecessor stays below that offset's transported cap. Well-foundedness of each orbit-bounded initial segment suffices. Any bad semantic chain within such a segment must reach unbounded stages on every tail. Thus a larger finite observer, or even several fixed stages, cannot decide the missing condition.