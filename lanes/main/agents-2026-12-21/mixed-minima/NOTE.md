# MIXED-MINIMA — every recognized Mixed tape has the same first five addresses problem; a least chart must begin [0,1,2,4,t] with 256 ≤ t below the generator orbit; existence is not settled

21 December 2026 · Claude lane (Fable 5.2) · [Lean] Components 3 and 6 · MIXED-MINIMA · **target not settled: reduction, necessary form and exact residual**

Modules: [RoadMixedMinimaStem](../../../../lean/LogicUnity/CrossRepo/RoadMixedMinimaStem.lean), [RoadMixedMinimaParser](../../../../lean/LogicUnity/CrossRepo/RoadMixedMinimaParser.lean). Namespace `LogicUnity.CrossRepo.RoadMixedMinima`.

## Setting

`stem` is the base followed by the row `[0,1,2,3,4]` of stride two. Every legal Mixed position compiles to `stem ++ U` with `U` linked: each row is a link `[0,1,2,p,q,s]` of stride three with p,q,s ≥ 3, or has all entries ≥ 3 (`Mixed.exact`, `Block.linked`). `Triple c x y` is the solver's test that one word has first moved index c and sends c to x and x to y. Write τ for the least t with `Triple 2 4 t`.

## Proved [Lean]

1. **One problem for all Mixed tapes.** For valid `stem ++ U` with `U` linked, a list of five addresses is a prefix of an admitted chart exactly when it is an admitted chart of the stem (`prefix_iff`, and `mixed_prefix` for legal positions over any base with `Jumps T F`). No totality is used. The later rows cost nothing on five addresses: their truncations are realized by `(w·u)·w` for the stem words u, w, or by a jump word.
2. **Charts on the base points.** `Admitted stem [0,1,2,z,t] ↔ 4 ≤ z ∧ Triple 2 z t` (`stem_base_iff`). The stride-two row is recovered from the triple by pulling its orbit back to the generator orbit through one composite (`orbit_pull`).
3. **Form of a least chart.** Under `Leveled`, if `stem ++ U` has a least chart ys then `ys.take 5` is a least chart of the stem (`least_prefix`), and `ys.take 5 = [0,1,2,4,t]` with `Triple 2 4 t`, **256 ≤ t**, **t strictly below the fourth generator iterate** `cap H stem`, t ≤ the fifth address of every chart of the stem, and t ≤ s for every `Triple 2 z s` with z ≥ 4 (`linked_least`, `mixed_least`, `parsed_least`, `epsilon_parsed_least`, `gain_limit_least`).
4. **The generator orbit is never least** on these tapes (`linked_not_orbit`, `mixed_not_orbit`, `parsed_not_orbit`, `gain_limit_not_orbit`). The eighth left power has first moved index 3, sends 3 to 4, and sends 4 strictly below the fourth generator iterate (`eighth`). With a translation by 2 it gives a chart `[0,1,2,4,t]` below the orbit (`stem_below`, needing only visibility of the fourth iterate).
5. **The bound 256.** `Triple 2 4 t → 256 ≤ t` (`triple_256`): apply the word to the generator twice to get a word 1 ↦ 4 ↦ g ↦ t fixing 0, then use the square bounds at 4 and 16 (`Slide.square`, `returns_four`, `returns_sixteen`). So no table of height below 257 certifies a chart of a Mixed tape with the minimal fourth address.
6. **Exact criterion for the stem.** Under `Leveled`: `(∃ xs, Least stem xs) ↔ ∃ t, Triple 2 4 t ∧ ∀ ys, Admitted stem ys → t ≤ read ys 4` (`stem_least_iff`). Right to left needs no hypothesis.

## Not proved

**No recognized Mixed tape is settled either way.** Not `gainLimit`, and not the stem.

**Residual 1 (stem).** Every admitted chart of the stem has fifth address ≥ τ. By 6 this is equivalent to a least chart of the stem, and by 3 it is necessary for a least chart of any Mixed tape. On the base points it reads: *no triple from 2 through z ≥ 5 ends below τ* (by 2). A falsifier is one admitted chart of the stem with fifth address below τ, for instance one `Triple 2 z t` with z ≥ 5 and t < τ. Under `Leveled` it would leave **every** recognized Mixed tape without a least chart at once (by 3).

**Residual 2 (beyond five addresses).** Nothing is proved about addresses 5 onward. [hand] On the seed tape the next step is the same question one anchor up: on the base points the row `[0,1,2,3,4,5]` of stride three asks for a triple from 4 through the fifth address x, where x ≥ τ may be any end of a triple from 2 through 4. Is the least end attained at x = τ?

## Why it stopped here [hand]

- This is the anchor-2 case of the triple arithmetic. A-R1802, 1806, 1828, 1829 settle anchors 0 and 1, where the cheap middles are the endpoints of return chains (powers of two, towers) and the cost at each is an explicit number. For anchor 2 the pair (2,4) does carry a return chain (2 ↦ 3 ↦ 4, `(returns_pow 1).upper`), so by analogy 4 should be the cheap middle and Residual 1 should hold. The proofs for anchors 0 and 1 compare both sides with an explicit value (2y, y²). Here the value τ is not known, only 256 ≤ τ < fourth iterate.
- I found no way to turn a triple through z ≥ 5 into one through 4 that ends no later. Applying its word b to another word gives first moved index 0, 1 or ≥ 5. Applying another word g to b gives the images g(b(·)), which are no smaller than those of b. So the comparison needs an absolute bound on τ, or a new idea.
- The natural guess that every word with first moved index 2 or 3 sends 4 to at least the fourth generator iterate is **false** [Lean, `eighth`]. Following orbits through the left powers 8…14 gives one value s = (8th)(4) = (12th)(4) = (14th)(16), and the 14th left power has orbit 1, 4, 16, s. So 256 ≤ τ ≤ s < fourth iterate. Whether τ = s is open.
- The conflict of A-R1806 uses a row anchored at an old address whose middle address was fixed by a different row off that anchor's cheap middles. In the stem the anchor and the middle come from the same orbit, so that conflict is not forced at the first five addresses. The first rows of that kind in the grammar are the links that skip an address (`nodeRow 6 8`, `nodeRow 3 9`); they lie behind Residual 2.

## Computation (not a theorem)

Laver tables A_N for N ≤ 26, one run with halting at N = 26: the only triples from 2 with end ≤ 25 are (2,3,t); the only four-point orbits with end ≤ 25 are (c,c+1,c+2,·) for c ∈ {0,4,8,…} and (0,4,8,·). Used to find the statements above; superseded by 5. Programs in `archive/`.

## Verification

`lake build LogicUnity.CrossRepo.RoadMixedMinimaStem LogicUnity.CrossRepo.RoadMixedMinimaParser` passed (6142 jobs, `build.log`). All 19 printed axiom lists are `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no new axiom. No existing file was edited.
