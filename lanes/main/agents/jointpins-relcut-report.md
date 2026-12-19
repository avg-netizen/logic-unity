# JOINTPINS, E side: `RelCut S_E` lane report (Claude subagent, Opus 5.5, 2026-12-18)

Target: prove or refute `RelCut S_E` (equivalently `S_E = C_E`).
**Outcome: none of (a), (b), (c) was reached.** `S_E = C_E` is still open. What I proved is a new
general law about the least failing parameter. It is not a threshold raise, but it does not move
the known frontier either (`p* ≥ ε₀·ω²`, from `A-R1606`).

## File

| Module | Lines | Built |
|---|---|---|
| `lean/LogicUnity/CrossRepo/JointPinsLaneTwoSidedPin.lean` | 428 | `lanes/main/lb.sh JointPinsLaneTwoSidedPin`: builds; no `sorry`, no `native_decide`, no `axiom` |

The only diagnostic is one style-linter warning (`<;>`) inside a finite case split.

## What is proved (ZFC, any well-order, no measure)

Background. `FixedParam a p` means `∀ b ≥ a, E 1 (p, a) (p, b)`. For fixed `a` these `p` form an
initial segment. At `a = S_E` that segment is all of `[0, S_E)` iff `S_E = C_E`; otherwise it is
`[0, p*)` with `p* = leastFailParam` (`A-R1606`).

Definitions. Each is relative to a bound `a` and uses parameters strictly below `p`:
- `LowerPinBelow a p`: some parameterized demand (parameters `< p`) has a realization whose
  coordinate `i` equals `p`, and every realization lying below `a` has coordinate `i ≥ p`.
- `UpperPinBelow a p`: the same with `≤ p` (p is the *greatest* value).
- `LowerPin p` and `UpperPin p` are the unbounded versions. They imply the bounded ones
  (`LowerPin.below`, `UpperPin.below`).

Theorems:
- **`fixedParam_of_twoSidedPin`** `[NoMaxOrder Ω]`. Suppose every `q < p` has `FixedParam a q`,
  `p < a`, some point lies below `p`, and `LowerPinBelow a p ∧ UpperPinBelow a p`. Then
  `FixedParam a p`.
  - Proof idea: take the response for the largest test point `q < p`. It fixes everything below
    `p`. Responses keep rows only positively, so the lower pin forces `h p ≥ p` and the upper pin
    forces `h p ≤ p`. Hence `h p = p`.
  - Consequence: for every `a`, the first parameter that fails is never two-sided pinned.
- **`leastFailParam_not_twoSided`**. If `S_E < C_E`, then `p*` is not both `LowerPinBelow S_E`
  and `UpperPinBelow S_E`.
- Upper-pin instances:
  - **`upperPin_of_reachLength`**: `e < p`, `Reach e p`, and no `c > p` with `Reach e c`
    together give `UpperPin p`. A reach length is an upper pin.
  - **`upperPin_of_rowLength`**: `e < d < p`, `E 1 (e,d)(e,p)`, and no `c > p` with
    `E 1 (e,d)(e,c)` together give `UpperPin p`.
- Lower-pin instances:
  - **`lowerPin_of_covBy`**: `q ⋖ p → LowerPin p`.
  - **`lowerPin_of_leastCoord`** and **`lowerPin_of_pinnedBelow`**: a parameter-free least
    coordinate is a lower pin.
- Corollaries, each assuming `S_E < C_E`:
  - **`leastFailParam_not_reachLength_of_lowerPin`**: if `p*` is a lower pin, then `p*` is not
    the reach length of any `e < p*`.
  - **`…_of_covBy`**: the same conclusion when `p*` is a successor.
  - **`…_of_pinnedBelow`**: the same conclusion when `PinnedBelow p*`.
- **`stageOne_eq_coreLimit_of_twoSided_or_relCut1`**. Assume every `p` with `⊥ < p < S_E`
  satisfies one of:
  - `p` is two-sided pinned below `S_E`;
  - `p < D` for some `D ≤ S_E` with `RelCut1 D`.

  Then `S_E = C_E`. This is a mixed covering criterion. It is implied by `RelCut S_E` and by
  cofinal `RelCut1`. Its first alternative lets stretches without restart cuts be covered point
  by point.

Axioms (`#print axioms`):
- `fixedParam_of_twoSidedPin`, `upperPin_of_reachLength`, `upperPin_of_rowLength`,
  `lowerPin_of_covBy`, `leastFailParam_not_twoSided`,
  `leastFailParam_not_reachLength_of_lowerPin`, `…_of_covBy`, `…_of_pinnedBelow`,
  `stageOne_eq_coreLimit_of_twoSided_or_relCut1`: `[propext, Classical.choice, Quot.sound]`.
- `lowerPin_of_leastCoord`: `[propext, Quot.sound]`.

## What this tells us about a possible gap [Lean + paper]

If `S_E < C_E`, then `p*` must be one of two kinds:
- a successor that is not an upper pin below `S_E`; or
- a limit that is not two-sided pinned and that lies above every `RelCut1` cut `≤ S_E`.

A successor is automatically a lower pin, so for successors the missing ingredient is exactly an
upper bound.

Why lower pins alone cannot finish the job [paper, not formalized]: the argument above uses only
the response axioms, so it applies to any positive relational structure. In such structures,
lower pinning without upper pinning does not prevent a gap. Two examples on ordinals with one
extra binary relation `R`, where maps must preserve `<` and `R` positively, with `S` and `C`
defined as for `E`:
1. `R = {(1, ω·2)} ∪ {(n,k) : 2 ≤ n < k < ω}`.
   - Every positive demand is realized inside `[2, ω)`, so `S = ω`.
   - The demand `R(1, y)` over the parameter `1` has least top `ω·2 ≥ S`, so there is a gap,
     with `p* = 1`.
   - `1` is a lower pin (the least point above `0`) but not an upper pin.
2. `R = {(ω, ω·3)} ∪ {(n, ω·2+n) : n < ω}`.
   - No target is a source and no edge can be nested inside another. So every realizable
     parameter-free demand can use finite sources, and `S = ω·3`.
   - The parameter `ω` has least top `ω·3 = S`, so there is a gap with `p* = ω`.
   - `ω` is a limit and is not a lower pin: in any realization, `ω` can be replaced by a large
     finite source.

So a proof of `S_E = C_E` has to use structure specific to `E` exactly at points that are not
two-sided pinned. One such feature: a single fixed parameter lowers for free (`E_lower_param`),
which the relation `R` in example 1 lacks. In practice that means the classification and lowering
results computed so far (`LowerCut`, `RelCut`), or a uniform arithmetic description of `E`, which
does not exist yet.

## Not done / corrections

- The roadmap's "first test" (is `ε₀` the least first coordinate of `shiftDemand`?) was already
  answered in `A-R1606`: the least first coordinate is `ε₀·ω` (`shiftDemand_leastCoord_zero`), and
  `ε₀` is pinned by a different demand (`pinnedBelowIn_eps0_of_gt`). I did not redo it.
- The converse `S_E = C_E → RelCut S_E` is not proved anywhere. The two are known to agree only on
  the rows `E 1 (⊥, S_E)(⊥, c)` (`stageOne_eq_coreLimit_iff_bot_rows`). So "equivalently" in the
  brief is accurate for `S_E = C_E ↔ BotRows`, not for `RelCut S_E` itself.
- No upper pin is known for limits such as `ω`. That this is impossible is plausible but not
  proved.
- I made no attempt to compute `E` above `ε₀·ω²`.

## Single remaining open statement

`S_E = C_E`, equivalently `∀ p < S_E, FixedParam S_E p`. By the law above, a counterexample's least
failing parameter is either a limit that is not two-sided pinned, or a successor that is not an
upper pin below `S_E`. The sharpest open sub-question: does `FixedParam S_E q` imply
`FixedParam S_E q⁺`? (Equivalently: can `p*` be a successor?) For successors this is the same as
asking whether the response's image of `q⁺` can be slid down to `q⁺`.

---

## Addendum 2026-12-18 23:22 CST (second round, claim `2026-12-18-2310-claude-lane-jointpins-close.md`)

**Target `S_E = C_E` or a strict gap: not closed.** I am stopping under rule (2). I can identify
precisely what input is missing. I cannot give a formal proof that the statement is undecidable
from the definitions, and no such proof should be expected: `S_E = C_E` is a definite statement
about countable ordinals.

### New Lean: `lean/LogicUnity/CrossRepo/JointPinsLaneThresholds.lean` (119 lines)

Built with `lanes/main/lb.sh JointPinsLaneThresholds`. No `sorry`, `native_decide` or `axiom`.

Terminology: for a pair `a ≤ b`, the *threshold* is the end of the initial segment
`{q | E 1 (q, a) (q, b)}`. `S_E = C_E` holds iff the threshold of `(S_E, C_E)` is `S_E`.

- `E1_of_reach` (ZFC, any well-order): `q < p ≤ p' ≤ c` and `Reach p c` give `E 1 (q,p')(q,c)`.
  Axioms `[propext, Classical.choice, Quot.sound]`.
- `not_E1_succ_target`: `p ⋖ p'` and `p' < c` give `¬ E 1 (p,p')(p,c)`.
  Axioms `[propext, Quot.sound]`.
- `threshold_of_reach_succ`: if `p ⋖ p' < c` and `Reach p c`, then the threshold of `(p', c)` is
  exactly `p`. Axioms `[propext, Classical.choice, Quot.sound]`.
- `eps0_threshold`: `(ε₀+1, ε₀+2)` has threshold exactly `ε₀`, and `ε₀` is a limit.
  Axioms `[propext, Classical.choice, Quot.sound]`.

**What it settles.** "The first failing parameter is never a limit" is **false in `E` itself**, as
a law about thresholds of arbitrary pairs. A proof of `S_E = C_E` therefore cannot dispose of the
limit case by such a law. It has to use the specific pair `(S_E, C_E)`.

**What it says about the pair `(S_E, C_E)`.** The thresholds above are *witnessed*: the threshold
point reaches the roof. By the classifications (`E_succ_lt_eps0_mul_omega_iff`), every width-one
threshold below `ε₀·ω` is witnessed this way. At `(S_E, C_E)`:
- no point below `S_E` reaches past `S_E` (`reach_lt_iterCore`);
- `Reach S_E C_E` already means `S_E = C_E`.

So in a gap, `p*` would be an **unwitnessed threshold**: `E 1 (q, S_E)(q, C_E)` for all `q < p*`,
with no reaching point anywhere in `(⊥, S_E]`. The law "every width-one threshold is witnessed"
would give `S_E = C_E`. I do not believe that law. In set-theoretic models, relative Σ1-reflection
without a Σ1-elementary initial segment is common (Σ1 hulls whose collapse is not an elementary
initial segment), and that is exactly an unwitnessed threshold. [paper]

### The successor case [paper; the attempted proof]

A successor `p* = q⁺` is excluded by the following law about rows.

**SI (successor insertion).** If `q` is a fixed coordinate of a row `E n x y` and
`q⁺ < x_{j+1}`, then inserting `q⁺` as a further fixed coordinate gives a row.

SI excludes successors because `E 2 (q, q⁺, a)(q, q⁺, b) ↔ E 1 (q⁺, a)(q⁺, b)`: nothing lies
between `q` and `q⁺`. SI holds below `ε₀·ω`, by the classification.

I attempted a proof of SI by induction on the roof:
- **Setup.** Take a response `r` for the row. It fixes `q`, so `r(q⁺) ≥ q⁺`. Reset `r(q⁺) := q⁺`.
  Order, fixing, pins and bound all survive this change. One sub-step is checked: in any row
  with `q` a fixed coordinate, `q⁺` can be neither a moving target nor a moving source. Only the
  "keep" clause needs work.
- **Rows where `q` and `q⁺` are both fixed coordinates.** These reduce to SI at a smaller roof:
  drop `q⁺` with `E.restrict`, take the image, and re-insert `q⁺`.
- **Where the proof breaks.** Test-set rows in which `q⁺` is a *moving source* (`q⁺ ↦ u_i ≤ q`,
  with `q` not fixed in that row). Transferring a response requires moving the test points in
  `(q⁺, r(q⁺))` past the image of `r(q⁺)`, so no response transfer is order-preserving. No
  argument from the response axioms alone covers this case.

### Precise statement of what is missing

The general (response-axiom) machinery is exhausted at the following points.
- **Two-sided law.** It is sharp: lower pins alone allow gaps (round-1 toy structures).
- **Limit law.** False in `E` (this round).
- **Successor law.** Blocked at moving-source rows.

To decide `S_E = C_E`, the repo needs **one** of the following new inputs.
1. **A description of `E` on `[ε₀·ω², S_E)`.** It must decide whether the width-one threshold of
   `(S_E, C_E)` is witnessed, i.e. whether `Reach S_E C_E`. The present explicit knowledge ends at
   `ε₀·ω²` (`A-R1606`). Meanwhile `S_E ≥ R_clean ≥ φ(2,0)` (`A-R1565`), so almost all of
   `[0, S_E)` is uncomputed.
2. **A new E-specific closure principle with a proof.** Concretely:
   - SI for moving-source rows (this excludes successor `p*`); and
   - a condensation principle for limit parameters. The analogue of "the Σ1 hull is transitive"
     would be: every point below a least top is two-sided pinned *relative to that least top's
     realization*.

   Neither follows from the response axioms (toy structures, round 1).

What remains open: `S_E = C_E`, equivalently `Reach S_E C_E`.

---

## Addendum 2026-12-18 23:25 CST (resumed round; no new Lean)

The coordinator asked for (i) successor insertion for moving-source rows, or a failing row inside
`E`, and (ii) a decision of `Reach S_E C_E` from what the repo knows about `S_E`. **Neither is
settled.** This round adds no new module. It records what was tried and where each attempt stops.

### (i) Successor case
- **Mixing two rows.** In the hard case a test-set row has `q⁺` as a moving source
  (`q⁺ ↦ uᵢ ≤ q`). Three rows are involved:
  - `R_orig = (L, q⁺, H)`, the row in the test set;
  - `R_img = (L, m, ρH)`, its image under the response;
  - `R_mix = (L, q⁺, ρH)`, the row that is needed.

  When `q⁺` sits only on the source side, `R_img` and `R_mix` have the same target side. `E.comp`
  would then need a row from `(…, m, …)` to `(…, q⁺, …)`, which goes against `Shape` (`m > q⁺`).
  Composing in the other order is trivial. Rows are not monotone in the source side, so nothing
  else closes the gap.
- **Induction on the roof.** It reduces `R_mix` to the existence of a response that fixes `q⁺` and
  sends `H` to exactly `ρH`. That is the statement being proved, so the induction is circular.
- **Search for a counterexample in the known region.** Below `ε₀·ω` every width-one threshold is
  witnessed by a reaching point (`E_succ_lt_eps0_mul_omega_iff`), and successors never reach. So
  there are no successor thresholds there. I also checked the first shift source
  `q = ε₀·ω`: a successor threshold at `q⁺` needs a pair `(a,b)` with `a ≥ q⁺⁺`, yet any test set
  is then forced into `[0, q⁺]` when `a = ε₀·ω+2`. So that candidate fails.

  The shape a counterexample would need is identified: shift roofs from `(q, q⁺)` would have to
  be bounded by some `L`, while shift roofs from `(q, m)` with `m > q⁺` would have to pass `L`. But
  no part of `E` that the repo has computed contains such a pair.

### (ii) Limit case at `(S_E, C_E)`
- **What the repo knows about `S_E`.** It has lower bounds (`φ(2,0) ≤ R_clean ≤ S_E`). Under a
  normal measure it has the reduction to full demands (`stageOne_eq_iSup_fullLeastTop`). It has
  no upper bound on `C_E` and no description of `E` above `ε₀·ω²`.
- **Natural sufficient law.** "The threshold of `(a,b)` reaches `b`", which holds below `ε₀·ω`.
  It would give `S_E = C_E` at once. The attempted proof stops here: from `E 1 (q,a)(q,b)` for all
  `q < p`, nothing forces responses to land below `p` rather than below `a`.
- **The normal measure does not help directly.** `E` on countable ordinals is computed by
  constants in the iterated ultrapower (`JointPinsLos`), so the seeds give no information below
  `C_E`. What they do give is full sequences, and those are already the content of
  `stageOne_eq_iSup_fullLeastTop`.

### About stop condition (2)
`S_E = C_E` is a definite statement about countable ordinals. `E` is unique (`E_unique`), so the
repo's definitions determine the answer. A checked argument that "the definitions cannot settle
it" therefore cannot exist in a formal sense. What can be checked is what *general laws* cannot do:
- the toy structures (round 1, paper);
- the refuted limit law (`eps0_threshold`, Lean).

Closing the target needs new mathematics about `E` on `[ε₀·ω², S_E)`: either a proof of a law such
as "thresholds are witnessed" or successor insertion, or a computed failure. I could not supply
either in this session.
