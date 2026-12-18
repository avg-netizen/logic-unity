# Roadmap to the full I-1 programme

2026-12-17 · Claude main thread (Fable 5.2) and Astra 6.3 high: two independent sweeps and three exchanges.

**Updated 2026-12-18 16:07 CST (user decision):** `A = C` is demoted behind `C = W` and is no longer a main line; one bridge to Wilken's arithmetic, `WILKEN-BRIDGE`, is taken out of Pruned and queued for `HEIGHT`. Inbox filed through **A-R1600**.

Updated 2026-12-17, 22:25 CST, after Exchange 3 (`lanes/astra/R-roadmap/{EXCHANGE-3,COMMENT-3}.md`) and filing through **A-R1565** (reviewed baseline `42d3fab` + `A-R1564` `CompilerUniformJump` + `A-R1565` `RoadmapAudit3`; evening Dot `DotWilkenHeight*` inbox drops remain pending integration).

**This file decides what is worked on.** It replaces older work lists and `[open]` tags. The user's priority and scope (`I1-PROGRAMME.md` §2 and "Priority") and the SHELVED block of `I1-FRONTIER.md` stand above it.
Full arguments: `lanes/astra/R-roadmap/{REPORT,REPLY,REVIEW,EXCHANGE-3,COMMENT-3}.md`. New Lean results: `A-R1418`, `A-R1565`. State by component: `I1-FRONTIER.md`.

Grades: [Lean] checked here · [source] read in a paper · [hand] argument, not formalized · [conj] conjecture.

## Rule for targets

Keep a target only for a named need that nothing already meets. "Open" is not a reason.
To add one, state the claim, the component that needs it, what settles it either way, and what uses the result.
When a need is met, move the target to **Pruned** in the same commit, and keep its results.

## Where this is going

I-1 asks for a finite calculus of embedding patterns that mirrors the large-cardinal hierarchy and can be used in proof theory.
Carlson's order-two benchmark has four parts: which finite patterns occur, unique pointwise-least copies, a computable comparison of names, and agreement between different hierarchies on the patterns they share [source: Carlson 2009, Thms 14.10–11; 2011, Categoricity Theorem and Cor. 0.8]. He named the next step: structures "with embeddings which move ordinals" [source: 2001, §13].

A level counts as finished when it has a recursive finite calculus, those four results with explicit hypotheses, a theorem saying which embeddings the patterns recover, comparison under iteration where that applies, strength bounds from both sides, and a use in an actual proof. Track A also needs one construction that yields its four families and carries a theorem between them.

| Stage | What it tests | State |
|---|---|---|
| 0. Pure R₂ | nothing moves; control case | the four **pure** results are [Lean], plus uniform exact compilation & preserved comparator below φ(2,0) (A-R1564). Its global height has no independent number yet |
| 1. One moved point | the triple `RecursiveTriples.T`: every finite positive test has a response sending b to a | [Lean] recursion, uniqueness, the positive laws, recognition on four points. No list of positive laws suffices from seven points on (A-R1487) |
| 2. Several points at once; Candidate A | joint pins, and what they mean on Qi's rows | [Lean] one relation E for ≤₁, the triple and Qi's rows, with composition; strict hierarchy in width; E certifies every valid clean pattern under finite charts (A-R1488). Ranks exist from a finite-chart supplier strictly below the first ω-Erdős cardinal if there is one (A-R1360). Least copies and general comparison open. The system with completion has Łoś for facts (A-R1525) and first-order formulas (A-R1557), end-extension invariance (A-R1526), countable copies, a least countable core point C_I in ZFC (club set of countable core points in ω₁, A-R1548–A-R1550), stage-1 rank bounds `R_clean ≤ S_E ≤ C_E` and `R_all ≤ S_I ≤ C_I` under a normal measure (A-R1565), two-mover completion lift at `|A| = 2`, and the seed-reindexing gap for two applications (A-R1556, A-R1565) |
| 3. One normal measure, Mitchell order | which data beyond order a pattern must record | [Lean] dependent names decide Mitchell order (A-R1495); finite-support iterated ultrapowers of small one-measure structures satisfy `LinearCoiterSystem` and terminate on real disagreements including a Mitchell pair (A-R1521); canonical finite-depth atoms `D n ∈ U ↔ depth n U` (A-R1565); iterations along any well-ordered index set with a measure per index (A-R1560). First-order formulas over `<, =` and image facts cannot separate equal-length lists of normal measures on one order (`measures_agree`, A-R1560), increasing tuples of seeds with ground constants (`seeds_type`, A-R1557), measured well-orders (elementary chain, A-R1561), or equal-length increasing tuples of measurable points over common parameters below them (A-R1562). One-step ultrapower length is strictly monotone along ◁ (A-R1563) |
| 4. Strong, Woodin, supercompact | coherent extenders and strategies, or fine normal measures | admission tests only (REPORT §VI) |
| 5. I3 and I2 | embeddings of rank fragments | total Laver F implies total Qi f [Lean]. No reconstruction |

The stages organize work. They are not a claimed chain of implications or of consistency strengths.

**What the sweep and Exchanges 2–3 changed.** B is the rank of `p_BO`, C is `coreBound`, A is `canonicalAnswer 2` (A ≤ C [Lean]), W is `Wilken2021.oneInf stdΩ`, and O is the order type of Carlson's Buchholz segment below D₀D_ω0.
1. Valid stable tapes have every rank B·ωⁿ [Lean, A-R1418]. So if B ≥ C, no reading of all Qi tapes into pure R₂ can preserve strict rank comparison [hand]. The tapes below `p_BO` have exactly the ranks below B [Lean], and that cone is the right thing to compare.
2. Larger ordinals need not mean stronger embeddings. The T-table on bare seeds of an iterated normal measure is full whatever the measure [Lean, A-R1450, A-R1453]. Over `<, =` and image-system facts, first-order formulas cannot separate equal-length lists of normal measures on one order (A-R1560), measured well-orders (A-R1561), or equal-length increasing tuples of measurable points over common parameters below them (A-R1562); tagging seeds as core adds nothing (A-R1559). This is a limit of first-order definability at named points in this signature: one-step ultrapower length is strictly monotone along ◁ (A-R1563), and canonical finite-depth sets `D n` separate finite Mitchell depth directly (A-R1565).
3. Application cannot stay inside seed-reindexing shifts (`Review.gap`, A-R1565): for `j(sᵢ) = sᵢ₊₁`, `k(s₀) = s₀`, `k ∘ j = j ∘ j`, and `r ∘ k = k ∘ j`, strict monotonicity forces **`s₂ < r(s₁) < s₃`** (`r(s₁) ∉ range s`), so application must act *between* seeds on the full ultrapower.
4. Equal order types give an abstract isomorphism and no more. A comparison counts here when it is a computable translation that preserves and reflects order, or comes with an operation on witnesses proved to commute with it.

## Active targets

Claim in `_Inbox/gemini/logic-unity/claims/` before starting. Release the claim when you stop.

### 1. ALGEBRA — force application to act between seeds
- **Needed by** Track A and REALIZE.
- **Done [Lean].** Abstract mover theorem (`A-R1503`) and shift-map `Mover` instance (`A-R1512`). For the image system with completion, a `MoverI j κ` makes `A ++ j(A) ++ [c]` a fact for `|A| ≥ 3`, `c ≥ j(jκ)`, answering completion by `j(us)`, with the shift map as an instance (`A-R1556`). Using a second mover `k` at `κ` with forward fact preservation lifts this to every `A` beginning `[κ, kκ]` (`double_complete`, `square_instance`, `A-R1565`), while `Review.gap` (`A-R1565`) proves `s₂ < r(s₁) < s₃` (`r(s₁) ∉ range s`) for two proposed applications `k = j · j`, `r = k · j`, ruling out pure seed-reindexing shifts.
- **Next deliverable.** Take `j = up` and `k` the shift fixing index `0` and advancing the rest. Construct a fact-preserving mover `r` at `s₀` with `r ∘ k = k ∘ j` on the iterated ultrapower, or give a finite obstruction to that extension. First require the same intermediate point `r(s₁)` in the transported triple and a completion with its image answer. Check the predicted critical action against the finite action of `A-R1176`. (Concrete test [hand]: outer mover `j³`, inner mover `j²`, `A = [s₀, s₂]`, `c ≥ s₆`, carrying the seed triple to `[s₂, r(s₁), s₃]` with `r(s₁) ∈ (s₂, s₃)`.)
- **Result 2026-12-18 (`A-R1589`) [Lean]: the next deliverable is settled negatively for this model.** With `j = up` and `k` the shift fixing slot 0 and omitting slot 1, `k ∘ j = j ∘ j` holds on every element, and no strictly increasing `r` satisfies `r ∘ k = k ∘ j` on the finite-support iterated ultrapower (`DotBetweenSeedApplicationObstruction`, `AlgebraBetweenSeedObstruction`; the reason is cofinality inside the seed gaps). For every finite set there is a map preserving and reflecting order and facts that satisfies the equation on it (`DotBetweenSeedApplicationFinite`), so the failure is not a single finite diagram. Scope: this ultrapower and these `j`, `k`. **No new deliverable is chosen yet**; two proposals (a different carrier; a coherent family of finite maps) are in the inbox `processed/` folder (`2026-12-18-0014-*`, `2026-12-18-0020-*`) and wait for a decision.
- **Settles.** Either an actual between-seed application mover on the ultrapower, or a finite obstruction blocking it.
- **Keep in Later.** Full left distributivity, a second Track A instance, and reading a direct limit from a pattern.

### 2. JOINTPINS + stage-1 INVARIANCE — test whether stage two exceeds stage one
- **Needed by** 1, 3, 5, 6 and Track A (comparison of names).
- **Done [Lean].** Relation `E(x; y)` for every width (`A-R1488`), end-extension invariance (`A-R1502`), Łoś on the iterated ultrapower (`A-R1511`, `A-R1513`), least copies for one shift row, fans, signed disjunctions, width-zero demands, and shift boundary pins (`A-R1508`, `A-R1517`, `A-R1534–A-R1545`). `E` has no list of positive laws (`A-R1501`) and is strictly the language of clean patterns (`A-R1504`). Both absolute least countable core points `C_E` (`A-R1514`, `A-R1520`) and `C_I` (`A-R1548–A-R1550`, `A-R1555`) exist in ZFC in every well-order with strictly bounded countable subsets, are countable, and are invariant across all such well-orders. Writing `S_E = (iterCore ordinal_omegaRegular 1).1`, `S_I = ImageCore.next 0`, and `R_clean`, `R_all` for the two raw rank suprema, `A-R1565` (`clean_rank_first`, `rank_first`) sharpens the normal-measure chains to:
  - `φ(2,0) ≤ R_clean ≤ S_E ≤ C_E` (with `φ(2,0) ≤ R_clean` unconditional for ranked clean tapes, and `ε₀ ≤ S_E`, `A-R1545`),
  - `B · ω^ω ≤ R_all ≤ S_I ≤ C_I` (using `A-R1418`'s valid `B · ωⁿ` tapes).
- **Next deliverable.** Decide whether stage two exceeds stage one:
  - On `E`: exhibit a realizable demand with parameters below `S_E` whose least top is `≥ S_E`, or prove parameter closure (`JointPinsStageOne.stageOne_eq_coreLimit_iff_param_closed`).
  - On `I`: exhibit a finite `F` with no exact copy below `S_I` fixing `F ∩ S_I`, or prove `Covers S_I S_I`.
  Start on `E` and reuse the argument on `I` where it preserves both signs.
- **Progress 2026-12-18 (`A-R1584`, `A-R1585`) [Lean], not settled.** On `E`: every proper moving-pin row has top above `ε₀·ω`, with an exact classification of width 0 on `[0, ε₀·ω)` and stage-one parameter closure below `ε₀` (`JointPinsEps0StageOneClosure`, `JointPinsEps0MulOmega`). On `I`: `Covers (ω^(ω+1)) S_I` (`ImageCoreNoCrossingShift`). Neither decides `S_E = C_E` or `S_I = C_I`. The thresholds were raised one ordinal at a time; the next step should be a general closure law or a strict gap, not the next threshold.
- **Settles.** One strict gap (`S_E < C_E` or `S_I < C_I`) immediately disproves the corresponding rank-supremum equality (`R_clean = C_E` or `R_all = C_I`) under a normal measure. Stabilization leaves rank cofinality (`R_clean = S_E`, `R_all = S_I`) as the next step (for `E`, the full comparable-row demand on `k` points reduces cofinality to one family [hand]). Stage one gives a semantic supremum, not yet effective selection or comparison.
- **Not wanted.** Occurrence tables for `E`; more positive laws; comparing `C_I` against `C_E` or `C` (stays in Later until a diagram-preserving translation is proposed).

### 3. CONE — bound the actual compact dialogue uniformly (`B = O`)
- **Claim [conj].** `B = O`.
- **Needed by** 6, 8, 10 and Track A.
- **Done [Lean].** Exact active-copy clause for every donor count and frame stack (`A-R1551`); `fundamentalGain_exact` and `exact_bo : rank(p_BO) = mass Bheight` (`A-R1552`); `O` is an epsilon number so `B = O ⇔ Bheight = O` (`bo_iff_height`, `A-R1554`). Carlson's cut `O` is a checked well-order with `ConeBuchholzLevels.calibration_cut_iff_from_two` (`A-R1524`, `A-R1535`, `A-R1539`, `A-R1542`). Known placements: `level 1 < gain 2 = psiS svoOmega 0 < psi0 Ω₂ 0`.
- **Next deliverable.** Write `H_m = height(fundamentalTree m)` and `L_n = index(level n)` (both strict comparisons transfer between gains and heights since `mass` is strictly increasing and fixes each `L_n` by `E_index_level`):
  - **Up (first priority):** `∀ m, ∃ n, H_m < L_n`. Bound represented `pendingExact` dialogues stably under `readScoped` (including the pushed owner in `pendingPositive`), allowing the target level to rise; a uniform translation into a later cut level suffices.
  - **Down:** `∀ n ≥ 2, ∃ m, L_n < H_m`. Levels 0 and 1 are covered by `gain 2`; requires a uniform construction realizing or dominating the level terms (`A-R1518` stays inside countable type lifting and does not reach above `gain 2`).
  *(Note: `ConeBuchholzNCardinal.hasRankRaw_bo_of_psiN_domination` is one sufficient route, not a necessary hypothesis of `calibration_cut_iff_from_two`.)*
- **Result 2026-12-18 (`A-R1582`, `A-R1583`) [Lean]: Up is done.** `ConeUpBuchholzBound.Bheight_le_O : Bheight ≤ O` in ZFC, with `height (fundamentalTree m) < index (level (2^(m+1)+1))`. **What is left of `B = O` is Down, `O ≤ Bheight`**; `hasRankRaw_bo_O_of_O_le_Bheight` derives the named rank statement from it. Down has an engine (`ConeDownStepA`, `ConeDownStepB`, `ConeDownCrossLevelBridge`) and a named pointwise `.ask` obstruction, no proof. Dot's finite certificates for Up and for strict descent are in `A-R1583`.
- **Down, 2026-12-18 16:46 CST** (`A-R1603`) [Lean], not proved. `ConeDownOpusObstruction.down_iff_levels`: `O ≤ Bheight ↔ ∀ n ≥ 2, ∃ m, L n < H m`. The lane's bridge condition at `(N, n)` forces `N ≤ 2^(n+4)` (`topBridge_depth`), so it is one statement per level. Level 2 is reduced to one unproved transfer, `Transfer2` (`level_two_of_transfer : Transfer2 → L 2 < H 4`); it does not follow from the existing engine by changing the measure, because level-zero strength is not monotone in `evalM 1`. Next deliverable for Down: succ/lim/ask rules for the multi-stage `MultiStrongK`, a class of answer-monotone level-one trees closed under the level-one operators, then `Transfer2`; and a formulation for `N ≥ 3` in the enriched hull of `ConeDownUniformLower`.
- **Settles.** A gain/height above `O`, or one level above all gains/heights, refutes `B = O`. A failed valuation retires only that valuation.
- **Not wanted.** Exact values of `gain 3, 4, …` one at a time; better constants in the recurrence.

## Queue

The first steps are independent of the three Active targets above (each names its own dependencies), so free sessions can take them now.

| Name | Target | Needed by | Settled by |
|---|---|---|---|
| HEIGHT | `C = W` (`RoadmapHeight.internal_test`: **Rich** and **Stops**). **Prefer Stops:** produce native open walls below `W` cofinal in `W` (e.g. one strictly above each finite level and still below `W`; cofinality within each level is stronger than needed). For **Rich**, use `∀ d, ∃ m, chainValue (d+2) < thetaSup stdΩ (m+1) 0` from `HeightUniformLevels` (retire `A-R1553`'s finite-coefficient `locChain` family for Rich — it stays below `φ(ω,0)` while a native 3-point row-2 chain already needs source `≥ φ(ω²,0)`). Restore to Active on a proposed uniform native witness. Replaces the general Wilken import (parked at `W215`) | 3, 6, 8 | uniform native open walls cofinal in `W` (Stops) and a uniform chain family (Rich), or a counter-bound. Not the next single collapse |
| WILKEN-BRIDGE | **The link between the native rows and Wilken's arithmetic, one statement, not the import.** The repo has the arithmetic side checked (`Wilken2021*`, `W22`–`W215`: ϑ, localization, μ (`Wilken2021MuNormal.muOp`, `Wilken2021MuBase`), tracking chains, κ/ν/dp evaluation through Corollary 3.47(1)) and the native side checked (`kappaVal`, `lhVal`, `muVal`, `nuVal`; successor and additive laws; `κ(α·ω^δ) = lh(α)·ω^δ` and `κ(α⁺) = lh(α)·α⁺`, `A-R1595`; `μ ≤ ω` at successor epsilon indices and `lh(α₁⁺) < α₁⁺⁺`, `A-R1600`; `μ(α₁) = α₁⁺`, `A-R1578`). Nothing yet says they describe the same function. **Target:** for epsilon `α` below `A`, native `muVal R α` equals Wilken's μ of `α`; then native `κ`, `lh` satisfy Wilken's defining clauses and agree with the evaluated tracking chains. **First deliverable:** fix the Lean statement (which arithmetic function, on which domain, with the indexing made explicit — native `κ` is not the identity on epsilon numbers), prove it on the indices where both sides are already known (`ε₀`-band, successor epsilons, `α₁`), or exhibit the first index where the two disagree. **Not wanted:** further `W`-series arithmetic with no native statement attached | `HEIGHT` (3, 6, 8): it is what the lane's own notes name as open (μ at epsilon indices above `α₁`); with `C = W` it gives `A = C` through `DotAnswerCoreWall.answer_eq_of_principal_min1_map` | the equality on the stated domain, or a first disagreement (which would mean the indexing or one of the two formalizations is off) |
| WALLS3 | `HardWallConverseN 3`: below `coreBoundN 3`, is every hard wall the canonical value of a code? Equivalent forms are [Lean] (`A-R1448`, `A-R1470`). A least counterexample lies above `T·ω^ω` (`T` the first proper row-three target), has a hard-wall remainder (`A-R1530`, `A-R1546`), and the question is reduced to downward closure and cofinality of the level-3 isominimal core (`A-R1528`). Stop raising the numerical threshold alone | 1, 3, 6, 9 | a proof of downward closure & cofinality of the level-3 isominimal core, or a signed table whose first occurrence no positive demand explains |
| MEASURE | Transport canonical finite Mitchell-depth atoms `D n` (`D n ∈ U ↔ depth n U`, `A-R1565`) inside `A-R1495`'s `TestExpr` and `A-R1521`'s actual comparison. Prove the finite-depth reading commutes with restriction to initial segments, named pullback, and transport to later stages. Require a seed-dependent test with nonempty support (the existing `ofTestExpr` evaluator ignores support), or exhibit the first incompatible trace. Stop at this finite-depth result | 7, Stage 3 | canonical finite-depth transport with nonempty support, or first incompatible trace |
| DOUBLETREE | Ask whether `ReqTermCover` (already WQO, positive rank monotonicity on ordinary forests) is rank-monotone on well-scoped request terms, or give a covered pair reversing rank. Alternatively restrict synchronized covers (`A-R1523`) to actual logged runs and prove a run invariant excluding the `A-R1533` antichain or realize it there | 5, 8, 10 | rank monotonicity on well-scoped request terms (or logged-run WQO), or a counterexample in that exact domain |

**Queue updates 2026-12-18 (filed from the inbox; each lane's own list of theorems is in the note).**
- **HEIGHT** (`A-R1569–A-R1574`, `A-R1581`), not settled. Stops: `Stops L` holds exactly at `0`, at `coreBound`, and at `κ_ξ` for limit `ξ < A` (`HeightStopsChainTower`); native stops exist strictly above `chainValue 3`; `κ(α₁⁺) = α₁⁺·α₁⁺`, so `κ` is not the identity on epsilon numbers below `A`. Rich: `chainValue 3 = α₁⁺·(ω+1)` (`A-R1578`) and its placement in Wilken's tower is reduced to the placement of `α₁⁺`.
- **WALLS3** (`A-R1586`), not settled. At a least non-positive hard wall: Case B of the dichotomy is impossible at every level, and all 3-point signed tables and all 4-point pure-block tables are eliminated.
- **WALLS3, 2026-12-18 16:37 CST** (`A-R1602`): `HardWallConverseN n ↔ CoverRowOneN n` for every n ≥ 1 (`Walls3OpusCoveringReflection`). A code value is exactly a top that no covering moves down, and at a least counterexample every hypothesis of the witness argument of `A-R1590` holds except one: covering reflection of `[δ, H]` below the root δ must imply `rows 1 δ (H+1)`. So arguments that use coverings only cannot settle WALLS3; what is needed is a signed statement (the pointwise-least covering of a finite subset of `[δ, H]` is an isomorphism) or a signed configuration refuting it.
- **MEASURE** (`A-R1588`): reported done at the stated stopping point (finite-depth atoms transported in `TestExpr` and in the comparison; Dot's guarded depth at supported seeds with sharp agreement at `ω`).
- **DOUBLETREE** (`A-R1587`): `ReqTermCover` is not rank-monotone on well-scoped request terms (refuted); synchronized covers on logged runs are WQO and rank-monotone under the run invariant, with an antichain at `k ≥ 2` showing the invariant's level condition is needed.
- **A = C** (in Later, HEIGHT COMPARISONS; **demoted, see that row**; plan `lanes/main/A-EQUALS-C-PLAN.md` kept as a record): links 1–5 are in Lean (`A-R1568`, `A-R1575–A-R1580`), including both rows of the relative-to-relative order reduction. The first level is closed: `κ(α₁) = α₁`. Open: the same for every chain length. `A-R1590`: every bounded relative wall is witnessed, so the relative recurrence holds at every index with bounded exceptional reaches and the walls at the epsilon numbers need not be computed one at a time.

## Later

| Name | Target | Inputs |
|---|---|---|
| HEIGHT COMPARISONS | `W = O`, and separately `A = C` (keep `C = W` ahead of `A = C`). **`A = C` demoted 2026-12-18 16:07 CST: no component needs it (it is a statement about the Stage-0 control case; the match with Qi runs through `B = O`, `W = O`, `C = W`). Do not start new `A = C` rounds. Rounds already open may finish. It is expected to fall out of `C = W` with `WILKEN-BRIDGE`. Results so far are kept: links 1–5, `A-R1590`, and the case `chainValue 3 < nativeChainIndex 2` (`A-R1600`); what is open is the bound across bases for chains of length 4 and more.** `B = O`, `W = O`, and `C = W` give the pointed match with Qi; `A = C` adds the unmarked one. `A = C` is reduced (`A-R1519`, `A-R1547`: paper proof from Wilken's `κ_(ω^β)` + conditional Lean deduction; pending inbox `2026-12-17-2142` reduces `A = C` to: for every `s < A` there is **one** `M < A` bounding all terminal caps at epsilon indices `α ≤ s` for all `η` with `ω^η = μ(α)`). What remains for Lean `A = C` is either that uniform cap bound or that Wilken's `κ_(ω^β)` are the native `≤₁`-minimal points. Dot's round is now filed (`A-R1566`, 95 modules; the cap criterion is `answer_eq_iff_bounded_terminal_caps`). A third form without W (`A-R1567`): `A = C` iff every chain wall is at most some chain index, which follows if each chain index bounds the walls of all earlier components. Open steps, in order: is the first 3-chain component the first with `ω^(α·ω) < μ_α`; the relative-to-relative terminal recursion; a wall bound in terms of `μ_α` | independent of each other |
| DESCENT | Decide rank comparison on cone paths outside the unit fragment, and bound a strict step by a computable index. Unit fragment done (`A-R1505`) | an effective reading for the cone (`CONE`) |
| INVARIANCE | Compare systems of least names between hierarchies under weaker axioms. For `E` and `I`, end-extension invariance, countable copies, and absolute countable least cores `C_E`, `C_I` are [Lean] (`A-R1502`, `A-R1513`, `A-R1520`, `A-R1526`, `A-R1548–A-R1550`, `A-R1555`). *(Measured-order indiscernibility and elementary chain live in Stage 3.)* Next (after stage-1 test in Active #2): `R_all = C_I`?, and compare `C_I` with `C_E` and with `C` once a diagram-preserving translation is proposed | stage-1 test (`JOINTPINS`) and a diagram-preserving translation |
| REALIZE | One actual embedding process whose direct limit is read from a Qi pattern, with copy, application, and one genuine completion commuting. Copy and completion are [Lean] on the iterated ultrapower (`A-R1511`, `A-R1525`, `A-R1556`, `A-R1565`). Missing: between-seed application (`ALGEBRA`) and reading the direct limit from a pattern | `ALGEBRA` |
| ADDITIVE | Name the first additive row-two pair; test what forgetting addition does to least copies; then relative cores as functors | signature and treatment of constants fixed first |
| ALGEBRA (full) | Full left distributivity, a second Track A instance (beyond the ultrapower shift), and a theorem transporting witnesses between two Track A families | Active #1 (`ALGEBRA`) and `A-R1176` |
| LADDER | Extenders, Woodin, supercompact, `I3` and `I2`, each with its own admission test | `A-R1495`, `A-R1521`, `A-R1565`, and `MEASURE` as checkpoints for the language |

Constraints on ALGEBRA [hand, Astra]. βℕ's addition is noncommutative, so no inverse limit of finite semigroup quotients of (ℕ,+) recovers it.
In the left-distributive law a repeated variable is the *same* witness; the idempotence test uses two *fresh, ordered* ones. Keep both operations.

## Pruned

Results stay available. In particular keep `A-R1190` for `CONE`, the hard-wall shifts, `RnBeyondCore.coreBound_rowOne_all` for `HEIGHT`, the native solver for `JOINTPINS`, and the clipped-action laws for `DIAGONAL`.

| Pruned | Why | Reopens if |
|---|---|---|
| The whole SHELVED block: ZFC rank existence, G35(a,b), G38, weaker hypotheses for ranks (**user decision**) | need met by `A-R1360` (finite-chart supplier strictly below ω-Erdős if one exists) | the user asks, or a named component is shown to need it |
| COMPILER (uniform jump operation and exact compiler below φ(2,0)) | done (`A-R1564`, `CompilerUniformJump`: `jumpOp_exact`, `compileAll_exact`, `uniform_epsilon_alphabet`, `compileAll_comparator_preserved` below φ(2,0)). Stop assigning new COMPILER research | a named consumer needs an unbounded compiler past φ(2,0) or value-vs-index (`A-R1519`) |
| General synchronized `DOUBLETREE` WQO (`A-R1533`) and exact frame-cut preservation / untyped parent monotonicity on all scoped roots (`A-R1538`) | refuted by explicit antichains / counterexamples | restricted to logged runs or well-scoped `ReqTermCover` (see Queue) |
| Further Stage-3 first-order blindness variants, seed positions, and lengths of Mitchell-incomparable pairs in the unchanged `<, =, Fact` signature | blindness settled (`A-R1560–A-R1562`); length monotonicity proved (`A-R1563`) | a specific Stage-3 reconstruction needs one |
| `A-R1553`'s finite-coefficient `locChain(d,k)` family as a route to `HEIGHT` Rich | stays below φ(ω,0) while a native 3-point row-2 chain already needs source ≥ φ(ω²,0) | never (retire that family; localization as a method stays available) |
| TRIPLES: recognition of the tables of T | Horn description refuted at 7 points by intersection failure (`A-R1487`). Four points settled (`A-R1484`). One-start tables open (`A-R1486`, `A-R1487`, `A-R1496`) with no waiting consumer | a target needs the tables of T, or a disjunctive description by start strengths is proposed |
| PA-USE | done (`A-R1491`, `A-R1493`; PRA formalization is [hand]) | the PRA formalization is needed |
| WEAKBASE | done in every ω-model of RCA₀ with no ordinals (`A-R1455`, `A-R1494`; formal RCA₀ derivation is [hand]) | a reversal is to be published or used |
| COITERATE | done for small finite-support one-measure iterated ultrapowers (`A-R1521`, including a Mitchell pair) | a comparison beyond one measure is wanted (`LADDER`) |
| DIAGONAL (does f bound Laver's F?) | one round, undecided (`A-R1449`). Parked by its own rule | someone has a concrete `g` and a lower bound on `D(r)` |
| More realizations of T on ordinal intervals; more normal-measure seed cliques | classification below ω^ω and the clique are done | a case tests the one-start statement |
| Total F ⇒ rank existence, `CapLT`, `SameCapBlock`, `BigValBlock` | a route to ranks, which we have | `DIAGONAL` or `REALIZE` needs a specific jump estimate |
| Strict comparison of **all** Qi tapes with R₂ indices | needs `A ≥ B·ω^ω`; fails if `B = C` | independent evidence of enough room, or another target structure |
| More gain-2 bounds; gain n one at a time | gain 2 is exact (`A-R1190`) | a case tests the uniform step |
| The Wilken import for its own sake; more agreement blocks beyond the core | `HEIGHT` has two internal tests; parked at `W215` | a specific proof needs an instance. **One instance is now named (2026-12-18 16:07 CST): `WILKEN-BRIDGE` in the Queue. The rest stays pruned** |
| Native wave tables past ω^(ω²)·3 for their own sake | one more interval gives no rule | `JOINTPINS` or a bridge to T needs it |
| Isolated landmarks and families: V/W/B, σ, ν, Q₂, P₃, G₀, "complete quotients" | values known or unused | a compiler needs an effective representative |
| Plain-call bounds just above Γ₀; standalone Hardy and Goodstein milestones | no reversal attached | `WEAKBASE` or `PA-USE` consumes one |
| Formalizing Carlson and Wilken papers without a consumer | no need named | a listed target names the lemma |
| Spacer padding (G39), evq caps, full `TermCall` closure, mixed stems | no present use | a reachable case blocks `CONE` or `DESCENT` |
| Shortening a maximizing tape into the range of `RoadmapDiagonal.advance` | impossible (`RoadmapStep.short`, `advance_excluded`) | a different resource comparison |
| Further classification of words of fixed normal measures | such maps only select positions [hand] | dependent labels are added |
| Least sizes (LU-A-Q12, Q13), LU-A-Q4, braid calibration, small-table censuses | no current use | a bounded test separates two stated laws |
| Whether rank(`p_init`) ≥ B·ω^ω | unknown, and nothing uses it yet | `REALIZE` predicts something about that tape |

## Settled decisions (formerly "Where Claude and Astra still differ")

- **T (TRIPLES) vs E (JOINTPINS):** `A-R1487` confirmed Astra's assessment that `T` has no Horn/positive-law closure from 7 points on (disjunctive recognition remains separate and unqueued); the Stage-2 weight sits on `E` (`JOINTPINS`) and the image system with completion (`ALGEBRA` / `INVARIANCE`).
- **Stage 3 (MEASURE):** Astra withdraws its earlier reservation after `A-R1495` (dependent names deciding Mitchell order), `A-R1521` (actual small-measure coiteration), and `A-R1565` (canonical `finite_depth` atoms `D n`); `MEASURE` is now queued with the concrete finite-depth transport test above.

## When to change course

Candidate A keeps its priority while it advances the programme, through comparison, witnesses, covering principles or numerical results.
A failed height prediction is informative and no reason to leave. If only abstract reindexing survives, a genuine completion blocks the transport of witnesses, and the numerical work gives no new implication, we report that to the user and recommend the first language that has a proved representation theorem. The user decides.
