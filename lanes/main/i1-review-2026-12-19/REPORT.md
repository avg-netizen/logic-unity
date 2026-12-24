# Logic Unity and the I-1 programme, 19 December 2026

> **Out of date since 21 December 2026** (B = O = W = C is proved, H is attained outside Mixed). For Mixed read `lanes/main/mixed/EXPOSITION.md`. The text below is unchanged.

Assessment through A-R1622, including local work after Git HEAD `7ab9510`. The [programme](../../../I1-PROGRAMME.md) defines success. The [roadmap](../../../ROADMAP.md) sets priorities. This assessment proposes review points and leaves those priorities unchanged.

## Judgment

**The project has a working non-moving benchmark, a substantial theory of moving patterns, and a genuine one-measure comparison result. No moving level yet meets the programme's full completion test.** Candidate A still merits priority. Its most important test is whether a finite pattern determines enough about actual maps to support comparison and iteration.

The distinction matters even if all three headline ordinal equalities come out as hoped. Write B for the rank of Qi's designated pattern p_BO, O for the Buchholz segment in the repo, C for the pure order-two core bound, and W for Wilken's tower supremum. Then B = O, O = W and W = C would give B = C. But there are valid stable tapes of ranks B·ωⁿ for every finite n. The cone under p_BO realizes precisely the ranks below B. So a successful equality would identify the right **restricted** comparison and rule out squeezing all tapes into that same order while preserving strict rank comparisons. Even on the cone, matching heights leaves the effective translation of names and witnesses to prove. See [A-R1418](../../../tracks/A-reflection-algebra/notes/A-R1418.md).

## What is established

| Part of I-1 | Strongest usable result | Remaining test |
|---|---|---|
| Non-moving benchmark and effective comparison (1, 3, 6, 9) | Pure R₂ has the four benchmark results under the pure presentation hypotheses. Valid codes have pointwise least exact copies and computable comparison. The [compiler](../../../tracks/A-reflection-algebra/notes/A-R1564.md) preserves comparison below φ(2,0). | Identify the global height independently. Extend effective comparison to moving names. The compiler has a cutoff. The pure comparator works on all valid order-two codes. |
| Moving patterns and rank existence (1, 3, 4, 9) | The joint-pin relation E and image system I support countable least core points. The latter handles genuine completion. [Finite charts](../../../tracks/A-reflection-algebra/notes/A-R1360.md) suffice for general rank existence and can be supplied below an ω-Erdős well-order if one exists. | A countable core point gives no algorithm for least copies. Decide closure at the first stage, then determine which ranks actually occur. The separate ZFC rank problem remains shelved. |
| Reconstruction and application (2, 11, 12) | The [standard shift pair](../../../tracks/A-reflection-algebra/notes/A-R1589.md) admits solutions on each finite test but no global increasing solution. [Five gapped shifts](../../../tracks/A-reflection-algebra/notes/A-R1614.md) satisfy six equations and completion tests. | Define application from the input maps and show consistent behavior on overlapping patterns, or obstruct it. Recover one actual direct limit with copy, application and completion respected. |
| Iteration and strength (7, 8, 11) | [Linear coiteration](../../../tracks/A-reflection-algebra/notes/A-R1521.md) terminates for the small one-measure systems studied. [Mitchell rank](../../../tracks/A-reflection-algebra/notes/A-R1610.md) can be read by membership in canonical sets up to the stated order-type bound. | Show what a finite language recovers beyond one measure. Coherent extenders, strategies, higher moving levels and two-sided strength bounds remain research problems. |
| Coverings and proof theory (5, 10) | Restricted covering orders are well-quasi-ordered. [Gentzen descent](../../../tracks/A-reflection-algebra/notes/A-R1493.md) uses the notation system for a consistency implication at ε₀. [Weak-base work](../../../tracks/A-reflection-algebra/notes/A-R1494.md) reaches ω-models. | A rank-faithful covering on the intended moving class and a concrete independence or proof-theoretic application at its strength. The PA result concerns the repo's calculus with semantic literal axioms. Object-language PRA and arbitrary-model RCA₀ proofs are separate. |
| Unification (12) | There is a forward totality implication from Laver F to Qi f and a family of useful witness laws. | A construction producing the four Track A families and transporting a theorem between them. A map assignment satisfying selected identities leaves the operation itself to define. |

One warning about the language of patterns comes from [A-R1487](../../../tracks/A-reflection-algebra/notes/A-R1487.md). On seven points, two realizable triple tables can have an unrealizable intersection. Adding more positive implication laws cannot fix recognition there. This does not exclude a procedure with case splits.

## Highest-value open decisions

**1. Application.** The standard pair fails globally for an order-theoretic reason. The next useful experiment would require a rule on a specified class of movers that chooses the same application on shared input data and transports one genuine completion. A conflicting pair of extensions would also be valuable. Merely adding another hand-selected map to the five does little to test that requirement. This is a proposed test. The roadmap leaves adoption of the next ALGEBRA target to the user.

**2. Stage-one closure.** Let S denote the first closure stage and C with the corresponding subscript the least core point. Under the normal-measure hypothesis the rank suprema satisfy [these bounds](../../../tracks/A-reflection-algebra/notes/A-R1565.md).

- φ(2,0) ≤ R_clean ≤ S_E ≤ C_E
- B·ω^ω ≤ R_all ≤ S_I ≤ C_I

A strict gap at either last inequality immediately rules out the corresponding rank-supremum equality. Equality still requires a separate rank-cofinality argument. For [E](../../../tracks/A-reflection-algebra/notes/A-R1619.md), the successor case must handle a moving source and the limit case must use the special pair (S_E,C_E). For [I](../../../tracks/A-reflection-algebra/notes/A-R1620.md), the reset at a double successor leaves lists with the reset point in their interior. A decision on either side would materially change the programme.

**3. Numerical calibration.** [CONE Up](../../../tracks/A-reflection-algebra/notes/A-R1582.md) is proved. The entire B = O question is now equivalent to the reverse inequality, or to finding for each n ≥ 2 some fundamental tree higher than level n. Level two is the first missing case. [The diagonal example](../../../tracks/A-reflection-algebra/notes/A-R1618.md) explains why branch heights alone cannot do it. A proof at level two needs an invariant that can plausibly survive the next level. A counterexample to one proposed invariant does not refute B = O.

**4. Dot's milestone in context.** [A-R1617](../../../tracks/A-reflection-algebra/notes/A-R1617.md) gives exact agreement of μ, the full ν domain and the actual repaired wall at τ = φ(ω,0,0). It also makes H = BHO equivalent to mutual cofinality of two explicit sequences. The next test is a₁ versus Θ²₀(3). One differing pair would refute pointwise matching there, while the suprema could still agree. Even H = BHO would identify tower level 1, strictly below W. For C = W, [the internal test](../../../lean/LogicUnity/CrossRepo/RoadmapHeight.lean) requires arbitrarily long finite row-two chains below W, and for every x < W a y strictly between x and W that x cannot reach in row one. Even the [conditional all-level theorem](../../../lean/LogicUnity/CrossRepo/HeightAllLevelTowerBridge.lean#L455) leaves a chain-height condition. W = O is a separate comparison.

**5. WALLS3.** The [first-crossing theorem](../../../tracks/A-reflection-algebra/notes/A-R1622.md) puts the same greatest proper predecessor immediately below the endpoint in rows one and two. The endpoint can lie below the least bad wall, and sources at or below the fixed parameter can still cross it. This is a useful obstruction in the higher non-moving hierarchy. It has no demonstrated prerequisite role for the three main targets. Keep it parked absent a way to exploit that restriction.

## How much work remains

These are planning allowances for **one focused research line**, including Lean checks and review. A day means a sustained day of work on that line at the recent project pace. These estimates buy attempts and decisions about which approaches to retain. There is no measured success rate from which to forecast when an open theorem will fall.

| Next decision | Effort before a review | Evidence worth continuing for |
|---|---:|---|
| Application, if selected | 2–5 days | An input-dependent construction with a compatibility proof, or two incompatible extensions under the proposed rule |
| JOINTPINS and ImageCore | 3–7 days | Close a successor or limit case, or give a finite demand forcing a gap |
| CONE Down | 3–7 days | A join that controls the diagonal and reaches level two, or a sharp failure of that route |
| Wilken comparison | 3–7 days | Place the second pair or derive a comparison uniform in the landmark index |

Together these budgets are **11–26 focused days**. With independent parallel work, allow roughly **one to two calendar weeks** to review the four outcomes together. With one line at a time, allow **roughly two to five working weeks**. A review can end with a well-supported negative result. These estimates assume a similar toolchain and review capacity, and exclude unsolicited work on parked targets.

The estimates are judgment calls. The application test gets the shortest window because the question is which compatibility law to require. The other three each have a precise unmet proof obligation and several failed approaches. The first review should cover one proposed general argument and a test of where it breaks on each line.

The scale of the uncertainty is visible in the history. Between the end of Dec 17 (26896c6) and this snapshot the CrossRepo directory grew from 2,071 to 2,612 Lean files. In that interval CONE Up closed, the one-measure results advanced and the standard application attempt was decided. The lower bound, both stage-one decisions and global heights all survived. Counting files would give a misleading completion rate.

- **Next substantive milestone.** Budget several weeks for a serious attempt on one major equality or one coherent fragment of application, conditional on a promising result in the first review. Without such a result, reconsider the method before extending the budget.
- **First complete moving level.** Plan in months even on a favorable path. Least-copy recognition, effective comparison, reconstruction, iteration, two-sided calibration and a proof use have to work for the same class. Present successes are distributed across different classes.
- **Full programme.** Treat this as a multi-year research agenda with no defensible completion date. The higher hierarchy and algebraic unification still need new constructions. A single percentage would depend mostly on arbitrary weights assigned to those unknowns.

## Scope and verification

Tracks [B](../../../tracks/B-finite-reflection/notes/B-R02.md) and [C](../../../README.md#L219) are parked on their cited lines. [D](../../../tracks/D-equational-reflection/notes/D-R04.md) met its stopping condition. The current assessment concerns Track A.

[Check.lean](Check.lean) imports representative modules together and prints the transitive axioms of 40 selected declarations. From the populated project lean directory run `lake env lean -j2 ../lanes/main/i1-review-2026-12-19/Check.lean`. All 40 returned only propext, Classical.choice and Quot.sound on the local build. This is a sample against compiled dependencies. Lake reports local edits in dependency checkouts. It does not check every memo or reproduce a clean build. The December 19 integration, including the two local WALLS3 modules, is still outside the cited Git commit.

## Numerical estimates from the assessment

These are subjective estimates of conceptual coverage as of A-R1622. They are not success probabilities or fractions of a known workload. The overall judgment weights the remaining reconstruction, iteration and higher-cardinal problems heavily.

| Scope | Coverage |
|---|---:|
| General I-1 | 20–30% |
| Candidate A and its connection to pure order two | 45–60% |
| Pure order-two benchmark including calibration | 85–95% |
| Rank existence under the accepted hypotheses | 85–95% |
| Candidate A ordinal calibration | 50–65% |
| Core and isominimality | 40–55% |
| Computable comparison and notations | 40–55% |
| Categoricity and invariance | 35–50% |
| Iteration and coiteration | 25–35% |
| Coverings, WQO and incompleteness | 25–35% |
| Proof-theoretic applications | 25–35% |
| Reconstruction of moving embeddings | 10–20% |
| Functorial reflection algebra | 10–20% |
| Higher large-cardinal hierarchy | 5–10% |

On favorable paths I estimated 1–4 weeks for a coherent application fragment or a decision on the second Wilken landmark, 2–6 weeks for each first-stage closure question, 1–3 weeks for CONE level two and 3–8 more weeks for general Down. The H versus BHO comparison might take 3–8 weeks after progress on the landmarks. C versus W and W versus O each warrant a separate 1–3 month allowance. WALLS3 has no reliable estimate.

I allowed 1–3 months for a substantial restricted Candidate A to Carlson correspondence, 2–6 months for a coherent restricted moving calculus, and 6–18 months for a first complete moving level. These optimistic scenarios overlap. The proposed effort split was 30% application and reconstruction, 25% JOINTPINS and ImageCore, 20% CONE, 20% Wilken comparison and HEIGHT, and 5% independent review. These are recommendations only.
