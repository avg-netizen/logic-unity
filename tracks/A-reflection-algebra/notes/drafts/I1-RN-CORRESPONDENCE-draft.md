# I1-RN-CORRESPONDENCE (draft) — Qi's patterns against Carlson's Rₙ: audit and level-2 test

2026-12-14 · Claude subagent (lane: Qi ↔ Rₙ correspondence), Candidate A. Historical draft;
filed as A-R1004. Scope corrections below follow `../I1-RN-CORRESPONDENCE-AUDIT.md`;
A-R1006 supplies later explicit top-point images. At initial drafting, no
existing file edited. Lean: `lean/LogicUnity/CrossRepo/RnCorrespondenceCap.lean` (new; built
alone, 3,375 jobs; `#print axioms`: propext, Classical.choice, Quot.sound; no sorry, no
native_decide). Grades: PROVED (Lean here or earlier), EXECUTED, CONJECTURE, LITERATURE (read).

## 0. Summary

* Above ε₀, every two-sided result recorded under B5 has **additive R₁ (R₁⁺)** on the
  reflection side. It never has pure R₂. In Lean, pure R₂ (`presents (· ≤ 2) false`) appears
  only in the target `Target_Level2_R2_Bridge`, and that target is met trivially (A-R10).
  So the repo has no correspondence with pure R₂ at all. What it has is a calibration at the
  landmarks ε₀ and φ(2,0) (A-R09).
* **The level-2 test fails at the level of literal rows, for a structural reason.** In R₂,
  ordinals are least-realization values. Least-realization values are monotone under
  coverings (`leastVal_mono`, PROVED). Qi's rank is not monotone under coverings (A-R993,
  PROVED). So no map from literal Qi patterns to R₂ patterns can be functorial for coverings
  and also send ranks to values (`no_covering_functorial_map`, PROVED).
* **Theorem D's root form cannot be carried into pure R₂.** The Σ₁ pair cap
  (`pair_cap`, PROVED) holds in every Rₙ with n ≥ 2. Combined with Wilken's least pair
  (LITERATURE), it rules out "rank γ ↦ root ω^γ, with the root ≤₁ every other point" already
  at rank ε₀+1 (`root_form_obstruction`).
* What survives is a dictionary of *kinds of configuration* at ε₀, φ(2,0), φ(ω,0) and Γ₀
  (CONJECTURE), and one stage-level prediction. The decisive test is the one A-R966 G4 already
  named: compare gain 2 with the Bachmann–Howard ordinal. In R₂ terms the question is whether
  the third BO stage needs a <₂-chain of length 3.
* **Verdict:** there is no clean level-2 Theorem D at present. Cores, WQO, categoricity and
  calibration do not transfer from R₂ to Candidate A.

## 1. Audit

| claim (note) | map | landmarks | grade | where it stops |
|---|---|---|---|---|
| Theorem D, level 1 (A-R03, A-R12, A-R26) | Ordered forest G ↦ Qi pattern `ofUp G` and the pure-R₁ forest pattern above σ. Qi parent ↦ ≤₁, del ↦ remove top point, E(m) ↦ γ[2^m] (block repetition). | All γ < ε₀. Rank γ, root ω^γ, extent σ+P(γ). | PROVED: `bridge_level1`, `bridge_canonical`, `BridgeSemantic.bridge_level1_semantic` (semantic R₁), `raw_theorem_O`, `bridge_level1_raw` (literal rows). | At ε₀. The domain is forests only, not every pattern of rank < ε₀. |
| R₁ calculator (lineages paper 04) | Below ε₀: α ≤₁ β iff α ≤ β ≤ endpoint(α). | Below ε₀. | PROVED upstream (`PureR1`). | ε₀ (ε₀ <₁ ∞ in R₁). |
| Two kinds of configuration, ε₀ and φ(2,0) (A-R09, A-R13) | No map. A unit is paired with a <₂-edge, but only "by kind". | ε₀: root of the least pair ε₀·ω <₂ ε₀·(ω+1). φ(2,0): root of the least point with two <₂-successors. | Qi side PROVED (`rank_range`, Theorem J). R₂ side LITERATURE (Wilken 2021 §3). | The number of units does not track the number of <₂-edges (A-R09). |
| Σ_k ↔ a ≤₁ a·k; Σ_ω ↔ a <₁ b (A-R20–A-R25, A-R42, A-R44) | Roots ↦ multiples of a; the base-critical C row ↦ the arc. | φ(k,0), φ(ω,0). | PROVED on both sides: `bridge_epsilon_zero_exact`, `bridge_mul_exact`, `bridge_principal_exact`. The reflection side is **R₁⁺** (`presents (· ≤ 1) true`). | Shape-for-shape breaks at Γ₀ (A-R28). |
| Γ₀ gadget (A-R28, A-R32, A-R33, A-R46, A-R57–A-R59) | Second arc into the same target ↦ pending copy. | Γ₀. | Qi side PROVED (`raw_rank_gamma0`). R₁⁺ side: oracle EXECUTED; hand proof from Wilken 2006 (LITERATURE + hand); Lean lower half under Wilken reach laws. | The original-presentation upper half is open (A-R59). |
| Λ = ϑ(Ω²·ω) (A-R34, A-R35) | Replace "k copies" by one item on both sides. | Λ. | Qi side PROVED (`u5_raw_range`). R₁⁺ oracle EXECUTED. | Γ₁ has no R₁⁺ pattern with ≤ 6 nodes. |
| Single-arc translation (A-R36, A-R38, A-R40, A-R46) | Top shape τ ↦ transfer rows. Rank φ(−1+τ,0). | Below φ(ω^ω,0) and the gadget family. | Qi side PROVED. Lower half PROVED from `presents` (R₁⁺). Upper half by hand from Wilken 2006 Thm 3.9. | — |
| Nested gadgets ϑ(Ω^(d+2)·τ+Ω·x) (A-R45, A-R47, A-R48) | Markers with pending copies ↦ nested gadgets. | Up to the small Veblen ordinal (SVO). | Qi side PROVED (`raw_gadget_level`). R₁⁺ side by hand from Wilken 2006 Thm 4.16. | A-R50: the four-node R₁⁺ big-Veblen and BHO minima exceed the grammar, so a new row mechanism is needed. |
| Pure R₂ in Lean | none | — | Only `Target_Level2_R2_Bridge` (trivially met). `LevelCore` uses additive `canon (· ≤ 2) true` for another purpose. | — |

The additive-R₁/Veblen calibration record (`...additive-r1-and-veblen-calibration-2026-12-10.md`)
was not found under `logic-lineages/notes`. A bounded `find` over `projects/inverse` returned
nothing. It was not read.

## 2. The R₂ side (LITERATURE: Wilken 2012 Ex. after Thm 7.4 and Lemma 7.5; 2018 intro; 2021 §1, §3)

* R₁ and R₂ agree on ε₀·(ω+1). The least <₂-pair is ε₀·ω <₂ ε₀·(ω+1), and ε₀ is the least
  <₁-predecessor of ε₀·ω.
* If α <₂ β, then α is the supremum of an infinite <₁-chain.
* μ_α = ω^(λ+χ(λ)+k) for α = ϑ(Ω·(λ+k)+η) (Def. 3.6). Examples: μ_ε₀ = ω, μ_φ(2,0) = ω²,
  μ_φ(ω,0) = ω^ω.
* Least points with given configurations:
  * two <₂-successors: φ(2,0)·ω²;
  * α <₂ β <₁ γ: φ(ω,0)·ω^ω;
  * α <₂ β <₁ γ with α <₂ γ: Γ₀²·ω, whose least <₁-predecessor is Γ₀;
  * a <₂-chain of length 3: its least ≤₁-predecessor is BHO;
  * a minimal <₂-chain of n+2 points: its least ≤₁-predecessor is |ID_n|.
* The core is 1^∞ = |Π¹₁-CA₀| (Wilken 2018). The core of R₁⁺ is the same ordinal (2021 intro).

## 3. The level-2 test

A level-2 Theorem D, in the form fixed by A-R12, needs four things: a syntactic class, Qi's
rank on it, an R₂ realization predicate, and an equation "rank = least value". The least
value can be taken at the root or at the top point (the extent). The map should commute with
del (remove the top point) and with E. The tests below are laws, not enumerations.

**T1. Covering functoriality is impossible on literal rows (PROVED).**
`leastVal_mono` holds for any rows whatever: restricting a cover along a pattern covering
gives a cover, so least values can only go up. `no_covering_functorial_map` then shows that no
Φ meets all four of these conditions:

* it sends Qi's `Covers` to pattern coverings;
* it sends the designated point to the designated point;
* every image has a cover;
* rank α goes to `g α`, for one strictly increasing g.

The counterexample used is `covers_not_rank_monotone` (rank 1 covering into rank 0).

The structural reason: an R₂ ordinal *is* a least realization, whereas Qi's rank is a
recursion through E and M. Qi's realizations are covering-monotone, as the docstring of
`PatternCoverings` notes, but the rank is not. A-R999 diagnosed the violations: every one goes
through a row that M or del discards. Rank is covering-monotone only where covering reduces
to prefix (HN) or on forests (Kruskal). Ranks ≥ ε₀ need continuation rows (Theorems E and J),
which takes them outside HN. A normal-form term grammar is therefore one motivated route.
The theorem does not force that route: a restricted raw-row class, different morphisms, or
different marked-point requirements can also avoid its hypotheses.

**T2. The Σ₁ pair cap; the root form dies at ε₀+1.**
`pair_cap` (PROVED): in rows presenting relations 1 and 2, with or without addition, if
a ≤₁ b and a <₂-pair lies below b, then a <₂-pair lies below a. The proof is one Σ₁ sentence,
∃xy (x<y ∧ x ≤₂ y).

Consequences:

* `root_above_pair` (PROVED, with the least pair target T as a hypothesis): if r ≤₁ v and a
  <₂-pair lies below v, then T < r.
* For pure R₂ (by hand, from `pair_cap` and Wilken's least pair): lh(α) ≤ ε₀·(ω+1) for every
  α ≤ ε₀·(ω+1). The R₁ periodicity, in which ε₀ <₁ ∞, breaks.

Theorem D's tree form for rank ε₀+1 needs a root ω^(ε₀+1) = ε₀·ω that is ≤₁ every point.
Those points include the new last root and a <₂-pair (z,w) with z ≠ r. The pair is needed for
two reasons (LITERATURE + hand): a pattern without ≤₂ realizes below ε₀, and ε₀ is not a
<₂-source, so the sub-pattern of value ε₀ must contain such a pair.

`root_form_obstruction` (PROVED from the hypothesis `PairTargetsAbove … (ε₀·(ω+1))`) rules
this out, since ε₀·ω < ε₀·(ω+1).

The extent (forest) form escapes, because forest roots are not ≤₁-related. R₁⁺ has no ≤₂, so
the cap law does not apply there. This explains why B5's R₁⁺ dictionary could keep the root
reaching its copies (a ≤₁ a·k): in pure R₂ the same role falls to <₂, and <₂ caps ≤₁.

**T3. The dictionary of kinds (CONJECTURE).**

| Qi (proved rank) | pure R₂ configuration |
|---|---|
| Σ_k: k roots and a base-critical C row (rank φ(k−1,0)) | root of the least point with k−1 <₂-successors. LITERATURE for k = 2, 3; CONJECTURE for k ≥ 4, from μ_φ(k,0) = ω^k |
| Σ_ω: root with child, root, C row (rank φ(ω,0)) | least ≤₁-predecessor of α <₂ β <₁ γ (LITERATURE) |
| Γ₀: N(0) N(3) N(0) N(0) C(2,6) | Γ₀ <₁ α <₂ β <₁ γ, α <₂ γ (LITERATURE) |
| none known | BHO, from a <₂-chain of length 3 |

Reading of the table:

* "a root" ↦ "a <₂-successor";
* "a child of a root" ↦ "a <₁-successor of a <₂-successor";
* "a pending copy" ↦ "a second <₂-arc into that <₁-successor".

Sizes agree for Σ_k (k+1 rows above the base against k+1 points) and for Σ_ω (4 against 4).
They do not agree for Γ₀ (5 rows against 4 points). No map is defined.

**T4. Stages and the core.**

* BO stage ranks: ω^ω, then SVO (PROVED, `BOCutSeries`, A-R963), then gain 2 > L(1) (PROVED).
* R₂'s natural stages are |ID_n| = ψ₀(Ω_{n+1}) (LITERATURE): ε₀, BHO, |ID₂|, …
* The stages interleave so far: ω^ω < ε₀ < SVO < BHO.
* Exact stage identification fails: SVO is not of the form |ID_n|. This alone proves
  nothing about commutation with E until a target operation and normalization are fixed.
* "Stage n+1 lies in (|ID_{n−1}|, |ID_n|]" is A-R966 G4's candidate (1), which is Qi's value.
  That additional stage alignment predicts gain 2 > BHO (CONJECTURE). The announced
  total value alone does not determine which stage first crosses BHO.
* If instead the supremum were BHO (G4's candidate (2)), the whole of p_BO would sit below the
  value of a 4-point R₂ pattern. The level-1 analogy "p_ep : R₁ core :: p_BO : R₂ core" would
  then fail.
* Under Qi's value, p_BO lies outside every rank-faithful map: 1^∞ is not the least value of
  any finite pattern (LITERATURE). This matches p_ep and ε₀ at level 1.

## 4. Verdict

The stated hypotheses of two level-1-style extensions are obstructed:

* not on literal rows (T1, PROVED);
* not in the root form (T2, PROVED law plus LITERATURE input).

At this draft checkpoint, the extent form on a normal-form grammar was not refuted.
A-R1006 now specifies four images and distinguishes its refuted equational law from its
open order reading. The following were the original proposed tests:

1. Compute the least R₂ realization of the extent-form images of p_ep·N(0) and p_ep·N(3).
   One configuration each, using Wilken 2012 on [ε₀·(ω+1), ε₁).
2. Decide gain 2 against BHO (the gain-2 lane already holds this question).

## 5. Effect on components and lineages problems

* Components 3 (core/isominimality), 5 (WQO: Carlson's WQO), 6 (comparison) and 9
  (categoricity, Carlson 2011): no transfer from R₂ is available.
* Component 8 (calibration): the stage test of T4 is the R₂ form of the open question
  "gain 2 vs BHO".
* I-2: no route through Candidate A to the reach of R₂.
* II-3 and II-4: no route through Qi to the R₂ minimal-cover type or to WQO strength. T1 is
  the reason.
* II-7: without a level-2 map there is nothing to lift to R₃.
* Component 12 is not touched.
