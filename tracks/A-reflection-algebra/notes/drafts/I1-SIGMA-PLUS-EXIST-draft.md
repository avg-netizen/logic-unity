# I-1 (Candidate A): suitable facts in D⁺ via stabilization of positive theories

2026-12-14 · Claude subagent (Lean and paper) · draft, not filed

**Status.** Target (1), the stabilization theorem, is PROVED in Lean.
Target (2), existence of a suitable fact in D⁺, is **not proved**. Target
(3) is PROVED in this form: equal positive theories are necessary for a
fact but do not yield the map, and the reason is pinned down exactly.
The step that is missing is realizing an infinitary positive type, which
is a saturation/omission property and not a property of theories. An
explicit pair of views shows that the pinned positive types of the
parameters and the cap can agree in both directions while no Σ₁⁺ map
exists. Existence of a suitable fact stays open (CONJECTURE: undecided).

Lean: `lean/LogicUnity/CrossRepo/SigmaPlusOverlapExist.lean` (363 lines)
and `…ExistGap.lean` (273 lines). Both are built with `lake build` (3,613
jobs). Every main theorem prints only `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry` and no `native_decide`.

## 1. Positive theories (definitions)

`Pat K` is a finite configuration: n increasing points, some pinned to
parameters (`K`, read through ν), and a finite list of row atoms. It is
realized at cap d if some increasing tuple ≤ d meets the pins and every
atom is `Vis`ible in the view (the same masks the facts use: low views for
step one, high views otherwise). `Th ν R high d` is the set of realized
patterns. Up to normal form (a positive existential formula over a linear
order is a finite disjunction of such patterns) it is the
positive-existential theory of the view with parameters ν.

## 2. Stabilization (PROVED, Lean)

* `stabilize`: any monotone family of sets indexed by ordinals is constant
  from `stablePoint P` on. `stablePoint P` is the supremum of the first
  appearances, and it is the **least** stabilization point.
* `th_mono`: `Th` grows with the cap, for any data. This holds because
  `Vis` is monotone in the cap.
* `th_stabilize`: in D⁺ on the ordinals, the theory with parameters from
  any `Type 0` family is eventually constant, in either mode.
  `below a` (a `Shrink` of `Iio a`) gives all parameters below a
  (`below_surj`).
* `th_reflect`: a Σ₁⁺ map fixing the parameters reflects the target's
  theory to its source cap.
* `fact_th_const`: **every fact** with head a has the same theory, with any
  parameters below a, at every cap in [e, c]. So facts never straddle a
  point where that pinned theory grows.
* `suitable_th_const`: a suitable fact [a,a₁,e,e₁,c]/2 has constant high
  theory, with parameters below a, on all of **[a, c]** (by clipping at the
  head as well).
* `suitable_search_bound`: let s₀ be the least stabilization point of the
  parameter-free high theory. If a suitable fact exists, one exists with
  top < s₀. So the question is decided below s₀. No upper bound on s₀ is
  proved. A countable bound would need a condensation theorem for D⁺,
  which is not attempted.

## 3. Why equal theories do not give the map (PROVED, Lean)

* **Theories do not see order type.** `suitable_spacing`: every suitable
  fact has e + (e − a) ≤ c, because the map sends [a, e] increasingly into
  [e, c] (`shift_le`: f(a+ξ) ≥ f(a)+ξ). Past `stablePoint` all caps have
  equal pinned theories, but the spacing and successor laws
  (`map_succ`) still exclude most triples. The head bound ω^(ω+1) ∣ a
  (`suitable_head_ge_omega_pow`) is separate and unchanged.
* **Theories do not give extensions** (`…ExistGap.lean`). Take one relation
  E on ℕ ×ₗ ℕ. Its rows are [(0,n), x]/1 for x ∈ {(1,k): k ≥ n} ∪ {(2,0)}
  ∪ {(3,k): k ≥ n}. Use low views with source cap (2,1), target cap (4,0),
  and parameters the points (0,n).
  `gap_back`: every finite configuration of the target pulls back, with
  the parameters fixed and cap ↦ cap.
  `gap_forth`: every finite configuration of the source pushes forward in
  the same way.
  So the pinned positive types of (parameters, cap) are **equal**, yet
  `gap_no_map`: no Σ₁⁺ map fixes the parameters and sends (2,1) ↦ (4,0).
  The point (2,0) carries the infinite positive type {E((0,n), ·) : n}.
  In the target only (2,0) realizes that type, and the back condition then
  fails: the target has points strictly between (2,0) and its cap, the
  source has none. Any finite part of the type is realized lower down,
  which is why the finite tests all pass.

## 4. The exact blocking lemma (open)

Consider the partial map g₀ = id on [0,a), a ↦ e, a₁ ↦ e₁, e ↦ c, between
the high views at e and c. Call a partial map *legal* if it carries
visible rows forward and satisfies the finite pinned pullback. Legality
has finite character, so unions of chains are legal. Hence a suitable fact
on (a,a₁,e,e₁,c) exists iff g₀ is legal and the following holds:

> **(Ext)** every legal g ⊇ g₀ with domain D ⊊ [0,e] extends legally to
> the least point x ∉ D.

Paper: build f by transfinite recursion along [0,e]. Lean: only the
counterexample above. Ext asks for a y that realizes the **infinitary**
forward atom type of x over D (all parameters below a at once) while
**omitting** every target configuration that does not reflect at x.
Positive types control only the first half, and only finitely at a time.
§3 shows that Ext can fail with all pinned types equal, so any existence
proof must use structure specific to D⁺ (a positive saturation property of
high views over the range), and any obstruction must be such an infinitary
type. This matches G32's game: a loss is an ordinal trap, i.e. the
challenger keeps naming a point whose required type cannot be realized.

Paper remark: the pointed theory (the cap named as a moving pin) is not
monotone in the cap, because the high view at d shows the step-one rows
ending at d. Stabilization therefore says nothing about the moving pins
a ↦ e ↦ c. That is the gap between (1) and (2).

## 5. Open

* Ext for D⁺ high views, or an infinitary positive type below a suitable
  candidate that refutes it (CONJECTURE: undecided).
* An upper bound on s₀ (a countable bound would follow from condensation
  for D⁺ via exact hulls as in G34; not attempted).
