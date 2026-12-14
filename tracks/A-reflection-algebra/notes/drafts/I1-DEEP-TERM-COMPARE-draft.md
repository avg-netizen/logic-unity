# I-1 component 6 (draft): computable comparison on the DeepItems grammar, ε-fragment

2026-12-14 · Claude subagent, component 6 lane (comparison, computable order, notations) ·
Candidate A only. Target: "remaining" item 1 of `I1-LOWER-BOUNDS-draft.md` §8.

Lean, new files only (not yet in `Imports.lean`, because this lane edits no existing file):

* `lean/LogicUnity/CrossRepo/DeepTermCompare.lean` (384 lines): fragment, normal form, comparison, correctness.
* `lean/LogicUnity/CrossRepo/DeepTermCompareCofinal.lean` (327 lines): R1–R3 of the lower-bounds template, transfer, WO below ζ₀.
* `lean/LogicUnity/CrossRepo/DeepTermCompareExample.lean` (115 lines): the ζ₀ bound and `#eval` checks.

Check: `lake build LogicUnity.CrossRepo.DeepTermCompareExample` (3,385 jobs; it also built the
previously unbuilt `EffectiveFiniteVeblen` chain, 10 modules, unchanged). No `sorry`, no
`native_decide`. Every `#print axioms` is at most `propext`, `Classical.choice`, `Quot.sound`.
No warnings in the new files.

Grades: PROVED (kernel-checked here), EXECUTED (`#eval` output), CONJECTURE.

## 0. Summary

| # | Statement | Grade |
|---|---|---|
| 1 | Computable `nf : Term z → Code` into `EffectiveFiniteVeblen.Code` and `cmp : Term z → Term z → Ordering`. On the fragment `InF`, `nf t` is a valid code with value `t.eval.val` (`nf_spec`), and `cmp t u = compare t.eval.val u.eval.val` (`cmp_spec`). `cmp?` returns `none` outside the fragment | PROVED |
| 2 | For fragment roots, `cmp` decides how the exact ranks of the literal patterns `t.rows`, `u.rows` compare (`cmp_rank`) | PROVED |
| 3 | Fragment values are below ζ₀ = φ(2,0) (`val_lt_zeta`). The tower `tw n` lies in the fragment, with values 0, ε₀, ε_{ε₀}, … (`v_eps`). Every valid code whose atoms all have level 0 lies below a tower value (`lt_tower`) | PROVED |
| 4 | Notation-level cofinality (R3): every valid code below `nf x` is dominated by `nf y` for a fragment root `y` that `x.rows` reaches by a nonempty chain of literal `rawStep` calls (`cofinal`) | PROVED |
| 5 | Transfer: `Acc (StepR rawStep) x.rows → Acc CodeLT (nf x)` (`acc_code_of_acc_rows`). Hence (∀ n, tower pattern ranked) → the executable order is well-founded on the ε-notation below ζ₀ (`wo_L0_of_tower_ranked`). This is the ζ₀ analogue of the forest/ε₀ result | PROVED |
| 6 | Concrete comparisons: ε₁ < ε_ω, ε₀·2 < ε₁, ε_{ε_{ε₀}} > ε_{ε₀}, root(tw 2) > root(εω), `cmp? omega _ = none` | EXECUTED |
| 7 | Extension to forests with marker bodies `nil` (finite `Delta` levels, values below φ(ω,0)), via a threshold form of the closed formula (§4) | CONJECTURE (paper sketch) |
| 8 | Goal 2, the first BO stage: a computable notation of type S with notation-level cofinality, and hence H (RCA₀ ⊢ Ranked(SVO stage) ↔ WO(ϑΩ^ω)) | not reached; still CONJECTURE (§5) |

## 1. The fragment and its normal form

`InF` (a `Bool`) admits `nil`, `node` and `unit`. Every forest is built from `nil` and
`node` only: no marker `mark`, no copy head `copy`, no foreign block `omega`, no pair
`om`/`kf`. Items nest freely inside kids and under units.

The value of a fragment term is computed from two facts. Both are PROVED.

* **Forest operator** (`nf_spec`, third clause). A node-only forest of value `c` has
  operator `Hier (action 0) c`, by `Hier_add`.
* **Closed form** (`hstep_spec`). Let ι(x) be the index of the least ε-number above x
  (`iota`, `iota_spec`). Then `Hier (action 0) c x` is
  * `x + ω^x` if c = 0,
  * `ε_{ι(x)}` if c = 1,
  * `ε_{ι(x)+ω^{c'}}` if c = 1 + c' with c' ≥ 1.

  The proof uses the calibration `calibrates 0` (`Hier (action 0) 1` is the next ε-number),
  `Hier_add`, `Hier_absorb` and `ladder_level1`.

`iota` is a structural recursion on codes:

* ι(0) = 0;
* ι(ω^e·n + r) = ι(e);
* ι(ε_i) = i + 1;
* ι(A) = A + 1 for an atom A of level ≥ 1.

The node clause holds because the ε-numbers above ω^e·n + r (with r < ω^e) are exactly those
above e (`above_node`). `epsAt` normalizes ε_A = A for higher atoms, so outputs stay in the
`Good` normal form of `EffectiveFiniteVeblen`. That form gives a unique code per ordinal, and
its `less` is proved correct (`semantic_lt_and_eq`).

The comparison is `cmpCode (nf t) (nf u)`, which calls `less` and then syntactic equality.

## 2. The template of A-R992 §2 on the fragment

* **R1.** The notation is `Code` with `CodeLT a b := a.Good ∧ b.Good ∧ less a b`. Both
  `less` and `valid` (validity) are executable.
* **R2.** The map is `nf`, which is computable.
* **R3.** Cofinality is `cofinal`. It does a case split by `Term.classify`:
  * a leaf `node i nil` makes one successor call to `i.rows`;
  * a move is a positive number of M calls (`Move.raw`), and the value is unchanged;
  * a limit is a chain of M calls followed by `E` (`Lim.raw`). The index `m` is taken from
    the convergence `Lim.converges`.

  Two closure lemmas keep every step inside the fragment: `move_inF` and `lim_inF`.

One difference from `RankLowerBounds.acc_notation_of_acc_calls`: cofinality here is along
`TransGen (StepR rawStep)`, not a single step. This is because moves and limits expose
their targets only after several M calls, and the intermediate patterns are not term rows.
`acc_code_of_acc_rows` passes through `Acc.transGen`.

**Reading over RCA₀ (paper, sketch).** All objects are p.r.: `nf`, `less`, `valid`, the
literal rows `Term.rows`, and the chains. `cofinal` is Π⁰₂ as stated, because of the ∃ m.
Searching m = 0, 1, … with the executable `less` finds the index. A p.r. bound on m is
**not formalized**, as in the forest case. With a bound, (∀ n Ranked((root (tw n)).rows)) →
WO(ε-notation below ζ₀) is the RCA₀ statement. The converse direction (descent along every
call, including the intermediate M-step patterns) is **not** done, so this is one-sided. The
caveat of `RankLowerBounds` applies: `less` is proved correct through ordinal values, and the
content is the route.

## 3. What is computable, and why (goal 3)

* **Computable and proved:** the ε-fragment above. It is exact, and its values lie below ζ₀.
* **Computable in principle; blocked by bookkeeping, not by notation:** forests with
  markers whose body is `nil` (§4). The values stay below φ(ω,0), inside `Code`.
* **Blocked by the notation:**
  * A marker body of positive value `c` gives `it Delta (ω^c)`, i.e. `DD (ω^c)`. That is
    Veblen at transfinite level 1+ω^c. `Code` has only the finite levels φ_{n+1}.
    `EffectivePolynomialVeblen` has levels ≤ ω^ω only.
  * Copy heads (`cp`, `B d`, `deepStem`) lead to the depth hierarchy `E`/`D`/`supE`. That
    means finitary Veblen at depth < ω (the S stage), then transfinite depth (towards L(1)).
  * No computable notation with a proved comparison exists in the repo for these. Mathlib's
    `invVeblen₁/₂` is a noncomputable predicative normal form only.
* **Noncomputable as written:** `Term.eval` uses `⨆` and `sInf`. `nextCommon` (the limit
  depths) is an `sInf` over closed points. Comparing ranks of literal patterns directly
  (`HasRankRaw`) has no decision procedure without a normal form. Every decidable result here
  goes through the normal form.
* **What makes the comparison decidable:** for each calibration level a one needs
  * ι_a(x), the index of the least φ_{a+1}-fixed point above x;
  * the closed form `Hier g c x = φ_{a+1}(ι_a(x) + ω^{c'})` for g calibrating φ_a.

  This is a one-level descriptive normal form. Iterating ι over the depth hierarchy (one ι
  per depth, with thresholds) is the natural candidate for a Wilken-style tracking-chain
  normal form of the whole grammar. CONJECTURE: the order of `Term.eval.val` on all `Roots`
  is computable. No counter-indication was found, but no proof either.

## 4. Next layer: markers with `nil` body (CONJECTURE, paper sketch)

* `mark l nil` has operator `Delta (l.op)`. For a node-only `l` of value `c`, this is
  `t ↦ Hier (action 0) (c + ω^t) t`. So `unit x (mark l nil)` already has a computable
  value: `hstep (plus c (ω^x)) x`. This step is easy and was not formalized.
* After a further node, the operator is `Hier G C` with `G = Delta (Hier (action 0) c)`.
  * G is **not** calibrated below c: for small t, `G t` can exceed the next φ₂-number above t.
  * Above c, G agrees with `Delta (action 0)`, because c + ω^t = ω^t when t is an ε-number > c.
* Sketch: `Hier G 1 y` is the least φ₂-number above max(y, c). With ι₂ for φ₂, the closed form
  becomes `φ₂(ι₂(max(y,c)) + ω^{C'})`.
* Iterating gives a symbolic operator (level a, threshold τ, index c), with:
  * `node` adding to c;
  * `Delta` raising a by one, replacing τ by max(τ, c) and resetting c.
* All values stay in `Code` (finite levels). Formalizing it needs the analogues of
  `calibrates`/`ladder_level1` for φ_{a+1} with thresholds. An estimated 500+ lines.

## 5. Goal 2 (first BO stage, rank S): not reached

* The SVO stage enters the DeepItems grammar through the foreign atom `.omega`. Its
  fundamental sequence (`Lim.omega`) is `unit nil (mark nil (bare 2^m))`, with value
  `B (2^m) (action 0) 0` (`ofOld_approx_val`). `bare d` is a chain of d copy heads, with stem
  `B d`.
* The literal call tree of `Floor.bare 2` reaches the rank S through `first_pair_exact`
  (AstraA3 `paired`/foreign moves), not through DeepItems rows.
* Notation-level cofinality for that stage therefore needs three things:
  * (a) a computable finitary-Veblen notation with a proved comparison, which nothing in the
    repo provides;
  * (b) the threshold closed forms of §4 lifted to stems `B d` (the copy-head layer, depth < ω);
  * (c) a map ρ on the intermediate patterns of `paired`/foreign moves, or a TransGen
    template as in §2, together with index bounds.
* With (a)–(c), `acc_code_of_acc_rows` generalizes verbatim and gives the lower half of H.
  H itself stays a CONJECTURE.
* What this lane supplies for it:
  * the proof pattern, PROVED at ζ₀: normal form, then closure under term steps, then
    cofinality along literal chains, then the Acc transfer;
  * the identification of the missing piece as the notation plus the threshold calibration,
    not the call-tree side.

## 6. Effect on I1-PROGRAMME

* **Component 6.** Add: a computable comparator on a DeepItems fragment matching
  `Term.eval` (values below ζ₀), with a Lean proof. Also add rank comparison of the
  corresponding literal patterns (`cmp_rank`).
* **Component 8.** The exact-route lower bound moves from ε₀ (forests) to ζ₀ (ε-fragment),
  still one-sided and without the index bound. Nothing new above ζ₀. ATR₀/SVO/L(1) remain at
  the Π¹₁-ordinal level of A-R992.
* **No overlap with the other lanes.** `DeepRequests*` is untouched, and the strip comparison
  is not redone.
