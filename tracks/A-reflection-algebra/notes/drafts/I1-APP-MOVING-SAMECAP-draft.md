# Draft: the same-cap branch of the moving obstruction (branch ii)

2026-12-15 · Claude subagent (Lean), Component 4 / Candidate A. Lean:
`lean/LogicUnity/CrossRepo/AppMovingSameCapNumeric.lean`, `AppMovingSameCapSubsumes.lean`,
`AppMovingSameCapLow.lean`. Built with `lake build` on those three modules only. Every
printed declaration uses only `propext`, `Classical.choice` and `Quot.sound`. There is no
`sorry`, no `native_decide` and no `decide`. No existing file was edited.

## Outcome in one paragraph

Branch (ii) is **not** proved well-founded, and no counterexample was found. What follows
is (1) an exact numeric reformulation of `SameCapLess` on each rail as one relation on
finite Laver-table data, with no word or quotient left in it. (2) Branch (i) is not
independent of branch (ii): transported-cap descent on rail r embeds into same-cap descent
on rail r+1 (a cap top s becomes the dyadic reverse depth 2^s). So **same-cap
well-foundedness on every rail alone implies raw rank existence**, and under total F the
single numeric statement `SameCapBlock` is all that is missing. (3) There is a fixed
region where every state is accessible, and any infinite same-cap descent avoids it at
every index. The blocking lemma is `SameCapBlock (leveled_of_F h)`, stated as a Lean `def`
below.

## 1. Depth transport is one explicit Laver-table map  [PROVED]

`tr H n` is the literal word `read (transition … n)`. `topMap H n k = action H (tr H n) k`.
`depthMap H n k d = 2^(topMap H n k) − observer H (tr H n) k (2^k − d)`.

* `depth_next`: for every state S, `depth S.next.localCap = depthMap H S.stage S.localCap.top (depth S.localCap)`.
  The reverse depth after a promotion depends only on (stage, top, depth), not on the word.
* `depthMap_lt`: strictly increasing on depths below 2^k. `le_depthMap`: **transport never
  lowers a depth** (d ≤ depthMap d).
* `depthMap_fix`: for top ≥ pivot, depths below 2^pivot are fixed. `below_pivot_fix`: for top below
  pivot, both the top and the depth are fixed.
* `topIter`/`depthIter` iterate these along stages. `future_top_depth` identifies them with
  `S.future e`.

## 2. Exact numeric reformulation  [PROVED]

`NumLess H x y := ∃ e, x.1 = y.1+e ∧ x.2.1 = topIter H y.1 y.2.1 e ∧ x.2.2 < depthIter H y.1 y.2.1 y.2.2 e`
on keys (stage, top, depth). `Admissible H r x := top ≤ railCap H r stage ∧ 0 < depth < 2^top`.

* `sameCapLess_iff`: `SameCapLess X Y ↔ NumLess H (key X) (key Y)`.
* `ofKey`/`key_ofKey`: every admissible key is the key of an actual state. The word is the literal
  shift word `shiftWord (2^k − d − 1)`.
* `sameCap_wf_iff H r`: WF of `SameCapLess` on `{S // Under r S}` **iff** WF of `NumLess` on
  admissible rail-r keys. Both directions are proved, so this reformulation neither weakens nor
  strengthens the target.

## 3. Branch (i) reduces to branch (ii)  [PROVED]

* `dyadic_depthMap`/`dyadic_depthIter`: a dyadic depth 2^s (s below the top) transports to
  2^(topMap s), exactly as a cap top s does. This comes from Dot's `canonical_binary_depth_transport`.
* `rail_topIter`: the rail cap transports along its rail.
* `dyadicCopy r X`: the state at X's stage, with top `railCap H (r+1) stage` and depth `2^(X.top)`.
  `capLT_to_sameCap`: `CapLT X Y → SameCapLess (dyadicCopy X) (dyadicCopy Y)`.
* `capLT_wf_of_sameCap r`: same-cap WF on rail r+1 implies `CapLT` WF on rail r.
* `general_rank_of_sameCap`: (∀ r, same-cap WF on rail r) → ∀ P, Valid P → Ranked P.
* `SameCapBlock H := ∀ r, WellFounded (NumLess H on Admissible H r)`.
  `general_rank_of_block`, and `general_rank_of_F_and_block h : SameCapBlock (leveled_of_F h) → ∀ P, Valid P → Ranked P`.

Consequence for the lanes: any proof of branch (ii) on all rails also settles branch (i).
A refutation of branch (i) on rail r refutes branch (ii) on rail r+1. The branch-(i) lane
(`AppMovingCapWF*`) is therefore working on a special case of this one: the dyadic depths.

## 4. The fixed region  [PROVED]

`Fixed H (n,k,d) := k < pivot H n ∨ d < 2^(pivot H n)`.

* `fixed_iter`: on fixed keys every transport keeps the depth, and the key stays fixed.
* `acc_of_fixed`: every state with a fixed key is `Acc SameCapLess`.
* `chain_outside_fixed`: in any infinite `SameCapLess` descent, **every** element satisfies
  pivot < top and 2^pivot ≤ depth.

Together with `any_bad_chain_uses_unbounded_stages`, this shows why the "common bounded
observer" route in the lane brief cannot work as stated. A same-cap descent with bounded
stages is a strict descent in ℕ. So a real obstruction uses unbounded stages, with tops
moving above every fixed level, and `AppMovingObserverBarrier.no_eventual_observer` already
rules out one fixed observer for such tails. The cap is a common observation only at a
single stage. `AppDyadicCritical.active_at_cap` gives exactly that and no more.

## 5. What is open, precisely  [CONJECTURE]

**Blocking lemma** (Lean `def`, in `AppMovingSameCapSubsumes`):

```lean
def SameCapBlock (H : Leveled) : Prop :=
  ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // Admissible H r x}) => NumLess H x.val y.val)
```

For each top orbit, the question is whether the direct limit of the finite chains
[1, 2^(T_n)) under the strictly increasing, inflationary maps `depthMap` is well-ordered.
Known structure: depths below 2^pivot stabilize (one ω). Dot's band [b, 3b/2) shifts rigidly
(a second ω, `band_accessible`). Finite shoulders 2^s + e with 2e < 2^pivot shift rigidly
(`observer_finite_shoulder`). The dyadic depths copy the whole transported-cap order (§3).
Above these, binary substitution fails (Dot's `no_affine_observer_at_next_rail`: the
deepest depth 15 at top 4 goes to ≥ 116). Direct numerics stop at stage 0: κ₄ ≥ 13. EXECUTED: a C table check
shows `u₄` is still at the top of A₁₃. At top 3,
stage 0 (κ₂ = 2 → level 5), the depth map equals binary substitution on all 7 depths
(EXECUTED in Python). This is too small to discriminate.

Two remarks for the next round.
(a) `SameCapBlock` quantifies over **all** admissible keys, but raw rank existence only needs
realized descendants. `raw_accessibility` uses only `lift_raw` targets, which carry `Realized`
witnesses. A realized-domain version of the dichotomy is a weaker target, not yet stated.
(b) By `transition_iterates` together with left distributivity, the e-step promotion from stage n
is the e-fold application of the single word `t_n`. I checked this by hand, not in Lean:
t_{n+1}·(t_n·x) = (t_n·t_n)·(t_n·x) = t_n·(t_n·x), and similarly for actions by `act_app`.
So each comparison in `NumLess` iterates one fixed Laver-table map from the larger element's
stage. That is the finite shadow of iterating one embedding, as in Andreatta–Dimonte §3. It
is an analogy only.
