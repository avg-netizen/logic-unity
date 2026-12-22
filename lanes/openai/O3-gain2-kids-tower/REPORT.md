# Round O3 — Kids action and the K′ power bound

[Lean] New source files (namespace `LogicUnity.CrossRepo.` followed by the basename):
- `lean/LogicUnity/CrossRepo/O3Gain2KidsAction.lean` imports `LogicUnity.CrossRepo.O2Gain2Simulation`.
- `lean/LogicUnity/CrossRepo/O3Gain2Bound.lean` imports `LogicUnity.CrossRepo.O3Gain2KidsAction`.
- Report: `lanes/openai/O3-gain2-kids-tower/REPORT.md`. No changes to existing modules or git state.

[Lean] With `N = ⨆ m, nestValue m`, the result is `D ω f0 0 ≤ N < N * ω^(ω^2) < N * ω^(ω^N) = N*N < N^(ω^ω) ≤ r KPRoot ≤ gain 2`. The double exponential on N collapses by `N_eps`. The two-group bound alone strictly beats A-R1093. The power bound uses *every* child index, not an extrapolation from examples.

## Kids law

[Lean] Main statements in `O3Gain2KidsAction` (`O := Ordinal.{0}`, `Kids := Term .kids`, `box k := .node .nil k`, `slot k a := box (.node k a)`, `stack k a n := Term.rep (fun j => .node j a) n k`):

```lean
theorem peel {k a} (g : Good (slot k a)) : TransGen Step0 (slot k a) (box k)
theorem stack_bound {t : Roots} {a : Items} {x : O}
    (act : ∀ k, TransGen Step0 t (slot k a) → Good (slot k a) → r (box k) * x ≤ r (slot k a))
    (k : Kids) (n : ℕ) (d : TransGen Step0 t (box (stack k a n)))
    (g : Good (box (stack k a n))) : r (box k) * x ^ n ≤ r (box (stack k a n))
theorem leaf_action {k a} {x : O} (hx : 1 < x) (g : Good (slot k (.node a .nil)))
    (act : ∀ l, TransGen Step0 (slot k (.node a .nil)) (slot l a) → Good (slot l a) →
      r (box l) * x ≤ r (slot l a)) : r (box k) * x ^ ω ≤ r (slot k (.node a .nil))
structure Factor (V : Items → O) : Prop where
  large : ∀ i, i.Ok Top 0 → 1 < V i
  nil : V .nil ≤ ω
  leaf : ∀ i, i.Ok Top 0 → V (.node i .nil) ≤ V i ^ ω
  move : ∀ i j, i.Ok Top 0 → Term.Move [] none i j → V i ≤ V j
  lim : ∀ i f, i.Ok Top 0 → Term.Lim i f → V i ≤ ⨆ m, V (f (m+1))
theorem kids_action {V : Items → O} (law : Factor V) {k a i} (g : Good (slot k a))
    (rel : Sim 0 true a i) (ok : i.Ok Top 0) : r (box k) * V i ≤ r (slot k a)
noncomputable def weight (i : Items) : O := ω ^ (ω ^ (evq i []).val 0)
theorem weight_factor : Factor weight
theorem evq_action {k a i} (g : Good (slot k a)) (rel : Sim 0 true a i) (ok : i.Ok Top 0) :
    r (.node .nil k) * ω ^ (ω ^ (evq i []).val 0) ≤ r (.node .nil (.node k a))
```

[Lean] The induction is on accessible raw calls using O1 `down_below`. The prefix is fixed during O2 `move`/`lim`, but quantified in the induction hypothesis so it can change at a leaf. `peel` supplies strict descent to all shorter prefixes of a dyadic stack, using index zero. The empty item uses `repeat_bound`. `Factor` is an item-specific interface on the whole factor, not an assertion about arbitrary root `SubLawful` valuations without item laws.

## Bound and calibration

[Lean] Main statements in `O3Gain2Bound`, with local notations `T := nextType (Λ 1) 0`, `L := Λ 2 0`:

```lean
noncomputable def N : O := ⨆ m, nestValue m
theorem sandwich (m : ℕ) : ∃ K, 1 ≤ K ∧ nestValue m < W K ∧ W K ≤ N
theorem N_eps : ω ^ N = N
theorem nest_action (n : ℕ) {k : Kids} (g : Good (slot k (iterLx (n+1)))) :
    r (box k) * N ≤ r (slot k (iterLx (n+1)))
theorem iter_action (n : ℕ) {k : Kids} (g : Good (slot k (iterLx (n+1)))) :
    r (box k) * N ^ (ω ^ n) ≤ r (slot k (iterLx (n+1)))
theorem group_power (n m : ℕ) (g : Good (groupRoot (n+1) m)) :
    (N ^ (ω ^ n)) ^ m ≤ r (groupRoot (n+1) m)
theorem child_power (n : ℕ) (g : Good (child (n+1))) : N ^ (ω ^ n) ≤ r (child (n+1))
theorem parent_power : N ^ (ω ^ ω) ≤ r KPRoot
theorem child_good (n : ℕ) : Good (child n)
theorem group_good (n m : ℕ) : Good (groupRoot n m)
theorem groups (n m : ℕ) : (N ^ (ω ^ n)) ^ m ≤ r (groupRoot (n+1) m)
theorem children (n : ℕ) : N ^ (ω ^ n) ≤ r (child (n+1))
theorem two_groups : N * ω ^ (ω ^ N) ≤ r (groupRoot 1 2)
theorem product_lt_two : N * ω ^ (ω ^ 2) < N * ω ^ (ω ^ N)
theorem two_lt_power : N * ω ^ (ω ^ N) < N ^ (ω ^ ω)
theorem tower : HasRankRaw KPRoot.rows (r KPRoot) ∧
    DepthHierarchy.D ω f0 0 ≤ N ∧ N < N * ω ^ (ω ^ 2) ∧
    N * ω ^ (ω ^ 2) < N * ω ^ (ω ^ N) ∧ N * ω ^ (ω ^ N) < N ^ (ω ^ ω) ∧
    N ^ (ω ^ ω) ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2
theorem power_lt_eps {x e : O} (he : ω ^ e = e) (h : x < e) : x ^ (ω ^ ω) < e
theorem cut {e : O} (he : ω ^ e = e) :
    (N ^ (ω ^ ω) < e ↔ N < e) ∧ (e < N ^ (ω ^ ω) ↔ e ≤ N)
theorem position :
    DepthHierarchy.D ω f0 0 ^ (ω ^ ω) < T ∧ T ≤ L ∧
    DepthHierarchy.D ω f0 0 ^ (ω ^ ω) ≤ N ^ (ω ^ ω) ∧
    (N ^ (ω ^ ω) < T ↔ N < T) ∧ (T < N ^ (ω ^ ω) ↔ T ≤ N) ∧
    (N ^ (ω ^ ω) < L ↔ N < L) ∧ (L < N ^ (ω ^ ω) ↔ L ≤ N)
def Invariant (b : O) : Prop := 0 < b ∧ ∀ K x, x < b → Z K kfop x < b
theorem N_invariant : Invariant N
theorem N_least : IsLeast {b | Invariant b} N
theorem invariant_cut {e : O} (he : ω ^ e = e) :
    N ^ (ω ^ ω) < e ↔ ∃ b < e, Invariant b
theorem next_cut : N ^ (ω ^ ω) < T ↔ ∃ b < T, Invariant b
```

[Lean] `nest_action` simulates the last unit by `.unit (iterLx n) (Nx 0 m)` for arbitrary m. O2 `expose` inside the actual slot supplies scoping without any standalone rankedness premise. `nestValue_le_evq_retainedNest` bounds each simulated reading below; left multiplication preserves their supremum. Each further Lx can reduce to a leaf with the previous item, so `leaf_action` raises the factor to the ω power. `KP_lim` and dyadic cofinality then give `parent_power`.

[Lean] `nest_lt_W` and `W_le_N` sandwich each finite reading by a closure point. `N_invariant` takes j large enough to dominate both K and the chosen finite reading, and uses monotonicity inside `W j = ⨆ n, (Z j kfop)^[n] 0`. Conversely every positive common invariant bounds each such orbit. This gives an exact ordinal-only criterion for the remaining comparison.

[open] **Partial on the requested absolute position.** Neither direction of `N < T` versus `T ≤ N` was settled, likewise for L. Equality of the *power bound* to either benchmark is excluded by the cut equivalences. The power cannot cross an epsilon cut from strictly below. `Domega_lt_nextType` only supplies the strict upper comparison for the D-based power, not the N-based one. No upper bound on `r KPRoot` by T or L, or exactness for gain 2, is claimed. Development issues resolved: ambiguous `Below`, item `LimLe` being a conjunction, and ordinal right-distribution rather than commutative arithmetic.

## Receipts

[Lean] Final joint `check_lean` in the order listed at top, `build_olean: true`, `timeout_sec: 240`, `all_ok: true`. KidsAction `ok: true`, `exit_code: 0`, `elapsed_sec: 2.45`, `integrity_hits: []`; Bound `ok: true`, `exit_code: 0`, `elapsed_sec: 2.76`, `integrity_hits: []`. `#print axioms` output:

```text
'LogicUnity.CrossRepo.O3Gain2KidsAction.peel' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2KidsAction.stack_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2KidsAction.leaf_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2KidsAction.kids_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2KidsAction.weight_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2KidsAction.evq_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.N_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.N_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.invariant_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.next_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.N_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.nest_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.iter_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.group_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.child_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.parent_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.child_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.group_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.groups' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.children' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.two_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.product_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.two_lt_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.power_lt_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O3Gain2Bound.position' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Single next step for O4

[conjecture] Target `O3Gain2Bound.Invariant (DepthHierarchy.D ω f0 0)`: prove the uniform upper closure `∀ K x, x < D ω f0 0 → Z K kfop x < D ω f0 0` by a finite-depth majorant for the `H_succ` layer. [Lean] The existing `Domega_le_nest` and new `N_least` would then pin N exactly, and `next_cut` with `Domega_lt_nextType` would settle the strict upper position of this lower bound. This is an upper-calibration problem, not a request for further scalar multiplications.
