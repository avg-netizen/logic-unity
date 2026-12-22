# O2 — weak simulation for delayed K′ exposure

[Lean] Created `lean/LogicUnity/CrossRepo/O2Gain2Simulation.lean`, namespace `LogicUnity.CrossRepo.O2Gain2Simulation`, importing `LogicUnity.CrossRepo.O1Gain2PrefixAction`. Existing Lean files unchanged. Report: `lanes/openai/O2-gain2-sim/REPORT.md`.

## Checked statements

[Lean] Here `{z : Zone} {d : ℕ} {b : Bool}` are section variables. Main statements (including the port):

```lean
theorem expose (c : ZCtx .items) (ho : c.own = none) (n m : ℕ) :
    ReflTransGen Step0 (c.plug (.unit (iterLx n) Lx))
      (c.plug (.unit (iterLx n) (Nx c.fs.length m)))

theorem Sim.lift {i j : Term z} (h : Sim d b i j) {a : ℕ} (ha : a ≤ d) (δ : ℕ) :
    Sim (d+δ) b (i.lift a δ) (j.lift a δ)

theorem move {fs : List Cap} {o : Form} {y y' : Term z} (s : Term.Move fs o y y') :
    ∀ (c : ZCtx z) {x}, Aligned c.fs fs → c.own = o → Matches c x y → Follows c x y'

theorem Sim.rep {i j : Term z} (p : Sim d b i j) {f g : Term z → Term z}
    (s : ∀ {a a'}, Sim d b a a' → Sim d b (f a) (g a')) (n : ℕ) :
    Sim d b (Term.rep f n i) (Term.rep g n j)

theorem Sim.leaf {x j : Term z} (p : Sim d b x (.node j .nil)) :
    ∃ i, x = .node i .nil ∧ Sim d b i j

theorem lim {y : Term z} {f} (s : Term.Lim y f) (m : ℕ) :
    ∀ (c : ZCtx z) {x}, Matches c x y → Follows c x (f m)

theorem step {a b b' : Roots} (p : Sim 0 true a b) (s : Step0 b b') :
    ∃ a', TransGen Step0 a a' ∧ Sim 0 true a' b'

theorem bound {P : Roots → Prop} {V : Roots → Ordinal.{0}} (law : DeepRequests.SubLawful P V)
    {a b : Roots} (g : Good a) (rel : Sim 0 true a b) (p : P b) (ok : b.Ok Top 0) : V b ≤ r a
```

[Lean] `Matches c x y := Sim c.fs.length c.own.isNone x y`; `Follows c x y := ∃ x', TransGen Step0 (c.plug x) (c.plug x') ∧ Matches c x' y`. `bound` applies `O1Gain2PrefixAction.simulate` with `Sim.leaf` and `step`, requiring no rankedness of the target. The move proof uses inversion lemmas to avoid dependent elimination of `c.own.isNone`, and rewrites the owner in the unit induction hypothesis rather than changing the source frame. `lim` covers all five congruences and all five leaf rules, including index zero; `Sim.rep` handles repetition.

## Receipts

[Lean] Initial `check_lean` of O1 failed because the empty scratch `LogicUnity` directory masked the staged `.olean` files. Staged the transitive `LogicUnity` dependencies of `Gain2KPrimeProduct` from `lean/.lake/build/lib/lean` into the session-only `olean_cache` using a temporary Lean helper (not present in the final source). Recompiled `lean/LogicUnity/CrossRepo/O1Gain2PrefixAction.lean` successfully, exit 0, 2.68s, `integrity_hits: []`, `build_olean: true`. O1 `root_action`, `append_eq`, `down_below`, `rank_supLawful`, `simulate` all reported `[propext, Classical.choice, Quot.sound]`.

[Lean] Final `check_lean` on `lean/LogicUnity/CrossRepo/O2Gain2Simulation.lean`, `build_olean: true`, `timeout_sec: 240`: `all_ok: true`, `ok: true`, `exit_code: 0`, `elapsed_sec: 3.21`, `integrity_hits: []`. Output:

```text
'LogicUnity.CrossRepo.O2Gain2Simulation.expose' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O2Gain2Simulation.Sim.lift' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.O2Gain2Simulation.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O2Gain2Simulation.Sim.leaf' depends on axioms: [propext]
'LogicUnity.CrossRepo.O2Gain2Simulation.lim' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O2Gain2Simulation.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O2Gain2Simulation.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Remaining payoff

[open] No `O2Gain2Bound.lean` was created. No strict improvement of `N * ω^(ω^2)`, comparison of `r KPRoot` with `nextType (Λ 1) 0` or `Λ 2 0`, or cap on the simulated `evq` family is proved. `Gain2KPrimeLower.iter_lt` only concerns the original Lx operator. `Gain2CalibPosition.Domega_lt_nextType` does not upper-bound N. The session stopped at the turn limit after checking simulation.

[paper] A fixed finite string of nest substitutions may be too weak: `H_mono` bounds all its heads by a single deepest H. The closure `W K` from `Gain2CalibNest` bounds finite iterates of `Z K kfop` at 0, and `W_le_Vh` plus `H_mono` and `H_le_nestValue` permit moving to a deeper single nest. This suggests taking suprema **inside** inactive prefixes instead of just taking the supremum of the final scalar readings.

[open] **Single next step for O3:** prove a kids-prefix analogue of O1's root action as a lower inequality: `r (.node .nil k) * ω ^ (ω ^ ((evq i []).val 0)) ≤ r (.node .nil (.node k a))` for `Sim 0 true a i`, scoped i and Good source. Use O1 `down_below` induction on the source with the prefix k fixed, O2 `move`/`lim` in `(ZCtx.root.node .nil).node k`, and `Gain2KPrimeProduct.repeat_bound` at nil. For the item successor `.node j .nil`, kids `nodeLeaf` repeats j dyadically; apply the inequality recursively to each shorter repeated prefix using the zero-index branch and `DeepRequestsLimit.node_sup`/ordinal continuity. Then vary the simulated tail of `groupRoot 1 2` over all nests with the prefix fixed. This is a proposed route, not a checked bound.
