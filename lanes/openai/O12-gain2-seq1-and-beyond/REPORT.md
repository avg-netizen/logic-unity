# O12 — first feed and next Howard point

## Files and verification

Created only the following Lean modules, all in `LogicUnity.CrossRepo.O12Gain2` (imports in order):

- `lean/LogicUnity/CrossRepo/O12Gain2Caps.lean`
- `lean/LogicUnity/CrossRepo/O12Gain2Nodes.lean`
- `lean/LogicUnity/CrossRepo/O12Gain2First.lean`
- `lean/LogicUnity/CrossRepo/O12Gain2Beyond.lean`

[Lean] Each passed `check_lean` with `build_olean: true`, no integrity hits. The last edit after checking Beyond renamed a bound variable `z` to `w` in the private `firstStep` to avoid a constructor-name linter warning. O1–O11 unchanged.

## Results

[Lean] The exact statements of the main public results (opens as in the files):

```lean
theorem first : ht (O10Gain2.seq 1) = howardThreshold
theorem howardE : E howardThreshold
theorem firstFeed : r (rootI (feed 0)) = howardThreshold
theorem firstChild : r (child 1) = howardThreshold
noncomputable abbrev jump (a : O) := nextEpsLevel hQ a 1
theorem jumpLt (a : O) : a < jump a
theorem jumpMono : Monotone jump
theorem zeroExact (x : S) : ht (Φ x .z) = jump (ht x)
abbrev run (u : D) := copy delta u K
theorem square (u : D) (x : S) : ht (run u (run u x)) ≤ ht (run (send u .z) x)
```

[Lean] `jump a` is the least member of `level (canon (· ≤ 1) true) 1` strictly above `a` (`nextEpsLevel_isLeast`). This is the Howard test at a moving floor, by `howard_iff_level_one`. The key further compiled **private** lemma in Beyond is `firstStep (v x : S) (h : 0 < ht v) : jump (ht x) ≤ ht (run (send .z v) x)`. Its proof uses `train` (O11 prices still apply when the self-send index is arbitrary) and `doubles` (each send covers two successive runs). It was checked in compilation but not separately printed for axioms.

[paper] Taking `v = addNode .z y`, its height is `ω ^ ht y > 0` by `nodeEq`. Thus `jump (ht x) ≤ ht (Φ x y)` at **every** index. In particular `jump howardThreshold ≤ ht (O10Gain2.seq 2)`; by induction `(jump^[n]) 0 ≤ ht (O10Gain2.seq n)` and their supremum is at most `r KPRoot` using O11 strictness and the read bound. These corollaries are not separate Lean declarations. [open] No transfinite Hier bound, sharper upper bound on the parent, or exact second diagonal claimed.

## Upper semantics and audit

[Lean] The essential device is `Safe p T g`: given an epsilon `a > p` hitting `T a`, `ht x < a` implies `ht (g x) ≤ a`. Non-strict output makes redundant countable limits free. `strictSafe` spends one successor to reflect to a smaller cap, so iterates stay strictly inside. Higher types use `spend` from O6; finite iteration fits one additional increment. A `Fan` opens an ask at the actual evaluation input. This gives uniform finite tower control, not just countability. Exact additional First and Nodes results:

```lean
theorem pulseCap (n : ℕ) : Code 0 (charge n) ∧ ∀ k, (dialog k).ok 0 (charge n) (pulse n)
theorem pulseSafe (n : ℕ) : Code 0 (budget n) ∧ Safe 0 (budget n) (copy delta (pulse n) K)
theorem bandMono (a : O) : Monotone (bandTower a)
theorem finitePulse (n : ℕ) : ∃ k, ∀ ⦃a⦄, E a → Hit a (bandTower a k) → ∀ x, ht x < a → ht (copy delta (pulse n) K x) < a
theorem towerPulse (n : ℕ) : ∃ k, ∀ x, ht x < towerMinimum k → ht (copy delta (pulse n) K x) < towerMinimum k
theorem zeroUpper {a : O} (e : E a) (h : ∀ k, Hit a (bandTower a k)) {x : S} (l : ht x < a) : ht (Φ x .z) ≤ a
theorem nodeEq (x y : S) : ht (addNode x y) = ht x + ω ^ ht y
theorem forests : Nodes floorCap forest
theorem stemNodes : Nodes stemCap body
theorem hangNodes (k : ℕ) : Nodes (dialog k) hang
theorem deltaCap : stemCap.ok 0 root delta
theorem originCap (k : ℕ) : (dialog k).ok 0 root D.z
theorem baseCap : Safe 0 root base
theorem kCode : Code 0 kCost
theorem kCap : Safe 0 kCost K
```

[Lean] Generic infrastructure statements, with implicit variables as in Caps/Nodes:

```lean
theorem fan (n : ℕ) : (dialog n).sees = Fan
theorem repeatCap (A : Cap α) (f : α → α) {W : Cost} {g} (t : Code p T) (d : A.ok p T g)
    (step : ∀ {V v}, Code p V → A.ok p V v → Code p (fun a => V a + W a) ∧ A.ok p (fun a => V a + W a) (f v)) (u : Code p U)
    (bound : ∀ ⦃a⦄, E a → p < a → ∀ n : ℕ, T a + W a * (n:O) ≤ U a) (n : ℕ) : A.ok p U (f^[n] g)
theorem oldCode {i : O} (h : ∀ ⦃a⦄, E a → p < a → i < a) : Trace p (fun _ => i)
theorem nextCode (t : Code p T) : Code p (inc T)
theorem riseCap (A : Cap α) (op : α → β → α) {b c : β} (t : Code p T) (d : Apply A op p T b)
    (sel : ∀ x g, A.sees x (op g c) (dy (fun v => op v b) g)) : Apply A op p (inc T) c
theorem indexed {A : Cap α} {op : α → S → α} (m : Nodes A op) {y : S} (l : ht y ≤ p)
    {g : α} (t : Code p T) (d : A.ok p T g) : A.ok p (shift T (ω ^ ht y)) (op g y)
theorem diagonalCap {A : Cap α} {op : α → S → α} (m : Nodes A op) {g v : α}
    (t : Code p T) (d : A.ok p T g) (sel : ∀ x, A.sees x v (fun _ => op g x)) : A.ok p (spend T root 0) v
theorem strictSafe {g} (t : Code p T) (d : Safe p T g) {a : O} (e : E a) (pa : p < a)
    (r : Hit a (inc T a)) (x) (h : ht x < a) : ht (g x) < a
```

[Lean] `#print axioms` output for **each** public theorem listed above was `'LogicUnity.CrossRepo.O12Gain2.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`. The print commands are retained in each source file. No custom axioms, placeholders or native decision procedures. Initial namespace/elaboration errors were corrected. The obstruction to directly projecting finite pulses out of arbitrary self-sends is that the retained dialogue changes too; `train` instead re-establishes the semantic lower price for the new train itself.

## O13

[open] Single next step: prove `Hier jump i (ht x) ≤ ht (run (send .z v) x)` for `i < ht v` by ordinal induction, using `firstStep` for zero, `doubles` to iterate at a successor, and `Hier_limit` at limits. Expose the two private lemmas for reuse. This targets an explicit transfinite reflection bound at the second diagonal, not an identification with pure R₂.
