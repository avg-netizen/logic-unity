# O6 — finite row costs for the entire nest spine

**Grade: partial [Lean].** Four new Lean files pass. The final comparison is not formalized: the wrap-up arrived after `Z_cost`. No `O6Gain2Howard.lean` was created. No enumeration, changes to older Lean files, or git mutations.

## Definitions and result

[Lean, existing] `IntersectionScale.towerMinimum_least` (in namespace `LogicUnity.CrossRepo`) characterizes `towerMinimum k` as the least epsilon source reaching `bandTower a k` in the additive single-row canon, with `bandTower a 0 = a+1` and double omega power at each successor. `HowardThreshold.lean` defines `howardThreshold := ⨆ k : ℕ, towerMinimum k`. O5's `Tracks` bounds reach *from below* on the spine and does not imply the required reach at a whole tower. I took the opposite route.

[Lean, new] In namespace `LogicUnity.CrossRepo.O6Gain2`, `Z_cost (K : ℕ) : Pays 0 (bill K) (Z K kfop)`. Unpacked: for every epsilon `a > 0`, if `canon (· ≤ 1) true 1 a (bill K a)` then `∀ x < a, Z K kfop x < a`. This is uniform in K. `bill_code (K : ℕ) : Code 0 (bill K)` supplies the corresponding finite trace. The bill is explicit:

```
R k a := ω ^ k a
block k c a := R k a*c + R k a + R k a
expK t a := ω ^ t a
spend F t c a := F a + block (expK t) c a
key j a := TransfinitePowers.kx a ((j:O)+1)
root a := a+a
depth j a := root a + block (key j) 0 a
fee j := spend root (depth j) 0
bill K := spend (fee 0) (depth (K+1)) 0
```

## Files and principal theorem signatures [Lean]

Below `O := Ordinal.{0}`, `E a := ω ^ a = a`, `Q := canon (· ≤ 1) true`, `Hit a b := Q 1 a b`. Implicit section variables are ordinals `a b p q c`, operators `F G k t u : Op`, `S : Transformer`. `Code p F` means a self-supported finite trace above floor p, inside the next epsilon with `a+a ≤ F a`. `Rank p t S` takes any paid input of cost F on an extended floor to a paid output of cost `spend F t 0`. `Runs k c D` increases rank t to `fun a => t a + block k c a` whenever `c ≤ p`.

### `lean/LogicUnity/CrossRepo/O6Gain2Trace.lean`
```
reflect (t : Code p F) (e : E a) (h : p < a) (r : Q 1 a b) (lt : F a < b)
    (x : O) (xa : x < a) : ∃ d, E d ∧ p < d ∧ x < d ∧ d < a ∧ Q 1 d (F d)
Scale.trace (t : Scale p k) (h : c ≤ p) : Trace p (block k c)
Code.scale (t : Code p F) : Scale p (expK F)
```
Uses additive finite copies, the protected pure scale trace, and the double-power row edge.

### `lean/LogicUnity/CrossRepo/O6Gain2Cost.lean`
```
hier_bound {g : Op} (f : Code p F) (r : Pays p F g) (e : E a) (pa : p < a) :
    ∀ i : O, i < a → Hit a (F a+i+1) → ∀ x, x < a → Hier g i x < a
delta_rank (v : Code p t) : Rank p t Delta
iter_bound {g : Op} (f : Code p F) (r : Pays p F g) (v : Code p t) (d : Rank p t S) :
    ∀ i : O, ∀ {q}, p ≤ q → ω*i+1 ≤ q → Pays q (spend F t (ω*i+1)) (it S i g)
cp_rank (v : Code p t) (w : Code p u) (d : Rank p t S)
    (lt : ∀ {a}, E a → p < a → t a < u a) (h : c ≤ p) : Rank p u (cp S c)
sup_bound {ι : Type*} [Small.{0} ι] {T : ι → Transformer} {g : Op}
    (f : Code q F) (r : Pays q F g) (v : Code p t) (w : Code q u)
    (d : ∀ i, Rank p t (T i)) (e : E a) (qa : q < a) (pa : p < a)
    (H : Hit a (spend F u 0 a)) (h : t a < u a) (x : O) (xa : x < a) :
    (⨆ i, T i g x) < a
```

### `lean/LogicUnity/CrossRepo/O6Gain2Depth.lean`
```
depth_rank (l : Local k) (D : O → Device) (zero : Runs k 0 (D 0))
    (step : ∀ i S g x, D (i+1) S g x = ⨆ n : ℕ, (D i)^[n+1] S g x)
    (lim : ∀ i, IsSuccLimit i → ∀ S g x, D i S g x = ⨆ j : Set.Iio i, D j.1 S g x)
    (i : O) : Runs k (width i) (D i)
deep_rank (i : O) : Runs (fun _ => 0) (width i) (fun S => deepStem i S 0)
point_rank {M : Map} (l : Local k) (h : Runs k 0 (fun S => M S (fun _ => 0)))
    (i : O) : Runs k (width i) (fun S => pdeep i M S (fun _ => 0))
```
Here `width i := ω^(i+1)+1`. The final unit reserves space to reflect the whole supremum. Strict implicit binders and a small-index universe generalization were needed to apply the common recursion to both depth operators.

### `lean/LogicUnity/CrossRepo/O6Gain2Spine.lean`
```
key_scale (j : ℕ) : Scale 0 (key j)
key_lt (e : E a) (j : ℕ) : R (key j) a < a^ω
rank_point {T : O → Device} (l : Local k)
    (d : ∀ i, Runs k (width i) (T i)) (v : Code p t) (r : Rank p t S)
    (w : Code p u) (j : ∀ {a}, E a → p < a → t a + R k a*a ≤ u a)
    {g : Op} (pq : p ≤ q) (f : Code q F) (s : Pays q F g)
    (e : E a) (qa : q < a) (h : Hit a (spend F u 0 a)) {x i : O} (xa : x < a) (ia : i < a) :
    T i S g x < a
deep_point (v : Code p t) (r : Rank p t S) (w : Code p u)
    (j : ∀ {a}, E a → p < a → t a + a ≤ u a)
    {g : Op} (pq : p ≤ q) (f : Code q F) (s : Pays q F g)
    (e : E a) (qa : q < a) (h : Hit a (spend F u 0 a)) {x i : O} (xa : x < a) (ia : i < a) :
    deepStem i S 0 g x < a
head_rank (j : ℕ) : Runs (key j) 0 (fun S => H j S (fun _ => 0))
kf_cost : Pays 0 (fee 0) kfop
Z_cost (K : ℕ) : Pays 0 (bill K) (Z K kfop)
```

## Verification

Final `check_lean` results for each file in dependency order, `build_olean: true`, `timeout_sec: 120`: Trace 2.92s, Cost 2.38s, Depth 2.32s, Spine 2.26s. All `ok: true`, `exit_code: 0`, `integrity_hits: []`. Cost passed in the joint run where Depth still had a beta-redex rewrite issue; Depth was fixed and passed separately before Spine. The final `#print axioms` lines were:

```
'LogicUnity.CrossRepo.O6Gain2.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.Scale.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.Code.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.hier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.delta_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.iter_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.cp_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.sup_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.depth_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.deep_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.point_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.key_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.rank_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.deep_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.head_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.O6Gain2.Z_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Single next step for O7

[paper, not Lean] **Finish `bill_lt_bandTower (e : E a) (K : ℕ) : bill K a < bandTower a 2`.** `key_lt` bounds each scale by `a^ω = bandTower a 1` (see the equalities in `towerMinimum_one`); this bound is additively principal. Thus each `depth j a` is strictly below that first tower, and each doubled double-power charge fits strictly below the second by `double_lt` and additive principality. Use `block` at zero, not its coefficient normal form, to reduce the arithmetic to sums. Then use `down`, `bill_code`, `Z_cost` and `towerMinimum_least 2` to supply `Invariant (towerMinimum 2)` and apply `O3Gain2Bound.N_least.2`. This targets **non-strict** `N ≤ towerMinimum 2`, hence strict `N < howardThreshold` by `towerMinimum_strictMono` and the supremum definition.

[open] The formal comparison, equality vs strictness at tower 2, and any decision for `r KPRoot` or `gain 2` versus the higher towers/Howard remain unproved here. O5's jump supremum is a lower bound only; even bounding it above by Howard would not upper-bound the actual ranks.
