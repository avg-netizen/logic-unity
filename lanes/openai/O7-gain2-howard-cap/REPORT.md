# O7 — strict separation from the second tower

**Grade:** [Lean] Part 1 complete, including strictness. [Lean] Part 2 diagnostic alternative: a uniform barrier for arbitrary finite point-head stacks, an exact cofinal sequence of higher tests, and necessary-and-sufficient child-rank criteria. [open] The actual sign of `r KPRoot` versus tower 2, an unconditional crossing by any deeper block descendant, and `gain 2` versus Howard are not decided.

## [Lean] Main result

`LogicUnity.CrossRepo.O7Gain2.placement` proves

```
(⨆ n, LevelReachOps.Λ n 0) < N ∧ N < (⨆ j : ℕ, jump^[j] N) ∧
(⨆ j : ℕ, jump^[j] N) < towerMinimum 2 ∧ towerMinimum 2 < howardThreshold
```

[Lean] The O6 bills really **are** cofinal (`bill_sup`). Reflecting each individually is not the strictness argument. Replace the double exponential of a transformer rank by a single exponential, allowing a gap of `a` in the exponent for a copy head. A growth edge can carry a moving length with its own trace (`extend`). Cantor decomposition then handles old coefficients (`extend_mul`). The resulting `price K a` is below **every** `bill j a`, uniformly in K. Thus a reflection of `bill 0` already gives one smaller invariant for *all* K. Three successive reflection levels suffice for the jump bound. No assumption about fixed points of strict `nextEps` is needed (it has none, by `nextEps_spec`).

[Lean] Conversely the least epsilon sources reaching the original bills form a strictly increasing sequence `liftBill` with supremum exactly tower 2. For continuity at this supremum use band terms for `stage i a = ω^(ω^(R (key i) a))`, interleaved with the original bills, rather than trying to interchange a minimum and a supremum. These are row-reach tests, not stability under the K-th nest. In particular `N < liftBill 1`.

## Files created and theorem statements [Lean]

Namespace throughout: `LogicUnity.CrossRepo.O7Gain2`. Below `O := Ordinal.{0}`, `E a := ω^a = a`, `Hit a b := canon (· ≤ 1) true 1 a b`. Section variables `a b x p q c : O`, `k t u F : Op`, `S : Transformer`, `D : Device`, `j : ℕ`. `Test i a := E a ∧ Hit a (bill i a)`. Names in signatures use the same opens as in the modules. No changes to O1–O6 or other existing modules. No enumeration or git mutations.

### `lean/LogicUnity/CrossRepo/O7Gain2Scale.lean`

```
seed (p : O) : Scale p id
extend (v : Scale p k) (w : Trace p t) (l : ∀ {a}, E a → p < a → a ≤ t a) :
    Scale p (fun a => k a + ω ^ t a)
extend_mul (v : Scale p k) (w : Trace p t) (l : ∀ {a}, E a → p < a → a ≤ t a)
    (h : ∀ {a}, E a → p < a → c < a) : Scale p (fun a => k a + R t a * c)
append (v : Scale p k) (j : ℕ) (h : c ≤ p) : Scale p (fun a => k a + block (key j) c a)
```

### `lean/LogicUnity/CrossRepo/O7Gain2Rate.lean`

```
pay F t c a := F a + block t c a
Rate p t S := ∀ ⦃q F g⦄, p ≤ q → Code q F → Pays q F g → Pays q (pay F t 0) (S g)
raiseRate (v : Scale p t) (_w : Scale p u) (d : Rate p t S)
    (h : ∀ {a}, E a → p < a → t a + a ≤ u a) : Rate p u S
supRate {ι : Type*} [Small.{0} ι] {T : ι → Transformer} {U : Transformer}
    (v : Scale p t) (_w : Scale p u) (d : ∀ i, Rate p t (T i))
    (lt : ∀ {a}, E a → p < a → t a + a ≤ u a)
    (eq : ∀ g x, U g x = ⨆ i, T i g x) : Rate p u U
delta (v : Scale p t) : Rate p t Delta
iterate {g : Op} (f : Code p F) (r : Pays p F g) (v : Scale p t) (d : Rate p t S) :
    ∀ i : O, ∀ {q}, p ≤ q → ω*i+1 ≤ q → Pays q (pay F t (ω*i+1)) (it S i g)
copyRate (v : Scale p t) (_w : Scale p u) (d : Rate p t S)
    (lt : ∀ {a}, E a → p < a → t a + a ≤ u a) (h : c ≤ p) : Rate p u (cp S c)
```

### `lean/LogicUnity/CrossRepo/O7Gain2Spine.lean`

```
Adds j c D := ∀ ⦃p : O⦄ ⦃t : Op⦄ ⦃S : Transformer⦄,
    c ≤ p → Scale p t → Rate p t S → Rate p (fun a => t a + block (key j) c a) (D S)
Adds.chain (i : O) (d : Adds j (width i) D)
    (v : Scale p t) (r : Rate p t S) (wp : ω^(i+1+1) ≤ p) (n : ℕ) :
    Rate p (fun a => t a + block (key j) (ω^(i+1+1)) a) (D^[n] S)
depthRate (D : O → Device) (zero : Adds j 0 (D 0))
    (step : ∀ i S g x, D (i+1) S g x = ⨆ n : ℕ, (D i)^[n+1] S g x)
    (lim : ∀ i, IsSuccLimit i → ∀ S g x, D i S g x = ⨆ l : Set.Iio i, D l.1 S g x)
    (i : O) : Adds j (width i) (D i)
deepRate (i : O) : Adds 0 (width i) (fun S => deepStem i S 0)
pointRate {M : Map} (h : Adds j 0 (fun S => M S (fun _ => 0))) (i : O) :
    Adds j (width i) (fun S => pdeep i M S (fun _ => 0))
atPoint {T : O → Device} (d : ∀ i, Adds j (width i) (T i)) (v : Scale p t) (r : Rate p t S)
    (bound : ∀ {a}, E a → p < a → t a + R (key (j+1)) a ≤ u a)
    {g : Op} (pq : p ≤ q) (f : Code q F) (s : Pays q F g)
    (e : E a) (qa : q < a) (h : Hit a (pay F u 0 a)) {x i : O} (xa : x < a) (ia : i < a) :
    T i S g x < a
headRate (j : ℕ) : Adds (j+1) 0 (fun S => H j S (fun _ => 0))
price K := pay (fee 0) (fun a => a + block (key (K+2)) 0 a) 0
price_code (K : ℕ) : Code 0 (price K)
price_Z (K : ℕ) : Pays 0 (price K) (Z K kfop)
```

### `lean/LogicUnity/CrossRepo/O7Gain2HowardCap.lean`

```
bill_lt_bandTower (e : E a) (K : ℕ) : bill K a < bandTower a 2
tower_invariant : Invariant (towerMinimum 2)
tower_lt_howard (k : ℕ) : towerMinimum k < howardThreshold
cap : (⨆ n, LevelReachOps.Λ n 0) < N ∧ N ≤ towerMinimum 2 ∧ N < howardThreshold
bill_sup (e : E a) : (⨆ K : ℕ, bill K a) = bandTower a 2
price_lt_bill (e : E a) (K j : ℕ) : price K a < bill j a
uniform (e : E a) (j : ℕ) (h : Hit a (bill j a)) : Invariant a
reflect_invariant (e : E a) (h : Hit a (bandTower a 2)) (hx : x < a) :
    ∃ b < a, x < b ∧ Invariant b
strict : N < towerMinimum 2
jump_cap (e : E a) (r : Hit a (bill 3 a)) (xa : x < a) : (⨆ j : ℕ, jump^[j] x) < a
placement : (⨆ n, LevelReachOps.Λ n 0) < N ∧ N < (⨆ j : ℕ, jump^[j] N) ∧
    (⨆ j : ℕ, jump^[j] N) < towerMinimum 2 ∧ towerMinimum 2 < howardThreshold
```

### `lean/LogicUnity/CrossRepo/O7Gain2BeyondTower2.lean`

[Lean] `Heads` starts at `Delta` and closes under `S ↦ H j S (fun _ => 0)` for arbitrary finite j. `Stack` starts at `kfop` and closes under `g ↦ S g` for any such head. This includes two or more nested point heads, arbitrary spine lengths, and sequential uses. The barrier is for these semantic operators, **not** all `Read` proofs, nonzero continuations or raw ranks. `parent_eq` uses the actual raw limit law, not a lower valuation.

```
liftBill_least (i : ℕ) : IsLeast {a | Test i a} (liftBill i)
liftBill_strict : StrictMono liftBill
below_lift : N < liftBill 1
stage_le (e : E a) (i : ℕ) : stage i a ≤ bill i a
bill_lt_stage (e : E a) (i : ℕ) : bill i a < stage (i+2) a
all_tests_iff (e : E a) : (∀ i, Test i a) ↔ Hit a (bandTower a 2)
liftBill_sup : (⨆ i, liftBill i) = towerMinimum 2
heads_rate {S} (d : Heads S) : ∃ t, Scale 0 t ∧ Rate 0 t S ∧ ∀ {a}, E a → t a < a^ω
stack_code {g} (d : Stack g) : ∃ F, Code 0 F ∧ Pays 0 F g ∧ ∀ {a}, E a → F a < stage 2 a
stacks_bounded {g} (d : Stack g) (ha : Test 2 a) (xa : x < a) : g x < a
stack_barrier {ι : Type*} [Small.{0} ι] {g : ι → Op} (d : ∀ i, Stack (g i)) :
    (⨆ j : ℕ, jump^[j] (⨆ i, g i N)) < liftBill 3 ∧ liftBill 3 < towerMinimum 2
parent_eq : r KPRoot = ⨆ m : ℕ, r (child (2^(m+1)))
parent_cut : towerMinimum 2 ≤ r KPRoot ↔ ∀ i, ∃ m : ℕ, liftBill i < r (child (2^(m+1)))
parent_strict_cut : towerMinimum 2 < r KPRoot ↔
    ∃ m : ℕ, ∃ x < r (child (2^(m+1))), ∀ i, liftBill i ≤ x
howard_cut : howardThreshold ≤ r KPRoot ↔
    ∀ k, ∃ m : ℕ, towerMinimum k < r (child (2^(m+1)))
read_strict {n : ℕ} (h : Read (iterLx n) x) : x < r KPRoot
read_target (h : ∀ i, ∃ n, Read (iterLx n) (liftBill i)) :
    towerMinimum 2 ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2
read_one_target {n} (h : Read (iterLx n) (towerMinimum 2)) :
    towerMinimum 2 < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2
```

## Verification [Lean]

Final joint `check_lean` in file order above, `build_olean: true`, `timeout_sec: 120`: `all_ok: true`; all five `ok: true`, `exit_code: 0`, `integrity_hits: []`. Times 2.34, 2.42, 2.35, 2.28, 2.48 seconds respectively. No warnings in final output. Earlier elaboration failures (partial application of `key`, namespace collision on `O`, rewriting `key_step` at the wrong index, unavailable child comparison name) were resolved; `read_strict` pads by actual O5 jumps instead of presuming child monotonicity.

`#print axioms` output, losslessly factored: **each** name below produced exactly `'LogicUnity.CrossRepo.O7Gain2.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, no other axioms.

```
Scale: seed extend extend_mul append
Rate: raiseRate supRate delta iterate copyRate
Spine: Adds.chain depthRate deepRate pointRate atPoint headRate price_code price_Z
HowardCap: bill_lt_bandTower tower_invariant tower_lt_howard cap bill_sup price_lt_bill uniform reflect_invariant strict jump_cap placement
BeyondTower2: read_strict read_one_target stage_le bill_lt_stage heads_rate stack_code stacks_bounded stack_barrier parent_eq parent_cut parent_strict_cut howard_cut read_target liftBill_least liftBill_strict below_lift all_tests_iff liftBill_sup
```

## Single next step for O8 [open]

Target `∃ n : ℕ, ∀ i : ℕ, Read (iterLx n) (liftBill i)` using a retained copy **with a live continuation**, not a longer zero-continuation `Heads` stack. [Lean] A single uniform n allows `Read.sup liftBill liftBill_sup.ge` and `read_one_target`, hence strict crossing. If n varies, `read_target` gives only the non-strict comparison. No derivation of the higher tests from the raw copy rules is claimed here.
