# Memo: One Measure — One-Mover Patterns Along Longer Index Orders (`measure-long-orders`)

- **Date**: 2026-12-24 15:15 CST
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1455-gemini-measure-long-orders.md`
- **Target**: Row 21 (`measure-long-orders` sub-item) of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` — patterns `JPat n` with order, sums, and at most one moving map (`P.movs.length ≤ 1`) along index orders longer than `ω` (`ω·2`, `ω·k`, `ω^2`, `ω^ω`, and arbitrary well-orders including regular uncountable `θ`).
- **Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasLongOrders.lean` (`LogicUnity.CrossRepo.GeminiMeasLongOrders`, compiles cleanly against the repo as-is with zero warnings, zero `sorry`, zero `native_decide`, standard axioms only).

---

## 1. Plain Answers to the Four Questions of `measure-long-orders`

1. **Does `ω·2` (and `ω·k`) strictly separate from `ω`?**
   **Yes (Lean-checked).** For every `k ≥ 1`, there is an explicit one-mover pattern `sepPat k : JPat (3*k + 1)` (using `1` and `3k` strictly increasing closed seeds `a_0 < b_0 < f_0 < … < a_{k-1} < b_{k-1} < f_{k-1}`, with the single mover sending `a_j ↦ b_j` and `f_j ↦ f_j`) that occurs along `Iio (ω * k + 1)` and `Iio (ω * (k + 1))`, and does **not** occur along `Iio (ω * k)`. Thus the hierarchy of occurring one-mover patterns is strictly increasing at every finite multiple of `ω`:
   $$\omega \subsetneq \omega \cdot 2 \subsetneq \omega \cdot 3 \subsetneq \cdots \subsetneq \omega^2.$$

2. **Where does the hierarchy stabilize (`ω^2`, `ω^ω`, regular uncountable `θ`, arbitrary well-orders)?**
   **It stabilizes completely at `ω^2` (Lean-checked).** For every one-mover pattern `P` (`P.movs.length ≤ 1`) and every copy `x` along **any** well-order `I`, the forward `σ`-closure `S` of the finite seed support `F` of `x` embeds order-preservingly into `Iio (ω * (F.card + 1)) ⊆ Iio (ω^2)` with a commuting strictly increasing map `σ'`. Consequently, for every one-mover pattern `P` and every uncountable cardinal `θ'` (`ℵ₀ < θ'`), occurrence along `ω^2`, along `ω^ω`, along `θ'.ord`, and along *some* well-order `I` are all equivalent.

3. **Do the minimal copies along longer orders (`α ≥ ω^2`, including `ω^ω` and `θ`) already live below `ω^2`?**
   **Yes (Lean-checked).** Using a universe-preserving ordinal collapse `ordCollapse : S → Ordinal` of the forward `σ`-closure `S ⊆ Iio α`, every copy `x` of a one-mover pattern `P` along any `Iio α` lies pointwise above a copy `y ≤ x` that already comes from an initial segment `Iio τ` with `τ ≤ α` and `τ ≤ ω * (F.card + 1) < ω^2`. In particular, every minimal copy along any `α ≥ ω^2` is already the image of a copy along `Iio (ω^2)`.

4. **Do Steps 1–4 of `N:measure-small-class` (deciding occurrence and finding minimal copies via Presburger arithmetic) carry over to `ω·k`, `ω^2`, `ω^ω`, and `θ`?**
   **Yes, by hand proof (not yet formalized in Lean).** The single-mover Presburger decision procedure and finite-block decomposition carry over to every `ω·k` (`k ≥ 1`), `ω^2`, `ω^ω`, and any regular uncountable `θ`, with two exact adjustments documented in Section 4 below: (a) a block word `w ∈ {F, M}^r` (`r ≤ N(P)`) with `m` moving blocks and `c` trailing fixed blocks has minimal hosting ordinal `ω·m + c` (so it fits in `Iio (ω·k)` iff `m < k ∨ (m = k ∧ c = 0)`, and always fits in `Iio (ω^2)`), and (b) inside each moving block `B_j`, the highest letter `ch_j(Q1[i])` in `B_j` of every auxiliary point must be included in the block's letter set `spc_j` (matching `scratch/long.py` line 52) so `top_j` bounds all nonzero letters in `B_j` even when the overall highest letter `h(Q1[i])` sits in a strictly higher block `B_{j'}`.

---

## 2. Claim Grading Table

| # | Claim | Grade | Scope / Caveats |
|---|---|---|---|
| 1 | `jcop_mono_ord`: For any `JPat n` (any number of movers), `α ≤ β` implies occurrence along `Iio α` transfers to `Iio β`. | **Lean-checked** | Unconditional; applies to arbitrary `P.movs.length`, not just `≤ 1`. |
| 2 | `sepPat_one_mover`, `sepPat_occurs_succ`, `sepPat_occurs_mul_succ`, `sepPat_not_occurs_mul`: For every `k ≥ 1`, `sepPat k` (`P.movs.length = 1`, `3k + 1` points) occurs along `Iio (ω*k + 1)` and `Iio (ω*(k+1))`, and does not occur along `Iio (ω*k)`. | **Lean-checked** | Unconditional. Proves `ω ⊊ ω·2 ⊊ ω·3 ⊊ … ⊊ ω^2`. |
| 3 | `forward_closure_embed`, `one_mover_collapse_mul`, `one_mover_collapse_omega_sq`: Every copy of a one-mover pattern `P` (`P.movs.length ≤ 1`) along any well-order `I` collapses to a copy along `Iio (ω * (F.card + 1))` and hence along `Iio (ω^2)`. | **Lean-checked** | Unconditional. Note that the bound `ω * (F.card + 1)` depends on the seed count `F.card` of the copy `x`, not directly on `n` (a uniform bound in terms of `n` and `P` requires the `N:measure-small-class` Step 2 bound, which is hand proof). |
| 4 | `one_mover_long_orders_equiv`: For `P.movs.length ≤ 1` and any uncountable cardinal `θ'` (`ℵ₀ < θ'`), occurrence along `ω^2`, `ω^ω`, `θ'.ord`, and along some well-order `I` are all equivalent. | **Lean-checked** | Unconditional. |
| 5 | `one_mover_lower_below_omega_sq`, `one_mover_minimal_below_omega_sq`: Every copy `x` of a one-mover pattern along any `Iio α` lies pointwise above a copy coming from `Iio τ` (`τ ≤ α`, `τ < ω^2`); every minimal copy along any `α ≥ ω^2` already comes from `Iio (ω^2)`. | **Lean-checked** | Unconditional. |
| 6 | Extension of `N:measure-small-class` Steps 1–4 (decidability of occurrence and finiteness/computability of minimal copies via Presburger arithmetic) to `ω·k`, `ω^2`, `ω^ω`, and regular uncountable `θ`. | **Hand proof** | Conditional on the same `N:measure-small-class` framework (which itself is hand proof / not yet Lean-formalized for `ω`). Explicitly fixes the multi-block `ch_j` subtlety already spotted in `scratch/long.py`. |
| 7 | Two or more movers (`P.movs.length ≥ 2`) along longer index orders: whether collapse fails at `ω^2` or higher ordinals. | **Conjecture / Open** | Out of scope for this claim (Row 21 `measure-long-orders` is explicitly one-mover). Note that the `belowSet` argument fails for two non-commuting movers because orbits can nest to order type `≥ ω^2`. |

---

## 3. Summary of the Lean Proofs (`GeminiMeasLongOrders.lean`)

The module `LogicUnity.CrossRepo.GeminiMeasLongOrders` imports only `LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat` and is organized in four parts:

- **Part 1 (`jcop_transfer_names`, `jcop_transfer`, `jcop_mono_ord`)**:
  Uses the universe-polymorphic `alk_names` and `ren_eq` from `RoadCrossRootMainMeasBothPat` to transfer any `JCop` along a `StrictMono` map `f : I → J` whenever each mover extends to a commuting `StrictMono` map on `J`. For `α ≤ β`, extending `σ : Iio α → Iio α` by the identity on `[α, β)` (`extIio`) proves `jcop_mono_ord`.
- **Part 2 (`sepPat`, `blockShift`, `sepSeed`, `sepPat_occurs_succ`, `sepPat_occurs_mul_succ`, `sepPat_not_occurs_mul`)**:
  Defines `sepPat k : JPat (3*k + 1)` with point `0` equal to `1` and points `1..3k` strictly increasing `Closed` points, forcing them via `closed_cases` to be seeds `s 0 < s 1 < … < s (3k-1)`. The single mover enforces `σ(s_{3j}) = s_{3j+1}` and `σ(s_{3j+2}) = s_{3j+2}`.
  - *Upper bound*: `blockShift γ := if γ % ω = 0 then γ else γ + 1` is `StrictMono`, maps `Iio (ω*k + 1)` into itself, and witnesses `sepPat k` on `sepSeed` (`3j ↦ ω*j + 1`, `3j+1 ↦ ω*j + 2`, `3j+2 ↦ ω*(j+1)`).
  - *Lower bound*: By induction on `j < k`, the strictly increasing orbit `σ^[m](s_{3j})` stays strictly below the fixed point `s_{3j+2}` and above `ω*j`, forcing `ω*(j + 1) ≤ s_{3j+2}`. At `j = k - 1` this gives `ω*k ≤ s_{3k-1} < ω*k`, contradiction.
- **Part 3 (`forward_closure_embed`, `one_mover_collapse_mul`, `one_mover_collapse_omega_sq`, `one_mover_long_orders_equiv`)**:
  Given any well-order `I`, finite seed set `F : Finset I`, and `StrictMono σ : I → I`, let `S = {σ^[k] s | s ∈ F, k ∈ ℕ}`. For any `x : I`, define
  $$\mathrm{belowSet}(x) := \{t \in F \mid \forall l \in \mathbb{N},\; \sigma^l(t) < x\}, \qquad \mathrm{blkIdx}(x) := |\mathrm{belowSet}(x)| \le |F|.$$
  Since `σ` is strictly increasing on a well-order (`x ≤ σ x`), `belowSet (σ x) = belowSet x`, so `σ` preserves `blkIdx`. Within each block `B_j = {x ∈ S | blkIdx x = j}`, every initial segment `{y ∈ B_j | y < x}` is finite (bounded by the first `l₀(s)` with `x ≤ σ^[l₀(s)](s)` for each `s ∈ F \ belowSet(x)`). Thus:
  - if `B_j` is infinite, `posInBlk : B_j ≃o ℕ` induces a `StrictMono` map `stepNat j : ℕ → ℕ`;
  - if `B_j` is finite, `σ` must be the identity on `B_j` (otherwise a moving point generates an infinite strictly increasing orbit inside `B_j`), so `stepNat j := id`.
  Mapping `x ↦ ω * blkIdx x + posInBlk x` embeds `S` into `Iio (ω * (F.card + 1))` with a commuting `StrictMono` `σ'`. Applying `jcop_transfer_names` yields `one_mover_collapse_mul`, `one_mover_collapse_omega_sq`, and `one_mover_long_orders_equiv`.
- **Part 4 (`ordCollapse`, `one_mover_lower_below_omega_sq`, `one_mover_minimal_below_omega_sq`)**:
  Because `emb` can map finite fixed blocks to multiples of `ω` (so `emb s` need not be `≤ s`), we instead define the true ordinal collapse `ordCollapse S : S → Ordinal.{w}` by well-founded recursion `ordCollapse S s := ⨆ t < s, succ (ordCollapse S t)`. This stays in `Ordinal.{w}` (no universe bump), satisfies `ordCollapse S s ≤ s.1.1` and `ordCollapse S s ≤ (emb s).1`, and surjects onto `Iio τ` for `τ = ⨆ s, succ (ordCollapse S s) ≤ min(α, ω * (F.card + 1)) < ω^2`. Pushing the lifted names along `ordCollapse` and applying `ren_mono` yields a copy `z` along `Iio τ` whose image in `Iio α` is pointwise `≤ x`. Consequently, any minimal copy along `Iio α` (`α ≥ ω^2`) must equal this lowered copy and thus already comes from `Iio (ω^2)`.

---

## 4. Hand Proof: Extending `N:measure-small-class` Steps 1–4 to Longer Orders

This section records the hand proof extending Steps 1–4 of `/srv/vault/projects/logic-unity/lanes/main/agents-2026-12-23/measure-small-class/NOTE.md` from `ω` to `ω·k`, `ω^2`, `ω^ω`, and regular uncountable `θ`. (Grade: **hand proof**, conditional on the `N:measure-small-class` reduction for `ω`.)

### Step 1 (Block decomposition & exact hosting ordinal)
In any copy `x` of a one-mover pattern `P` along a well-order `I` with mover `σ` and finite seed set `F`, the equivalence relation `s ~ t ⇔ blkIdx(s) = blkIdx(t)` partitions `F` into `r ≤ |F|` nonempty blocks `B_0 < B_1 < … < B_{r-1}`, each either:
- **Fixed (`F`)**: `σ` is the identity on `B_j` (finite block of size `|B_j| ≥ 1`, order type `|B_j| < ω`), or
- **Moving (`M`)**: `B_j` contains at least one point with `σ(s) > s`, so its forward `σ`-closure in `B_j` has order type `ω`.

Since a finite block immediately preceding an `ω`-block is absorbed into `ω` (`k + ω = ω`), the minimal ordinal order type of the forward `σ`-closure of a block word `w ∈ {F, M}^r` is determined solely by:
- `m` = total number of `M` blocks in `w`, and
- `c` = total number of seeds in the trailing run of `F` blocks after the last `M` block (`c = 0` if `w` ends in `M`).

The minimal hosting ordinal for `w` is `ω·m + c` (or `ω·m + 1` if one collapses the trailing `F` blocks to singletons when counting only the bound `Iio (ω·k)`):
- `w` embeds in `Iio (ω·k)` iff `m < k` or (`m = k` and `c = 0`).
- `w` **always** embeds in `Iio (ω^2)` (and hence in `ω^ω` and `θ`).

Notice that `sepPat k` forces the alternating word `(M, F)^k`, which has `m = k` and `c = 1`, giving minimal hosting ordinal `ω·k + 1`, matching `sepPat_occurs_succ` and `sepPat_not_occurs_mul` exactly.

### Step 2 (Bounding the number of blocks and auxiliary points per block)
The `N:measure-small-class` Step 2 argument (passing from an arbitrary copy `x` to a small-support copy `Q1` with `|Q1| ≤ N(P)` using only facts and the single mover `σ`) does not depend on the index order being `ω` — it uses only `F` and the finitely many `σ`-images needed to witness `P.movs`. Once `|F| ≤ N(P)` is bounded uniformly in `P`, the number of blocks satisfies `r ≤ N(P)`, so there are only finitely many candidate block words `w ∈ {F, M}^r` (`r ≤ N(P)`) and finitely many assignments of the seeds of `Q1` to blocks `0..r-1`.

### Step 3 (Per-block Presburger system and the `ch_j` subtlety)
Given a fixed block word `w` and assignment of seeds to blocks:
- In each **fixed block** `B_j` (`w_j = F`), `σ` acts as the identity on all seeds in `B_j`. No gaps or `σ`-step constraints exist; only the finite order of the seeds in `B_j` matters.
- In each **moving block** `B_j` (`w_j = M`), the forward `σ`-closure has order type `ω`, and `σ` acts as a strictly increasing map `σ_j : ω → ω` with no fixed points above its moving seeds (in fact, `σ_j(t) > t` for every `t` in the block above the first moving seed, or `σ_j` fixes an initial finite prefix of `B_j` and moves the rest—which is cleanly split into an `F` block followed by an `M` block).
- **Crucial multi-block adjustment (`ch_j`, already present in `scratch/long.py` line 52)**:
  In the single-block (`ω`) proof, `spc` contains the highest letter `h(q)` of each point `q ∈ Q1`. In the multi-block case, a point `q ∈ Q1` may have its overall highest letter `h(q)` in a higher block `B_{j'}` (`j' > j`), while still containing nonzero letters in block `B_j`. For the `top_j` bound in block `B_j` to control all letters in `B_j` (and for `σ_j` to preserve all comparisons and sums among terms supported in `B_j`), `spc_j` must include, for every `q ∈ Q1` that has any letter in `B_j`, its **highest letter inside `B_j`**, denoted `ch_j(q)`. With `ch_j(q) ∈ spc_j` included, the Presburger system for block `B_j` is completely decoupled from all other blocks `B_{j'}` (`j' ≠ j`), because every seed in `B_j` is strictly below every seed in `B_{j'}` (`j < j'`) and `σ` preserves blocks.
- Therefore, for each fixed `(w, Q1, block-assignment)`, realizability along `Iio (ω·k)` (resp. `Iio (ω^2)`) is equivalent to:
  1. the hosting-ordinal condition `m < k ∨ (m = k ∧ c = 0)` (resp. always true for `ω^2`), and
  2. simultaneous satisfiability of the independent Presburger systems `Φ_j` for each moving block `B_j` (decidable by Presburger's theorem).

### Step 4 (Minimal copies along `ω·k`, `ω^2`, `ω^ω`, and `θ`)
- By `one_mover_minimal_below_omega_sq` (Lean-checked), for any `α ≥ ω^2` (including `ω^ω` and `θ`), every minimal copy along `Iio α` already comes from `Iio (ω^2)`.
- Along any fixed `Iio (ω·k)` or `Iio (ω^2)`, each realizable `(w, Q1, block-assignment)` has a Presburger-definable set of gap tuples `(g_j)_{w_j = M}` in `ℕ^d` (since the fixed blocks have no gap parameters). By Dickson's lemma, each such set has finitely many pointwise-minimal gap tuples, and they are effectively computable by Presburger quantifier elimination. Taking the union over the finitely many `(w, Q1, block-assignment)` and filtering to pointwise-minimal copies yields the finite set of all minimal copies of `P` along `Iio (ω·k)` (resp. `Iio (ω^2)`, `Iio (ω^ω)`, `Iio θ`).

---

## 5. Verbatim Lean Compilation & `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasLongOrders.lean
```

Exit code: `0` (zero errors, zero warnings).

Verbatim output:
```text
'LogicUnity.CrossRepo.GeminiMeasLongOrders.jcop_mono_ord' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.sepPat_one_mover' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.sepPat_occurs_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.sepPat_occurs_mul_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.sepPat_not_occurs_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.one_mover_collapse_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.one_mover_collapse_omega_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.one_mover_long_orders_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.one_mover_lower_below_omega_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasLongOrders.one_mover_minimal_below_omega_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
