# RECOVER: Universal Pointwise Self-Application Bounds, Discontinuity at κ₁, and Cross-Rank Atlas Invariance for n ≤ 3

- **Date**: 2026-12-22 (23:15 CST)
- **Target**: `RECOVER` (Queue, `ROADMAP.md`, components 2 and 12)
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2315-gemini-recover-self-app-atlas.md`
- **Deliverable Lean file (draft, Lean compile still in-flight)**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverSelfAppAtlas.lean` (`LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas`)
- **Verification status**: **Not yet `[lane]`-verified.** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverSelfAppAtlas.lean` was launched (PID `2470546`, log `/tmp/gemini_recover_atlas.log`) and ran for 39+ minutes without completing due to severe host swap contention (load average 20–25, 23 GiB swap saturated across ~33 concurrent `lean`/`lake` processes). Accordingly, **all results below are graded `[hand]`** until the Lean file completes a clean check with zero warnings/errors and standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Summary of Results (all `[hand]` pending Lean check completion)

In `DotRecoverFullOrbitAtlas.lean` (inbox), Dot reduced full cross-rank `RECOVER` (`GraphAgeTransfer (actualCore z).act (actualCore z').act`) to the sequence of finite clipped table atlases `∀ n, Atlas z n ⊆ Atlas z' n`, leaving open whether `Atlas z n` depends on the mover `z` or the limit rank `o`.

This memo establishes **five general laws** for arbitrary strong movers `a, b, z : Self ho` in `universeAlgebra ho` at arbitrary limit ranks `o : Ordinal.{u}` (`ho : IsSuccPrelimit o`), and uses them to classify and prove **complete cross-rank, unrelated-mover invariance of `Atlas z n` for `n = 0, 1, 2, 3`** (with exact cardinalities `2, 3, 4, 7`):

1. **Universal pointwise domination (`app_le_of_le`, `[hand]`)**:
   If `∀ x < o, b(x) ≤ a(x)`, then `∀ x < o, (a · b)(x) ≤ a(x)`.
   In particular (**`self_app_le`, `[hand]`**): for every strong mover `z` and every `x < o`,
   $$(z \cdot z)(x) \le z(x),$$
   and iterated self-application `selfIter z 0 = z`, `selfIter z (k+1) = (selfIter z k) · (selfIter z k)` is pointwise antitone (`selfIter_antitone`, `[hand]`).

2. **Exact range characterization (`self_app_eq_iff_mem_range`, `[hand]`)**:
   For every strong mover `z` and every `x < o`,
   $$(z \cdot z)(x) = z(x) \iff x \in \mathrm{range}(z),$$
   and equivalently `(z · z)(x) < z(x) ↔ x ∉ range(z)` (`self_app_lt_of_not_mem_range`, `[hand]`).

3. **Universal discontinuity at `κ₁ = z(κ₀)` (`discontinuous_at_kappa_one`, `[hand]`)**:
   For every strong mover `z` at every limit rank `o`, with `κ₀ = crit(z)`, `κ₁ = z(κ₀)`, `κ₂ = z(κ₁)`, `κ₃ = z(κ₂)`:
   $$\exists\, \mu < \kappa_2,\quad \forall y < \kappa_1,\; z(y) \le \mu.$$
   That is, every strong mover `z` is strictly discontinuous at `κ₁ = z(κ₀)`.

4. **Exact shared threshold below `γ 3` (`act_z_lt_gamma_three_iff`, `act_num_two_lt_gamma_three_iff`, `[hand]`)**:
   Let `μ = min { m < κ₂ | ∀ y < κ₁, z(y) ≤ m } = sup_{y < κ₁} z(y)`. Then `κ₁ < μ < κ₂`, and for every `x < o`:
   $$z(x) < \gamma_3 \iff x < \mu \iff (z \cdot z)(x) < \gamma_3.$$
   In particular, the split regime `(z · z)(x) < γ 3 ≤ z(x)` is **universally impossible**.

5. **Universal off-range witness below `μ` (`exists_gap_below_mu`, `[hand]`)**:
   For every strong mover `z`, `κ₀ + κ₀ < κ₁` (via `Strong.no_surjection` applied to `z · z`), and `x = sup_{α < κ₀} z(κ₀ + α)` satisfies `κ₁ < x < z(κ₀ + κ₀) < μ` and `x ∉ range(z)`, hence `x < (z · z)(x) < z(x) < γ 3`.

6. **Exact classification and cross-rank invariance of `Atlas z n` for `n ≤ 3` (`atlas_zero_eq`..`atlas_three_eq`, `atlas_eq_of_le_three`, `[hand]`)**:
   Using the exact definitions of `Letters`, `Signature`, `output`, `sig`, `Atlas` from `DotRecoverFullOrbitAtlas.lean`:
   For **every** two strong movers `z : Self ho` (at limit rank `o : Ordinal.{u}`) and `z' : Self ho'` (at limit rank `o' : Ordinal.{v}`),
   $$\mathrm{Atlas}(z, n) = \mathrm{Atlas}(z', n) \quad \text{for all } n \le 3,$$
   with exact cardinalities:
   - `n = 0` (`2^0 = 1` numeral, cap `γ 0 = κ₀`): **2** signatures (`x < κ₀`; `κ₀ ≤ x`).
   - `n = 1` (`2^1 = 2` numerals, cap `γ 1 = κ₁`): **3** signatures (`x < κ₀`; `κ₀ ≤ x < κ₁`; `κ₁ ≤ x`).
   - `n = 2` (`2^2 = 4` numerals, cap `γ 2 = κ₂`): **4** signatures (`x < κ₀`; `κ₀ ≤ x < κ₁`; `κ₁ ≤ x < κ₂`; `κ₂ ≤ x`).
   - `n = 3` (`2^3 = 8` numerals, cap `γ 3 = (num 4)(κ₂) = (num 3)(κ₁)`): **7** signatures:
     1. `x < κ₀` (witness `0`)
     2. `κ₀ ≤ x < κ₁` (witness `κ₀`)
     3. `κ₁ ≤ x < μ`, `x ∈ range(z)` (witness `κ₁`)
     4. `κ₁ ≤ x < μ`, `x ∉ range(z)` (witness `sup_{α < κ₀} z(κ₀ + α)`)
     5. `μ ≤ x < κ₂` (witness `μ`)
     6. `κ₂ ≤ x < γ 3` (witness `κ₂`)
     7. `γ 3 ≤ x` (witness `γ 3`)

---

## 2. Key Proof Sketches (`[hand]`)

- **`app_le_of_le` & `self_app_lt_of_not_mem_range`**:
  Given `x < o`, pick `θ` with `x < a(θ)` (`Horizon.covers`) and `c` coding `b` on `θ` (`Horizon.code`), so `a(c)` represents `a · b` on `a(θ)` (`Horizon.represented`).
  - If `∀ α < θ, b(α) ≤ x`, transferring by `Strong.form a.prop` gives `∀ α < a(θ), (a · b)(α) ≤ a(x)`; evaluating at `α = x < a(θ)` gives `(a · b)(x) ≤ a(x)`. (When `a = b = z` and `x ∉ range(z)`, the strict inequality `z(α) < x` transfers to `(z · z)(x) < z(x)`.)
  - If `∃ α < θ, x < b(α)`, let `α₀ < θ` be the least such `α` (`WellFounded.min`). Then `x < b(α₀) ≤ a(α₀)`, and `∀ α < θ, x < b(α) → α₀ ≤ α` transfers by `Strong.form a.prop` to `∀ α < a(θ), a(x) < (a · b)(α) → a(α₀) ≤ α`. Evaluating at `α = x < a(θ)` rules out `a(x) < (a · b)(x)` (since `x < a(α₀)`). (When `a = b = z` and `x ∉ range(z)`, `x ≤ z(α) → α₀ ≤ α` transfers to rule out `z(x) ≤ (z · z)(x)`.)

- **`discontinuous_at_kappa_one`**:
  First compute `γ 3 = crit(num 8) = (num 4)(κ₂) = (num 3)(κ₁)`.
  - For every `y < κ₁`, `(z · z)(y) = y`, so `z(z(y)) = (z · z)(z(y)) = ((z · z) · z)(y) = (num 3)(y) < (num 3)(κ₁) = γ 3`.
  - Since `κ₁ < κ₂ = (z · z)(κ₁)`, strict monotonicity of `num 3` gives `γ 3 = (num 3)(κ₁) < (num 3)((z · z)(κ₁)) = (z · z)(z(κ₁)) = (z · z)(κ₂) = κ₃`.
  - If `sup_{y < κ₁} z(y) = κ₂`, then (i) every `α < κ₂` lies below some `z(y)` (`y < κ₁`), giving `z(α) < z(z(y)) < γ 3`; yet (ii) transferring `∀ x < κ₂, ∃ y < κ₁, x < z(y)` by `Strong.form z.prop` yields `∀ x < κ₃, ∃ α < κ₂, x < (z · z)(α)`. Plugging `x = γ 3 < κ₃` yields `α < κ₂` with `γ 3 < (z · z)(α) ≤ z(α)`, contradiction.

- **Shared threshold `μ` below `γ 3`**:
  For `x < μ`, minimality of `μ` gives `y < κ₁` with `x < z(y)`, so `(z · z)(x) ≤ z(x) < z(z(y)) < γ 3`.
  For `x ≥ μ`, transferring `∀ y < κ₁, z(y) ≤ μ` by `Strong.form (z · z).prop` gives `∀ y < κ₂, (num 3)(y) ≤ (z · z)(μ)`; evaluating at `y = κ₁ < κ₂` gives `γ 3 = (num 3)(κ₁) ≤ (z · z)(μ) ≤ (z · z)(x) ≤ z(x)`.

---

## 3. Scope, Limitations, and Next Step

- **Scope limitation (stated plainly)**: Cross-rank invariance of `Atlas z n` is proved here only for **`n ≤ 3`** (numerals `1..8`, cap `γ 3`), whereas full `RECOVER` via Dot's `atlas_iff` requires `Atlas z n = Atlas z' n` for **all `n : ℕ`**. The general laws (`app_le_of_le`, `self_app_le`, `self_app_eq_iff_mem_range`, `discontinuous_at_kappa_one`) hold for **all** strong movers at **all** limit ranks with no finiteness restriction, and already eliminate both the naive ordering ambiguity `(z · z)(x) vs z(x)` and the cap-crossing ambiguity `(z · z)(x) < γ 3 ≤ z(x)` at `n = 3`.
- **Immediate pickup**: Once server swap contention clears, re-run:
  ```bash
  /srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverSelfAppAtlas.lean
  ```
  fix any minor tactic/API mismatches if present, paste the verbatim `#print axioms` output into this memo, and upgrade the grades from `[hand]` to `[lane]`.
- **Next mathematical step for RECOVER (`n = 4` and general `n`)**: Check whether the same `Strong.form` + `app_le_of_le` + discontinuity-threshold machinery determines `Atlas z 4` (16 numerals, cap `γ 4`), or whether `n = 4` exposes the first mover-dependent order/threshold relation between non-left-applications (e.g., `num 1..15` across the gaps below `γ 4`).
