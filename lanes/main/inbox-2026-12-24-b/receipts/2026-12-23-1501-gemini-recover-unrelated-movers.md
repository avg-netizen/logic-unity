## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** integrated by Codex on 2026-12-23 (`lanes/main/inbox-2026-12-23/`). It stayed in the inbox because claims were open. Those claims are stale now, and the inbox Lean still matches the hash Codex recorded. Moved without further change.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# RECOVER for Unrelated Movers: Universal Adjoint Comparison Law and Complete Atlas Invariance Through `n = 4`

- **Date:** 2026-12-23
- **Target:** `BLOCKED-OPUS56.md` #12 / `ROADMAP.md` Queue target `RECOVER` (components 2 and 12)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1501-gemini-recover-unrelated-movers.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUnrelatedMovers.lean` (module `LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers`, 2,402 lines, compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, zero `sorry`, zero `native_decide`, zero warnings)

---

## Scope and Plain-Language Limitation

Full `RECOVER` for unrelated movers asks for `GraphAgeTransfer (actualCore z).act (actualCore z').act` across arbitrary limit ranks `o, o'` and unrelated strong movers `z : Self ho`, `z' : Self ho'`, which by `DotRecoverFullOrbitAtlas.atlas_iff` is equivalent to `∀ n : ℕ, Atlas z n ⊆ Atlas z' n` (equivalently `Atlas z n = Atlas z' n` for all `n`).

This deliverable **does not** settle all `n : ℕ`. What it **does** prove (all **Lean-checked**) is:

1. **General Adjoint Comparison Law** for arbitrary strong movers `a, b : Self ho` (no relatedness assumption, valid for all `v, x : Set.Iio o`), turning the unchecked hand note in `agents-2026-12-23/recover-pair/NOTE.md` into a complete, reusable machine-checked library.
2. **Universal Discontinuity, Exact Cap `γ 4 = κ₃`, and Off-Range Gap Below `μ`** for every strong mover `z : Self ho`.
3. **Complete Cross-Rank Unrelated-Mover Atlas Invariance for `n = 0, 1, 2, 3, 4`**, pushing past the earlier uncompiled draft `GeminiRecoverSelfAppAtlas.lean` (which stopped at `n ≤ 3` and stalled under swap contention) to full `n = 4` (16 numerals, 8 regions) with exact cardinalities `2, 3, 4, 7, 8`.

For `n ≥ 5`, `Atlas z n = Atlas z' n` remains **open** (see Section 5 below for the exact obstruction and next step).

---

## 1. Universal Adjoint Comparison Law (`UniversalAdjointLaws`)

Every claim in this section is **Lean-checked** for arbitrary `o : Ordinal.{u}`, `ho : IsSuccPrelimit o`, and arbitrary strong movers `a, b, z : Self ho`.

Define the lower adjoint `adj b x := min {u : Set.Iio o | x ≤ b(u)}` (well-defined because `x ≤ b(x)` by `StrictMono.le_apply`).

| Theorem | Statement | Grade |
|---|---|---|
| `adj_le_iff` / `lt_adj_iff` | `b^*(x) ≤ u ↔ x ≤ b(u)` and `u < b^*(x) ↔ b(u) < x` | **Lean-checked** |
| `adj_act` | `b^*(b(u)) = u` | **Lean-checked** |
| `act_adj_eq_iff_mem_range` | `b(b^*(x)) = x ↔ x ∈ range(b)` | **Lean-checked** |
| `act_app_lt_act_iff` | `(a · b)(v) < a(x) ↔ v < a(b^*(x))` | **Lean-checked** |
| `act_app_eq_act_iff` | `(a · b)(v) = a(x) ↔ v = a(b^*(x)) ∧ x ∈ range(b)` | **Lean-checked** |
| `act_lt_act_app_iff` | `a(x) < (a · b)(v) ↔ a(b^*(x)) < v ∨ (v = a(b^*(x)) ∧ x ∉ range(b))` | **Lean-checked** |
| `adj_app_act` | `(a · b)^*(a(x)) = a(b^*(x))` | **Lean-checked** |
| `act_app_lt_self_iff` / `act_app_eq_self_iff` | Specialization `v = x` (resolves `recover-pair/NOTE.md`) | **Lean-checked** |
| `app_le_of_le` | `(∀ u, a(u) ≤ b(u)) → ∀ x, (a · b)(x) ≤ b(x)` | **Lean-checked** |
| `self_app_le` | `(z · z)(x) ≤ z(x)` | **Lean-checked** |
| `self_app_eq_iff_mem_range` | `(z · z)(x) = z(x) ↔ x ∈ range(z)` | **Lean-checked** |
| `self_app_lt_iff_not_mem_range` | `(z · z)(x) < z(x) ↔ x ∉ range(z)` | **Lean-checked** |
| `selfIter_antitone` | Iterated left self-application `z^{[m]}(x)` is antitone in `m` | **Lean-checked** |

**Proof mechanism for `act_app_lt_act_iff`:**
Using `Horizon.Logical.graph_code` on `b` restricted to `V_{b^*(x)}` gives a code `c` for the graph of `b` below `b^*(x)`. The first-order statement that `c` maps levels `< b^*(x)` strictly monotonically below `x` transfers under `a` to `a(c)` mapping levels `< a(b^*(x))` strictly monotonically below `a(x)`. Evaluating at `v < a(b^*(x))` via `a · b` gives `(a · b)(v) < a(x)`. The converse follows immediately from `b(b^*(x)) ≥ x` and `(a · b)(a(b^*(x))) = a(b(b^*(x))) ≥ a(x)`.

---

## 2. Exact `A_5` Table, `γ 4 = κ₃`, Discontinuity at `κ₁`, and Gap Below `μ` (`CriticalAndDiscontinuity`)

Every claim in this section is **Lean-checked** for every strong mover `z : Self ho`.

| Theorem | Statement | Grade |
|---|---|---|
| `a5_eq_value` (private) | Full 32×32 multiplication table of `A_5` (`value 32 a b`) verified by `checkA5All_ok : checkA5All 31 = true := by decide` + strong induction on `32 - a` | **Lean-checked** |
| `gamma_four_eq_k3` | `γ 4 = κ₃ = z(κ₂)` (from `value 32 1 4 = 16` via `agree_mul_four`) | **Lean-checked** |
| `discontinuous_at_kappa_one` | `∃ μ < κ₂, ∀ y < κ₁, z(y) ≤ μ` (via `graph_code` + `Strong.form` on `z` below `κ₁`) | **Lean-checked** |
| `mu` & `mu_lt_k2` / `k1_lt_mu` | Exact threshold `μ := min {α < κ₂ | ∀ y < κ₁, z(y) ≤ α}` satisfies `κ₁ < μ < κ₂` | **Lean-checked** |
| `adj_z_eq_k1_of_mem_Ico` | For `x ∈ [μ, κ₂)`, `z^*(x) = κ₁` | **Lean-checked** |
| `gamma_three_lt_app_mu` | `γ 3 < (num 2)(μ)` (and `act_z_lt_gamma_three_iff` / `act_num_two_lt_gamma_three_iff`: both `z(x) < γ 3` and `(num 2)(x) < γ 3` are equivalent to `x < μ`) | **Lean-checked** |
| `k0_add_k0_lt_k1` (private) | `κ₀ + κ₀ < κ₁` (via `Strong.no_surjection` on `num 2` from `Cut (succ³ κ₀)`) | **Lean-checked** |
| `exists_gap_below_mu` | `∃ x, κ₁ < x ∧ x < μ ∧ ∀ y, z(y) ≠ x` (taking `x = sup_{α < κ₀} z(κ₀ + α)` via `graph_code` + `Strong.form` on `z` below `κ₀`, bounded strictly below `z(κ₀ + κ₀) < μ`) | **Lean-checked** |

---

## 3. Complete Atlas Classification and Invariance for `n = 0, 1, 2, 3, 4` (`AtlasInvarianceThroughFour`)

Using the exact `Letters`, `Signature`, `output`, `sig`, and `Atlas` definitions from `DotRecoverFullOrbitAtlas`, every stage `n ≤ 4` has an explicit, mover- and rank-independent canonical finite atlas `canonicalAtlas0`..`canonicalAtlas4`.

| Theorem | Statement | Grade |
|---|---|---|
| `atlas_eq_canonical0`..`atlas_eq_canonical4` | `Atlas z n = canonicalAtlas{n}` for every `o`, `ho`, `z : Self ho` | **Lean-checked** |
| `atlas_eq_of_le_four` | `∀ {o o'} {ho ho'} (z : Self ho) (z' : Self ho') {n}, n ≤ 4 → Atlas z n = Atlas z' n` | **Lean-checked** |
| `canonicalAtlas0_card`..`canonicalAtlas4_card` | Exact cardinalities: `|Atlas z 0| = 2`, `|Atlas z 1| = 3`, `|Atlas z 2| = 4`, `|Atlas z 3| = 7`, `|Atlas z 4| = 8` | **Lean-checked** |

### Exact 8-Region Decomposition of `Atlas z 4` (Numerals `1..16`, Cap `γ 4 = κ₃`)

Every point `x : Set.Iio o` falls into one of 8 exhaustive, universally inhabited regions:

| Region | Domain | Witness | Live numerals (`< γ 4`) in strict increasing order | Dead (`≥ γ 4`) |
|---|---|---|---|---|
| **R0** | `x < κ₀` | `0` | `{1..16}` (`= x`) | `∅` |
| **R1** | `κ₀ ≤ x < κ₁` | `κ₀` | `{2,4,6,8,10,12,14,16} < {1,5,9,13} < {3,11} < {7}` | `{15}` |
| **R2** | `κ₁ ≤ x < μ`, `x ∈ range(z)` | `κ₁` | `{4,8,12,16} < {1,2,9,10} < {3,5,6}` | `{7,11,13,14,15}` |
| **R3** | `κ₁ ≤ x < μ`, `x ∉ range(z)` | `exists_gap_below_mu z` | `{4,8,12,16} < {2,10} < {1,9} < {6} < {5} < {3}` | `{7,11,13,14,15}` |
| **R4** | `μ ≤ x < κ₂` | `μ` | `{4,8,12,16} < {3} < {2} < {1}` | `{5,6,7,9,10,11,13,14,15}` |
| **R5** | `κ₂ ≤ x < γ 3` | `κ₂` | `{8,16} < {4}` | `{1,2,3,5,6,7,9,10,11,12,13,14,15}` |
| **R6** | `γ 3 ≤ x < γ 4` | `γ 3` | `{16}` | `{1..15}` |
| **R7** | `γ 4 ≤ x` | `γ 4` | `∅` | `{1..16}` |

Two crucial `n = 4` orderings are powered directly by Part 1's `act_app_lt_act_iff`:
- In **R3** (`x ∈ [κ₁, μ) \ range(z)`): `(num 5)(x) = (num 4)(z(x)) < (num 3)(x)` reduces via `num 4 = num 3 · z` to `z(x) < (num 3)(z^*(x)) = z(z(z^*(x)))`, which holds because `x < z(z^*(x))`.
- In **R4** (`x ∈ [μ, κ₂)`): `(num 3)(x) < (num 2)(x) < z(x)` reduces via `z^*(x) = κ₁` to `x < (num 2)(κ₁) = κ₂` and `x < z(κ₁) = κ₂`.

---

## 4. Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUnrelatedMovers.lean
```

Output (exit code 0, zero warnings, zero errors):
```text
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.act_app_lt_act_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.act_app_eq_act_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.act_lt_act_app_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.adj_app_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.self_app_eq_iff_mem_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.self_app_lt_iff_not_mem_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.selfIter_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.gamma_four_eq_k3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.discontinuous_at_kappa_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.gamma_three_lt_app_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.exists_gap_below_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.atlas_eq_of_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.canonicalAtlas0_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.canonicalAtlas1_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.canonicalAtlas2_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.canonicalAtlas3_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers.canonicalAtlas4_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 5. What Remains Open for Full `RECOVER` (`n ≥ 5`, Conjecture / Next Step)

- **Conjecture / Open:** `∀ n : ℕ, Atlas z n = Atlas z' n` for arbitrary unrelated `z, z'`.
- **Why `n = 4` was tractable and what changes at `n ≥ 5` (hand observation):** At `n ≤ 4`, every comparison between numerals below `γ 4 = κ₃` reduces via `A_5` products and a single adjoint `z^*(x)` (plus the single discontinuity threshold `μ = sup_{y < κ₁} z(y)`). Starting at `n = 5` (`γ 5 > κ₃`), iterated discontinuities (such as `sup_{y < κ₂} z(y)` and `sup_{y < κ₁} (num 2)(y)`) and nested range-membership predicates (`x ∈ range(z)`, `x ∈ range(num 2)`, `z^*(x) ∈ range(z)`, etc.) begin to interact. A uniform induction over all `n : ℕ` will likely need an inductive normal-form / tree-of-adjoints representation of finite orbits below `γ n`, built on top of `act_app_lt_act_iff` and `adj_app_act` proved here.
