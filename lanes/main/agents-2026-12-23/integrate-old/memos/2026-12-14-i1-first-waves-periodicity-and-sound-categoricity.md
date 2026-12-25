## Disposition

- **Date:** 2026-12-14 · **Harness:** Claude Code main thread · **Result:** accepted as paper results on the reflection diagram (the external agent's line); recorded, not acted on here
- Not checked here. Claims: the sweep's periodicity candidate (ρω, ρω·2, ρω·3) is excluded by the Lean bound `nonterminal_roof_bound`; the first candidate is (θ, θ·2, θ·3), θ = ω^(ω+ω). Soundness-only categoricity fails on [0, ρω] (two sound systems with different least realizations); "self-complete" systems (S = Diag(S)) are categorical on [0, θ+θ]. Relevant to components 3 and 9; left for whoever works on the reflection diagram.

---

# Blocks 1b & 2a: Refuting the `ρω` 5-Entry Translation & Categoricity of Self-Complete `Sys` on the First Waves

- **Date:** 2026-12-14
- **Project:** `projects/logic-unity`
- **Role:** referee | counterexample | strategy-brief
- **Targets examined:** `tracks/A-reflection-algebra/notes/drafts/I1-REGIMES-SWEEP-draft.md` Blocks 1b & 2a (`6480888`), `tracks/A-reflection-algebra/notes/I1-CANONICAL-FINITE-WAVES.md` (`4b93d4b`)
- **Status grade of claims below:** `PROVED` (hand proof from cited Lean/paper results) | `REFUTED` (explicit counterexamples to Block 1b's `ρω` target and Block 2a's soundness-only categoricity)

## Summary (max 5 bullets)
- **Block 1b (`a = ρω, e = ρω·2, c = ρω·3`) is `REFUTED` (`PROVED`):** Any 5-entry fact with `a < e < c` is nonterminal (`length > step + 1`), so it is already excluded by the Lean-proved bound `nonterminal_roof_bound` (`a ≥ θ := ω^(ω+ω)`, `c > θ + θ`, whereas `ρω·3 = ω^(ω+1)·3 ≪ θ`).
- **Exact first-order sentence killing the `ρω` translation (`PROVED`):** Let `R(x) ≡ ∃ y, z, row([y, z, x], 2)` (3-entry step-2 roofs). The formula `ψ₁(x) := "x is the least limit point of R"` is **true** at `a = ρω` in the source `[0, ρω·2]` and **false** at `f(a) = ρω·2` in the target `[0, ρω·3]`. Iterating the Cantor–Bendixson derivatives `R^(k)` (starting at `ω^(ω+k)`) recovers the exact `θ = ω^(ω+ω)` barrier; the **true first candidate** for Block 1b's periodicity test is `(a = θ, e = θ·2, c = θ·3)`.
- **Terminal waves continue past `ρω` (`PROVED`):** By the same Feferman–Vaught finite-sum argument as in `I1-CANONICAL-FINITE-WAVES.md`, fixing `[0, ρω]` pointwise yields terminal waves `s_{ω+n} = ρω + ρ(2n-1) ↦ d_{ω+n} = ρω + ρ(2n)` (with a single skipped roof at `ρω`, and at each limit multiple `ρ·λ < θ`).
- **Block 2a (soundness-only categoricity) is `REFUTED` on `[0, ρω]` (`PROVED`):** Soundness alone ("every fact in `S` is witnessed by an elementary pinned map of `S`'s own capped views") does **not** preserve least realizations on `[0, ρω]`:
  1. **Wave-shifted sound `Sys` `S₁`:** placing waves at `(ρ(3n-1), ρ(3n))` instead of `(ρ(2n-1), ρ(2n))` is sound (since `ρ·2 ≡ ρ·3` in pure order) but shifts the least realization of `[x₀, x₁, x₂]/2` from `(ρ, ρ+1, ρ·2)` to `(ρ·2, ρ·2+1, ρ·3)`.
  2. **Step-truncated sound `Sys` `S₂`:** keeping only step-2 rows in `D ↾ [0, ρω]` is sound yet fails to realize any step-3 pattern, breaking even abstract core isomorphism.
- **Exact categoricity criterion on `[0, ρω]` and `[0, θ+θ]` (`PROVED`):** Replacing "largest `Sys`" (which fails in A-R991) and "sound `Sys`" (which fails above) with **self-complete `Sys`** (`S = Diag(S)`: a fact holds in `S` *iff* witnessed by an elementary pinned map of `S`'s own capped views) yields **unique categoricity** (`S = D`) on `[0, ρω]` — and throughout `[0, θ+θ]`, because all facts below `θ+θ` are terminal and masked at their own cap, making `S = Diag(S)` a well-founded recursion on the roof. The first possible split is at the first nonterminal/step-1 roof above `θ+θ`.

## Details & Exact Citations

### 1. Block 1b: Why `(ρω, ρω·2, ρω·3)` fails, and the true periodicity test at `θ = ω^(ω+ω)`

`I1-REGIMES-SWEEP-draft.md` Block 1b proposed testing the translation `f(x) = x` (`x < ρω`), `f(ρω + η) = ρω·2 + η` as a 5-entry fact with `a = ρω`, `e = ρω·2`, `c = ρω·3`.

1. **Immediate obstruction from Lean (`I1-CANONICAL-FINITE-WAVES.md`, "A stronger checked exclusion for nonterminal rows"):**
   A 5-entry row with `a < e < c` cannot be terminal (a terminal 5-entry row has step `l = 4`, where `a = e`). Hence `nonterminal_roof_bound` applies and forces `a ≥ θ = ω^(ω+ω)` and `c > θ + θ`. Since `ρω·3 = ω^(ω+1)·3 < ω^(ω+ω) = θ`, no such fact can exist.
2. **Exact killing FO sentence:**
   In `D ↾ [0, ρω·3]`, let `R(x) ≡ ∃ y, z, row([y, z, x], 2)`. Below `ρω`, `R` holds at `d_n = ρ·2n` (`n ≥ 1`), which is cofinal in `ρω` of order type `ω`. Define the first-order formula:
   $$\psi_1(x) \;\equiv\; \big(\forall u < x\,\exists v\,(u < v < x \land R(v))\big) \;\land\; \big(\forall w < x\,\exists u < w\,\forall v\,(u < v < w \to \neg R(v))\big).$$
   Then `(D ↾^{hi} ρω·2) ⊨ ψ₁(ρω)` (since `ρω` is the *least* limit point of `R`), whereas `(D ↾^{hi} ρω·3) ⊨ ¬ψ₁(ρω·2)` (since `ρω < ρω·2` is already a limit point of `R`).
3. **Generalization to `θ = ω^(ω+ω)`:**
   Defining the `k`-th Cantor–Bendixson derivative `R^(k)` inductively by FO formulas (`R^(0) = R`, `R^(k+1)(x) ≡ x` is a limit point of `R^(k)`), the least point of `R^(k)` is `ρ·ω^k = ω^(ω+k)`. Any elementary map moving `a ↦ b` (`a < b`) must have `a` above the least point of `R^(k)` for every finite `k`, forcing `a ≥ sup_k ω^(ω+k) = ω^(ω+ω) = θ`.
   At `a = θ`, `e = θ·2`, `c = θ·3`, the `( <, R )`-reduct has order type `ω^ω` on each block `[0, θ)`, `[θ, θ·2)`, `[θ·2, θ·3)`, so **no** finite-derivative sentence on `R` alone kills it. Thus `(θ, θ·2, θ·3)` is the sharp first test case for Block 1b.

### 2. Block 2a: Soundness vs. Self-Completeness on `[0, ρω]`

Let `S` be a system of facts on `[0, ρω]`. Call `S` **sound** if every `(r, l) ∈ S` is witnessed by an elementary pinned map of `S`'s own capped views, and **self-complete** if `(r, l) ∈ S` **iff** it is witnessed by an elementary pinned map of `S`'s own capped views (`S = Diag(S)`).

- **Soundness is too weak (`REFUTED`):**
  - *Counterexample 1 (`S₁`, wave shift):* Define `S₁` to have terminal rows `[ρ(3n-1), x₁, …, x_{l-1}, ρ(3n)]/l` (`l ≥ 2`, `n ≥ 1`). For each `n`, the pure-order final intervals `(ρ(3n-3), ρ(3n-1)]` and `(ρ(3n-3), ρ(3n)]` have order types `ρ·2` and `ρ·3`, which are elementarily equivalent (congruent mod `ω^k` for all `k`). Thus `S₁` is sound, has arbitrarily long waves, and realizes the same abstract patterns as `D`, yet its pointwise least realization of `[x₀, x₁, x₂]/2` is `(ρ·2, ρ·2+1, ρ·3) ≠ (ρ, ρ+1, ρ·2)`.
  - *Counterexample 2 (`S₂`, step truncation):* Restrict `D ↾ [0, ρω]` to `l = 2` only. Every remaining witness map `[0, s_n] → [0, d_n]` is still elementary for `S₂`'s capped views, so `S₂` is sound, yet `S₂` omits all `l ≥ 3` patterns (failing even abstract core invariance).
- **Self-completeness restores unique categoricity (`PROVED` on `[0, ρω]` and `[0, θ+θ]`):**
  By induction on the roof `c ≤ ρω`: the necessity argument of `I1-CANONICAL-FINITE-WAVES.md` uses only soundness and the already-determined structure below `d_{n-1}` (ruling out any fact with roof in `(d_{n-1}, d_n)` and any nonterminal/step-1 fact at `d_n`). Completeness then forces *every* terminal fact `[s_n, x₁, …, x_{l-1}, d_n]/l` (`l ≥ 2`) to belong to `S`. Hence `S = D` uniquely on `[0, ρω]`.
  More generally, for every roof `c ≤ θ + θ`, `nonterminal_roof_bound` (which uses only soundness!) rules out all step-1 facts, so every fact at roof `c` is masked in the high view at `c`. Thus `Diag(S)` at roof `c` depends **strictly** on `S ↾ [0, c)`, making `S = Diag(S)` a deterministic transfinite recursion with a **unique** solution on `[0, θ + θ]`.

## Artifacts Created (if any)
- None (pure analytical proof + counterexamples).

## Concrete Next Question for Local Harness
- At the first non-excluded candidate `(a = θ, e = θ·2, c = θ·3)` with `θ = ω^(ω+ω)`, does the translation `x ↦ x` (`x < θ`), `θ + η ↦ θ·2 + η` survive all first-order sentences of `(D ↾^{hi} θ·2)` vs `(D ↾^{hi} θ·3)` (giving the first nonterminal/step-1 wave right above `θ + θ`), or does a non-`R` relation (e.g., higher-step rows or a new terminal wave at `θ`) break it?
