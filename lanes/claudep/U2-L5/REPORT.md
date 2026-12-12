# U2-L5 — LU-C-L5 in general, kernel-checked (2026-12-12)

## Result

LU-C-L5 (*Pumping for natural matrices*, C-R07 §2) is formalized in general and compiles.
The stop rule ("stop after the theorem compiles") is met; nothing else was attempted.

New file (the only file written under `lean/`):
`lean/LogicUnity/Lanes/FableC1/Pumping.lean` (363 lines, no `sorry`, no `native_decide`,
no new axioms). No existing file was edited; the module is **not** imported from
`lean/LogicUnity.lean` — the parent session should add
`import LogicUnity.Lanes.FableC1.Pumping` there if it wants it in the default target.

Hypotheses were checked against the `CONJECTURES.md` entry and C-R07 §2: non-negative
integer `(d+1)×(d+1)` matrix, `A[1][1] ≥ 1` (0-indexed: `A 0 0`), last row `(0,…,0,1)`,
`n ≥ d − 1`, `c = lcm(1..d−1)`. The brief's statement and the entry agree.

## Exact statements (Lean-checked)

```lean
-- LU-C-L5 over ℕ, any c divisible by 1, …, d−1
theorem pumping_nat {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last d) j = if j = Fin.last d then 1 else 0)
    {c : ℕ} (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) {n : ℕ} (hn : d - 1 ≤ n)
    (i j : Fin (d + 1)) : (A ^ n) i j ≤ (A ^ (n + c)) i j

-- LU-C-L5 exactly as in the entry: c = lcm(1..d−1)
theorem pumping_nat_lcm {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)
    (h00 : 1 ≤ A 0 0) (hbot : ∀ j, A (Fin.last d) j = if j = Fin.last d then 1 else 0)
    {n : ℕ} (hn : d - 1 ≤ n) (i j : Fin (d + 1)) :
    (A ^ n) i j ≤ (A ^ (n + (Finset.Icc 1 (d - 1)).lcm id)) i j

-- the form Track C uses (same hypotheses as `sq_sq_ge_sq_dim3`)
theorem pumping_real {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hnat : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last d) j = if j = Fin.last d then 1 else 0)
    {c : ℕ} (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) {n : ℕ} (hn : d - 1 ≤ n) :
    MatGE (A ^ (n + c)) (A ^ n)

theorem pumping_real_lcm  -- the same with c = (Finset.Icc 1 (d - 1)).lcm id

-- sanity: the old d = 3 instance, now a corollary (statement identical to `sq_sq_ge_sq_dim3`)
theorem sq_sq_ge_sq_dim3' {A : Matrix (Fin 4) (Fin 4) ℝ} … : MatGE ((A * A) * (A * A)) (A * A)
```

`(Finset.Icc 1 (d-1)).lcm id` is `1` for `d ≤ 1` (empty lcm) and for `d = 2`, matching the
entry's "c = 1 for d ≤ 2".

Two general lemmas carry the proof (any `Fintype ι`, entries in `ℕ`):

```lean
-- colRestrict A T := A with the columns outside T zeroed
theorem pump_colRestrict (A : Matrix ι ι ℕ) :
    ∀ (m : ℕ) (T : Finset ι), T.card = m → ∀ c : ℕ, (∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → ℓ ∣ c) →
      ∀ i ∈ T, ∀ n, m ≤ n → ∀ j,
        (colRestrict A T ^ n) i j ≤ (colRestrict A T ^ (n + c)) i j

theorem pow_add_ge_of_monotone_rows (A : Matrix ι ι ℕ) (P : Finset ι)
    (hP : ∀ p ∈ P, ∀ n j, (A ^ n) p j ≤ (A ^ (n + 1)) p j)
    (c : ℕ) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ Pᶜ.card → ℓ ∣ c) (n : ℕ) (hn : Pᶜ.card ≤ n)
    (i j : ι) : (A ^ n) i j ≤ (A ^ (n + c)) i j
```

Not separately compiled (reading of the statement above, `P = ∅`): every natural `N×N`
matrix satisfies `A^(n+c) ≥ A^n` for `n ≥ N` when `1, …, N` divide `c`, with no
assumption on loops or rows.

## Proof route (differs from the hand proof)

No walks. The injection is replaced by the renewal identity
`(X + E)^(n+1) = X^(n+1) + ∑_{r ≤ n} X^r · E · (X + E)^(n−r)` (`add_pow_succ_renewal`, any
semiring), used twice:

1. `pump_colRestrict`, induction on `|T|`, split at the **first return to the start
   state** `i` (`E` = column `i`). Never returning: walk lives in `T \ {i}`, induction.
   First return of length `r ≤ |T|`: `r ∣ c`, and a closed walk of weight ≥ 1 gives
   `R^c i i ≥ 1`. First return longer than `|T|`: pumped inside `T \ {i}` by induction.
   The three classes land in disjoint index ranges of the renewal sum for `n + c`
   (`r ≤ m` stays, `r > m` moves to `r + c`).
2. `pow_add_ge_of_monotone_rows`, split at the **first visit to `{0, d}`** (`E` = those two
   columns). Rows `0` and `d` of `A^n` are nondecreasing in `n` (loop of weight ≥ 1;
   absorbing row), the rest is step 1 with `T` = the `d − 1` middle states.

The hand proof pumps the first repeated vertex; this one pumps at the start vertex. Both
give the same statement; the hand proof's injectivity claim was not formalized as such.

## Build and axioms

```
cd projects/logic-unity/lean && lake build LogicUnity.Lanes.FableC1.Pumping
```

`Build completed successfully (2978 jobs)`, no errors, no warnings from the new file.
`#print axioms` (at the end of the file) for `pump_colRestrict`, `pumping_nat`,
`pumping_nat_lcm`, `pumping_real`, `pumping_real_lcm`, `sq_sq_ge_sq_dim3'`:
`[propext, Classical.choice, Quot.sound]` each.

## Text changes for `CONJECTURES.md` (not applied — outside this session's write scope)

**LU-C-L5** — change the grade and replace the status line:

> **LU-C-L5** — KERNEL-CHECKED (Lean 4, standard axioms), 2026-12-12 (claudep U2-L5);
> PROVED by hand 2026-12-09 (C-R07). *Pumping for natural matrices.*
> For a (d+1)×(d+1) non-negative integer matrix A with A[1][1] ≥ 1 and last row (0,…,0,1):
> A^(n+c) ≥ Aⁿ entrywise for n ≥ d − 1, c = lcm(1..d−1). EXECUTED on 110,149 random
> instances; the period is needed (swap of two states).
> Status 2026-12-12 (claudep U2-L5): the general statement is kernel-checked:
> `pumping_nat_lcm` (entries in ℕ), `pumping_real_lcm` (real matrices with natural
> entries, `MatGE`), in `Lanes/FableC1/Pumping.lean`; any `c` divisible by 1, …, d−1 works
> (`pumping_nat`, `pumping_real`). The Lean proof is not the walk injection: it splits at
> the first return to the start state (`pump_colRestrict`) and at the first visit to
> states 1 and d+1 (`pow_add_ge_of_monotone_rows`). `sq_sq_ge_sq_dim3` is recovered as
> `sq_sq_ge_sq_dim3'`.

**LU-C-T7** — append a status line (statement unchanged):

> Status 2026-12-12 (claudep U2-L5): no hand-only lemma remains under Theorem N. LU-C-L5
> is kernel-checked in general (`pumping_real`); the theorem itself was already
> kernel-checked for d ≤ 3 (`dim2_natural`, `target_dim2General`, `dim3_natural`,
> LU-C-K5), through the instances `A·A ≥ A` and `A⁴ ≥ A²` of L5.

**LU-C-K5** (optional, one clause): "LU-C-L5 in general is not formalized" →
"LU-C-L5 in general: kernel-checked 2026-12-12, see its entry."

**LU-C-K4** lists LU-C-L5 under "Not formalized" as of 2026-12-09; it is a dated record,
so either leave it or add "(LU-C-L5: since kernel-checked, see its entry)".

## What failed

Nothing mathematical. Three compile errors on the first build, all local (a `<`/`≤`
`trans`, a missing `card_pos` fact for `d = 0`, and `Matrix.of` blocking `map_pow`); fixed
on the second build.

## Left in place / not done

- `LogicUnity.lean` not edited (import line above is for the parent).
- `CONJECTURES.md`, `lean/README.md` not edited.
- `dim3_natural` still calls the old `sq_sq_ge_sq_dim3`; not rewired (existing file).

## Single next step

State Theorem N for arbitrary dimension as a certificate reduction, using `pumping_real`
with `no_strict_of_cert`: *if* `◁ p xⁿ q ▷ →⁺ ◁ p x^(n+c) q ▷` is a derivation using all
eleven rules with `n ≥ d − 1` and `1, …, d−1 ∣ c`, then no natural interpretation of
dimension `d` has a strict rule. Then look for the certificate for `d = 4` (`n ≥ 3`,
`6 ∣ c`, e.g. `◁t1³▷ →⁺ ◁t1⁹▷`). Not checked: whether such a derivation exists — that is
a search, not a proof step, and it is the only thing standing between the present state
and Theorem N in dimension 4.
