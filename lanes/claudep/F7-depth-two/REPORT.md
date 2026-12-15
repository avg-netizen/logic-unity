# F7 — a depth-(k+1) nest has top ≥ ε_k, all k: REPORT

2026-12-15 · Fable 5.2 via claudep, round F7.

**Outcome.** The step blocked in F6 is **proved in Lean, uniformly in k**: every depth-`(k+1)`
nest has source, hence top, at least `ε_k`. So `ε₁ ≤ T(1)`, `ε_k ≤ T(k)` for all `k`, and, with
no hypothesis beyond `presents (· ≤ 2) false rows`, **`ε_ω < B(1)` and `ε_ω < σ`**
(`σ = iterationSup`). In particular σ ≠ ε_ω.

The proof does not go through a relativized R₁ core theorem. It uses no shift theorem, no
calculator and no first-pair value; the case `k = 0` (`ε₀ ≤ c`) comes out of the same argument.

Grades: **[Lean]** compiled here, standard axioms. **[paper]** hand computation, not
formalized. **[conj.]** not established.

## 1. Files and build

| file | lines | build |
|---|---|---|
| `lean/LogicUnity/CrossRepo/RnDepthTwoPatterns.lean` | 400 | ok |
| `lean/LogicUnity/CrossRepo/RnDepthTwoBound.lean` | 296 | ok |

`lake build LogicUnity.CrossRepo.RnDepthTwoBound`: "Build completed successfully (3690 jobs)".
15 `#print axioms` lines at the ends of the files, all `[propext, Classical.choice,
Quot.sound]`. No `sorry`, no `native_decide`. Only import outside the pair: `RnNestLemma` (F6).
No existing file edited.

## 2. The family (task 1)

**Terms.** `t ::= nil | wrap a r | nest j r`. `Cov t u y` ("`t` is covered in `(u, y]`"):

```
Cov nil u y         u ≤ y
Cov (wrap a r) u y  ∃ x z, u < x, x ≤₁ z, Cov a x z, Cov r z y
Cov (nest j r) u y  ∃ c b, u < c, (c, b) outer pair of a depth-(j+1) nest, Cov r b y
```

Only positive information (order, `≤₁`, `<₂`) is recorded. This is why no shift isomorphism is
needed. **Values:** `val nil = 0`, `val (wrap a r) = ω^(val a) + val r`,
`val (nest j r) = ε_j + val r`.

**The family for ε₁** (`<₂`-pairs only at depth 1):

```
P_0 = nest 0 (wrap nil nil)      c' <₂ b' < q                  value ε₀ + 1
P_(n+1) = wrap P_n nil           x with x ≤₁ z, P_n in (x, z]   value ω^(val P_n)
```

The values are ε₀+1, ω^(ε₀+1), ω^(ω^(ε₀+1)), …, cofinal in ε₁ [paper; standard].

**The point `q` after the pair is essential.** Without it the family is
`x_1 <₁ … <₁ x_n <₁ c' <₂ b'`, i.e. "`≤₁`-chains ending at a `<₂`-source". Its value is
`ω^…^ω^ε₀ = ε₀` for every `n`, and `x_i = ε₀·i`, `c' = ε₀·ω`, `b' = ε₀·(ω+1)` realizes all of
them below the first pair's top [paper]. So the caution in the brief and F6 §7 was right: that
family is bounded and would not have worked.

**`P_(n+1)` from `P_n` is one round** [Lean, `pattern_nest_lemma`]. Let `c <₂ b` contain a pair.
If `P_n` is cofinal below `b`, take a copy above `c`, top `z < b`. Then `c ≤₁ z`, so `{c} ∪ P_n`
is a copy of `P_(n+1)` below `b`; `c ≤₁ b` reflects it below `c`, and `c <₂ b` lifts
"cofinal below `c`" to "cofinal below `b`".

**Check against Wilken's calculus** [paper]. `κ_(ε₀·ω) = ε₀·ω²` and
`dp(ε₀·ω) = κ_(ε₀) + dp(ε₀) + κ_1 = ε₀·(ω+1)+1` (Def. 3.43 clause 5, digest §1), so
`x = ε₀·ω²` reaches exactly one point past the pair `(ε₀ω²+ε₀ω, ε₀ω²+ε₀(ω+1))` and covers
`P_1`. The κ-index is `ε₀·ω = ω^(ε₀+1) = val P_1`. For `P_2` the index is `ω^(ε₀·ω) = val P_2`,
and κ is the identity there. The Lean lower bound is `ω^(val a) ≤ x`: sharp at `P_2`, off by a
factor ω at `P_1`. I did not check minimality or go past `P_2`.

**Order of work.** The argument was worked out by hand first, but this section was written
after the Lean proof, not before it as the brief asked.

## 3. Lean results (all for `hR : presents (· ≤ 2) false rows`)

### 3a. Pattern calculus and pattern nest lemma — `RnDepthTwoPatterns`

`Pr rows k c b`: `c <₂ b` proper with a depth-`k` nest strictly inside (so `(c, b)` is the outer
pair of a depth-`(k+1)` nest). `Ex rows Φ`: `Φ u y` is existential with witnesses `≤ y`.
`t.ok k`: all nest generators in `t` have index `< k`.

```lean
theorem Ex.comp  (hA : Ex rows A) (hB : Ex rows B) (hle : ∀ z y, B z y → z ≤ y) :
    Ex rows (fun u y => ∃ z, A u z ∧ B z y)
theorem Ex.reflect (hR) (hΦ : Ex rows Φ) (hab : rows 1 a b) (hu : u < a)
    (h : ∃ y < b, Φ u y) : ∃ y < a, Φ u y                                  -- Σ₁
theorem Ex.lift (hR) (hΦ : Ex rows Φ) (hab : rows 2 a b)
    (h : ∀ u < a, ∃ y < a, Φ u y) : ∀ u < b, ∃ y < b, Φ u y                -- Π₂
theorem Cov.ex (t : Tm) : Ex rows (Cov rows t)
theorem pattern_nest_lemma (hR) (h : Pr rows k c b) : ∀ t : Tm, t.ok k →
    (∀ u < c, ∃ y < c, Cov rows t u y) ∧ (∀ u < b, ∃ y < b, Cov rows t u y)
theorem Pr.of_nestOn (h : NestOn rows (k+1) u x) : Pr rows k (x 0) (x 1)
```

### 3b. The bound — `RnDepthTwoBound`

```lean
theorem exists_term (k : ℕ) : ∀ β < ε_ k, ∃ t : Tm, t.ok k ∧ val t = β
theorem dom (hR) : ∀ v t, val t ≤ v → ∀ u y, Cov rows t u y →
    ∀ β < val t, ∃ s z, val s = β ∧ z < y ∧ Cov rows s u z
theorem rank (hR) : ∀ v t, val t = v → ∀ x y, rows 1 x y → Cov rows t x y → ω ^ v ∣ x
theorem epsilon_dvd_source (hR) (h : Pr rows k c b) : ε_ k ∣ c
theorem epsilon_le_source  (hR) (h : Pr rows k c b) : ε_ k ≤ c
theorem nest_source_ge     (hR) (h : NestOn rows (k+1) u x) : ε_ k ≤ x 0
theorem depthBound_epsilon (hR) : DepthBound rows (fun k => ε_ k)
theorem epsilon_le_nestTop (hR) (k : ℕ) : ε_ k ≤ nestTop rows k
theorem epsilon_one_le_nestTop_one (hR) : ε_ 1 ≤ nestTop rows 1
theorem epsilon_omega_lt_sibling_one (hR) : ε_ ω < B 1
theorem epsilon_omega_lt_sigma (hR) : ε_ ω < RnLimitIterationCode.iterationSup
```

**Proof in words.**

- *`dom`*: a cover of `t` contains, strictly lower, a cover of some term of each smaller value.
  For a `wrap a` head, take `γ < val a` with `β < ω^γ·n`, find a term `c` of value γ inside,
  reflect `wrap c` `n` times below `x`, and recurse on `(wrap c)·n`, whose value is smaller. For
  a `nest j` head, use `exists_term` and the pattern nest lemma for `j`.
- *`rank`*: if `x ≤₁ y` and `t` is covered in `(x, y]`, then for each `β < val t` a term of value
  β is covered strictly below `y`. Reflecting gives `x' < x` cofinally with the same property,
  and `ω^β ∣ x'` by induction. So `ω^(β+1) ∣ x` for all such β.
- *Source bound*: all terms of value `< ε_k` are cofinal below `c`, so `c` is a limit of
  multiples of `ω^β` for every `β < ε_k`, and `ω^(ε_k) = ε_k` divides `c`.

Here the `ω`-power closure that F6 §4 found missing comes from counting: one extra power of ω
per pattern value below `t`.

### 3c. Consequences through F6

`DepthBound` was the only hypothesis of F6's `exclusion_of_depthBound`, so (L₁) holds with
`E 1 = ε_ω`: a pair `c <₂ b` with some `r < c`, `r ≤₁ b+1` and `c ≤₁ b+1` has `⨆ₖ ε_k ≤ c`.
I did not restate this instance as a separate theorem.

## 4. What is not established

- `T(k) = ε_k·(ω+1)` remains **[conj.]** for `k ≥ 1`; only `ε_k ≤ T(k)` is proved.
- No upper bound on `B(1)` or σ was touched. Wilken's `lh(ε_ω) = ε_ω·(ω+1)+1` would put a pair
  of the `B(1)` type at `(ε_ω·ω, ε_ω·(ω+1))` [paper], consistent with `ε_ω < B(1)`.
- Nothing new for (L_n), `n ≥ 2`, beyond the same bound ε_ω: the terms do not use `b + n`.

## 5. Disagreements with Wilken

None found. Printed values used: `κ_(ε₀·ω)`, `dp(ε₀)` and `lh(ε_ω)`, read from the digest (which
lists two routes for the first two and for `lh(ε_ω)` a computation plus the p. 20 statement).
The PDF itself was not opened this round.

## 6. Housekeeping

- Two compound shell commands were refused by the permission mode; redone with Grep and Glob.
- Nothing deleted, nothing committed, no network use.
- Written: the two Lean files and this report.

## 7. Single next step

**(L₂):** find the lower bound that `c <₂ b` with `c ≤₁ b + 2` forces beyond ε_ω. Concretely,
add a generator for the pattern "`c <₂ b`, `c ≤₁ b+1`" (value at least ε_ω by this round), check
by hand with Wilken's calculus what its nests give, and rerun `pattern_nest_lemma` / `dom` /
`rank` with it. `dom` needs only that every smaller value is covered below the generator's
source, so the Lean files should extend without a new idea at that point [conj.].
