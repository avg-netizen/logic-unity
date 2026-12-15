# F6 — the nest lemma, toward B(1) > ε_ω: REPORT

2026-12-15 · Fable 5.2 via claudep, round F6.

**Outcome.** Task 1 (nest lemma) is **proved in Lean**. Task 2 (depth bound) is proved only at
depth 1 and is **blocked at depth 2**; I stopped there, as the halting rule says. Task 3 is
therefore **conditional**: `ε_ω < B(1)` is a Lean theorem *with the depth bound as its
hypothesis*. `B(1) > ε_ω` is **not** established, and σ = ε_ω is **not** ruled out in Lean.
What is unconditional and new: nests of every finite depth exist below `B(1)`, and
`⨆ₖ T(k) < B(1)` for the least nest tops `T(k)`, with `ε₀·(ω+1) ≤ T(0) < T(1) < …`.

Grades: **[Lean]** compiled here, no `sorry`, no `native_decide`, axioms
`propext, Classical.choice, Quot.sound`. **[paper]** argument written here, not formalized.
**[conj.]** not established.

## 1. File and build

| file | lines | build |
|---|---|---|
| `lean/LogicUnity/CrossRepo/RnNestLemma.lean` | 432 | `lake build LogicUnity.CrossRepo.RnNestLemma` — ok (3688 jobs) |

18 `#print axioms` lines at the end of the file, all `[propext, Classical.choice, Quot.sound]`.
No `sorry`, `native_decide` or `axiom`. No existing file edited. Imports
`RnSigmaExactLower` and `RnFirstPairWitness`.

## 2. Definitions (namespace `LogicUnity.CrossRepo.RnNest`)

A **depth-`k` nest above `u`** is a labelling `x : ℕ → Ord` of `2k` points, pair `j` being
`(c_j, b_j) = (x (2j), x (2j+1))`:

```
u < x 0 < x 2 < … < x (2k-2) < x (2k-1) < … < x 3 < x 1,     x (2j) <₂ x (2j+1)  (j < k)
```

```lean
def NestOn (rows : Rows) (k : ℕ) (u : Ord) (x : ℕ → Ord) : Prop :=
  (∀ j < k, rows 2 (x (2*j)) (x (2*j+1)) ∧ x (2*j) < x (2*j+1) ∧ u < x (2*j)) ∧
    ∀ j < k - 1, x (2*j) < x (2*j+2) ∧ x (2*j+3) < x (2*j+1)
def NestIn (rows : Rows) (k : ℕ) (u β : Ord) : Prop :=
  ∃ x : ℕ → Ord, (∀ i < 2*k, x i < β) ∧ NestOn rows k u x
def DepthBound (rows : Rows) (E : ℕ → Ord) : Prop :=
  ∀ k u x, NestOn rows (k+1) u x → E k ≤ x 1
noncomputable def nestTop (rows : Rows) (k : ℕ) : Ord :=      -- T(k)
  sInf {t | ∃ u x, NestOn rows (k+1) u x ∧ x 1 = t}
```

So pair `j+1` lies strictly inside pair `j`; `x 0` is the outermost source, `x 1` the top.
Indexing: the brief's "depth-k nest has top ≥ ε_{k−1}" is `DepthBound rows (fun k => ε_ k)`
(depth `k+1`, bound `ε_k`).

## 3. Lean results (all for `hR : presents (· ≤ 2) false rows`)

### 3a. Task 1 — the nest lemma [Lean], no ordinal arithmetic

```lean
theorem NestIn.reflect (hR) (hab : rows 1 a b) (hu : u < a) (h : NestIn rows k u b) :
    NestIn rows k u a                                        -- Σ₁
theorem NestIn.lift (hR) (hab : rows 2 a b) (h : ∀ u < a, NestIn rows k u a) :
    ∀ u < b, NestIn rows k u b                               -- Π₂
theorem nest_lemma (hR) (hcb : c < b) (h2 : rows 2 c b) (h1 : rows 1 c (b + 1)) :
    ∀ k, (∀ u < c, NestIn rows k u c) ∧ (∀ u < b, NestIn rows k u b)
theorem nest_inside (hR) hcb h2 h1 (k : ℕ) : NestIn rows k c b
theorem nest_outer (hR) hcb h2 h1 (hu : u < c) (k : ℕ) :
    ∃ x, NestOn rows (k+1) u x ∧ x 0 = c ∧ x 1 = b
```

In words: **if `c <₂ b` and `c ≤₁ b+1`, then for every `k` depth-`k` nests are cofinal below
`c` and cofinal below `b`**; in particular one sits strictly inside `(c, b)`, so `(c, b)` is
the outer pair of a nest of every depth. Proof: induction on `k`. A depth-`k` nest inside
`(c, b)` together with `(c, b)` is a depth-`(k+1)` nest below `b+1`; `c ≤₁ b+1` reflects it
above any `u < c` (the only use of the `+1`); `c <₂ b` lifts "cofinal below `c`" to "cofinal
below `b`", and `u = c` puts one inside `(c, b)` again. The matrix is built for general `k`
(`nestMat`, `conjRange`), self-contained in the file. No predecessor `r` is needed.

### 3b. Task 2 — depth bound: depth 1 only [Lean]

```lean
theorem depth_one_top (hR) (h : NestOn rows 1 u x) : ε₀ * (ω + 1) ≤ x 1
theorem depth_one_source (hR) (h : NestOn rows 1 u x) : ε₀ * ω ≤ x 0
theorem depthBound_epsilon_zero (hR) (h : NestOn rows 1 u x) : ε_ ((0 : ℕ) : Ord) ≤ x 1
```

These are the first-pair results (`firstPair_eq_of_presents`, A-R1032) restated for nests.

### 3c. Task 3 — conditional on the depth bound [Lean, hypothesis = the missing lemma]

```lean
theorem depthBound_lt_source (hR) (hD : DepthBound rows E) (hrc : r < c) (hcb : c < b)
    (h2 : rows 2 c b) (h1 : rows 1 c (b + 1)) (k : ℕ) : E k < c
theorem exclusion_of_depthBound (hR) (hD : DepthBound rows E) (n : ℕ) (hn : 1 ≤ n) r c b
    (hrc : r < c) (hcb : c < b) (_ : rows 1 r (b + n)) (hc : rows 1 c (b + n))
    (h2 : rows 2 c b) : (⨆ k, E k) ≤ c ∧ (⨆ k, E k) < b
theorem iSup_lt_sibling_one_of_depthBound (hR) (hD : DepthBound rows E) : (⨆ k, E k) < B 1
theorem epsilon_omega_lt_sibling_one_of_depthBound (hR)
    (hD : DepthBound rows (fun k => ε_ (k : Ord))) : ε_ ω < B 1
theorem epsilon_omega_lt_sigma_of_depthBound (hR) (hD : …same…) : ε_ ω < iterationSup
```

`exclusion_of_depthBound` has the shape of hypothesis `hL` of
`RnSigmaExact.iSup_le_iterationSup_of_exclusion` (F4), with `E n := ⨆ₖ E k` for every `n ≥ 1`;
it is slightly stronger (bounds the source `c`, not only `b`). So **(L₁) with `E 1 = ε_ω`
follows from `DepthBound rows (fun k => ε_ k)`**. It gives nothing toward (L_n), n ≥ 2, beyond
the same bound ε_ω: nests only see the `+1`.

### 3d. Unconditional consequences [Lean]

```lean
theorem exists_nest (hR) (k : ℕ) : ∃ u x, NestOn rows (k+1) u x ∧ x 1 < B 1
theorem depthBound_iff (hR) (E) : DepthBound rows E ↔ ∀ k, E k ≤ nestTop rows k
theorem epsilon_mul_le_nestTop_zero (hR) : ε₀ * (ω + 1) ≤ nestTop rows 0
theorem nestTop_lt_succ (hR) (k : ℕ) : nestTop rows k < nestTop rows (k + 1)
theorem iSup_nestTop_lt_sibling_one (hR) : (⨆ k, nestTop rows k) < B 1
theorem nestTop_lt_sibling_one (hR) (k : ℕ) : nestTop rows k < B 1
```

So `B(1) > ⨆ₖ T(k)` holds outright, and the whole of (L₁) is now the single numerical
question **"is `ε_k ≤ T(k)`?"** about the least top of a depth-`(k+1)` nest. This does **not**
improve the numerical Lean bound `ε₀·ω^(ω²·2) ≤ B(1)` of F4: no lower bound on `T(k)` for
`k ≥ 1` is proved beyond `T(k) > T(0) ≥ ε₀·(ω+1)`.

## 4. Where it is blocked, and why

**Blocked step:** `ε_ 1 ≤ nestTop rows 1` (a depth-2 nest has top ≥ ε₁). Not proved; I found
no proof, formal or on paper. Nothing was found false.

What the brief's tools give [paper, not formalized]:

1. `NestOn` is invariant under translation down by a hard wall below `x 0` (`shift_iff`), and
   `x 0 ≤₁ x 1`, so the block law `RnAnFamilyLaws.ge_mul_omega` applies: *if `H` is a hard
   wall and no depth-`k` nest has top ≤ `H`, every depth-`k` nest has `x 0 ≥ H·ω`.* With
   `H = B(0) = ε₀·(ω+1)` this gives only `T(1) > ε₀·ω²`.
2. Hard walls are cofinal below the `≤₁`-root ρ of `x 0` (each `≤₁`-minimal `m < ρ` has
   `lh(m) < ρ`, a hard wall, by `RnKappaIndex`), so ρ is closed under `H ↦ H·ω`.
3. That is **multiplicative** closure. ε₁ needs closure under `α ↦ ω^α`. The shift cannot
   supply it: translation by `H` fixes every point ≥ `H·ω`, so above `H·ω` it says nothing.

How ε₀ was obtained at depth 1 (read from `RnSharpTargetBound`'s header, proof not studied):
not by the shift but by the pure-R₁ calculator — `<₁`-chains of length `n` need a tower
`ω↑↑n`, and the reflect/lift loop puts every chain length below the first pair. The depth-2
analogue needs (i) a family of finite patterns of `<₂`-depth 1 whose least tops are cofinal
in ε₁ and which the reflect/lift loop produces inside any depth-2 nest, and (ii) a
calculator-type lower bound for that family. Neither is in the tree, and I did not identify
the family. So "induction using the hard-wall shift and the first-pair results" does not go
through as planned; the inductive step is a relativized version of the R₁ core theorem.

`T(k) = ε_k·(ω+1)` remains **[conj.]**; it agrees with F4's hand classification (tracking
chain ending `(τ, ω)`, target `c + τ̃`, nesting forcing a smaller ε-number inside) and with
every Lean fact here (`T(k) < B(1)`, `sup ε_k·(ω+1) = ε_ω`), but I did not check it
independently.

## 5. Disagreements with Wilken

None found. No new printed value was consulted in this round (the digest
`I1-WILKEN-LANDMARKS-draft.md` was not read; nothing here depends on it). No Lean statement
contradicts F4's quoted values.

## 6. Not done, housekeeping

- The nest block law of §4.1 was not formalized (it yields only `T(1) > ε₀·ω²`, below the
  existing bound for `B(1)`).
- The nest lemma was proved for linear nests only, not for the full pattern class closed
  under concatenation, `≤₁`-wrap and `<₂`-wrap; the same proof would do it with
  `RnSerialMinima.coverAbove_reflect_below` for Σ₁ and a `Pat2` version of `NestIn.lift`.
- Read only: RULES, F4 report, A-R1065, `RnSigmaExactLower`, `RnWilkenLandmarksSibling`,
  `Patterns.lean`, parts of `RnSigmaOmegaBound`, `RnSerialMinima`, `RnFirstPairMinima`, and
  statement lines of the shift files. `RnWilkenLandmarks.lean` and the shift proofs were not
  read.
- Two shell commands were refused by the permission mode (one touching a path outside the
  project, one compound with a redirect); redone with Read/Grep and a plain `lake build`.
  Nothing deleted, nothing committed, no network use, nothing written outside the two
  listed locations.

## 7. Single next step

Prove **`ε_ 1 ≤ nestTop rows 1`**. Concretely, first by hand with Wilken's calculus: find the
family `P_n` of finite patterns containing `<₂`-pairs only at depth 1 whose least tops are
cofinal in ε₁, and check that `P_{n+1}` arises from `P_n` by one reflect/lift round inside a
`<₂`-pair. Only then formalize (pattern version of `nest_lemma`, then the lower bound for
`P_n`). Do not assume the family is "`≤₁`-chains ending at a `<₂`-source"; that was not
verified.
