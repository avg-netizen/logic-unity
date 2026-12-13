# U4-cycles — Theorem N from a cycle of pumped pairs; dimension 4 settled (2026-12-13)

## Result

1. **Step 1 done, Lean-checked.** A cycle of pumped pairs of any length gives Theorem N
   (`theoremN_of_pumpCycle`). The case `k = 1` is exactly `PumpCert`
   (`pumpCycle_one_iff`), and `theoremN_of_pumpCert` is re-derived through it
   (`theoremN_of_pumpCert'`). No extra hypothesis was needed.
2. **Step 2 done, bounded negative (computation, not Lean-checked).** No cycle of pumped
   pairs with `n ≥ 3`, `6 ∣ c` exists among 2,392,617,560 candidate nodes (single-letter
   blocks with sides ≤ 5 and `n ≤ 12`, two-letter blocks with sides ≤ 3, and strings with
   two blocks pumped at once), cycles of every length included. The claim is exact for
   that family: it is a statement about Collatz trajectories, no BFS cap enters. Two
   larger runs did **not** finish and establish nothing about cycles (§3).
3. **Beyond the brief, Lean-checked: Theorem N holds in dimension 4.**
   `theoremN_four : TheoremN 4` (and `dim4_natural`, `theoremN_le_four`) compiles with the
   standard axioms. It does not use a `6 ∣ c` certificate. The period 6 is split: one
   certificate of period 2 and one of period 3 on the same block `f`, with a case
   distinction on the matrix of `f`. The paper check asked for in step 1 is what turned
   this up; see §4. **LU-C-T7 is now proved for `d ≤ 4`.**

Stop rule met (the search budget is spent; accounting in §3). One file under `lean/`
was written, nothing else outside this directory, no existing file edited.

## Files

- `lean/LogicUnity/Lanes/FableC1/TheoremNCycle.lean` (694 lines; the only file under
  `lean/`). Not imported from `lean/LogicUnity.lean`.
- `cycle4_value_search.py` — the cycle search (modes `validate`, `run NAME seconds`).
  `cycle4_search_v1.py` is the first, string-level version (`cycle4_search.py` is the
  same file, kept because two outputs came from it).
- `v2_search_probe.json`, `v2_search_main2.json`, `search_probe.json` — search results.
  `v2_validate_summary.json`, `validate_summary.json` — tool validation.
- `split_certs.py`, `split_certs_summary.json`, `split_certs_paths.json` — the
  period-2 / period-3 certificate search of §4. `gen_cert.py`, `cert71_lean.txt` — the
  certificate pasted into the Lean file. `check_split.py` — numerical check of the
  split lemma. `check_split5.py`, `check_split5b.py`, `e4_scan.py`, `e4b_scan.py` —
  inputs to the next step (dimension 5). `check_table.py`, `count_maps.py` — small
  checks.
- **Oversize, needs a decision:** `cycle_validate.json`, **433 MB**. An early validation
  run of the first script stored every per-rule derivation of 20 dimension-3 cycles.
  It breaks the 1 MB limit of the brief. I did not delete or overwrite it (no-delete
  rule); it is untracked and must not be committed. The same content, trimmed, is
  `validate_summary.json`. `__pycache__/` was also created by Python.

## 1. Step 1: the cycle reduction

### Paper check (done before the Lean)

Let `V(w)` be the corner entry `(0, last)` of the matrix of `w` under a natural
interpretation `I` of dimension `d` that orients all rules weakly. Nodes
`sᵢ = pᵢ uᵢ^{nᵢ} qᵢ`, targets `tᵢ = pᵢ uᵢ^{nᵢ+cᵢ} qᵢ`, edges `sᵢ →* tᵢ₊₁` (indices mod k).

- along an edge, weak orientation gives `V(sᵢ) ≥ V(tᵢ₊₁)`;
- at a node, `pump_corner` gives `V(tᵢ₊₁) ≥ V(sᵢ₊₁)` (this is where `nᵢ ≥ d − 1` and
  `1, …, d − 1 ∣ cᵢ` are used);
- so `V(s₀) ≥ V(s₁) ≥ … ≥ V(s_{k−1}) ≥ V(s₀)`, hence `V ∘ s` is constant on the cycle;
- a strict rule applied on edge `i` gives `V(sᵢ) > V(tᵢ₊₁) ≥ V(sᵢ₊₁) = V(sᵢ)`.

The argument closes with exactly the hypotheses of `theoremN_of_pumpCert`. Two points
about the shape:

- **Edges are `→*`, not `→⁺`.** An edge may be the empty derivation. Nothing is lost
  (the rule condition forces at least eleven steps in total) and something is gained:
  pumping two blocks of one word at once is then a cycle of length 2 with one empty
  edge (`pumpCycle_two_of_double`), and by iteration so is any chain of pumps. This is
  why the search of §3 may include two-block nodes.
- **"Together using all eleven rules"** is: for each rule, some derivation of some edge
  applies it. Different rules may be witnessed on different edges and by different
  derivations of the same edge.

### Exact statements (all Lean-checked)

Namespace `LogicUnity.Lanes.FableC1`; `wpow`, `UsesAllRules`, `PumpCert`, `TheoremN` are
those of `TheoremN.lean`.

```lean
structure PumpNode where
  p : List Sym
  u : List Sym
  q : List Sym
  n : ℕ
  c : ℕ

def PumpNode.src (N : PumpNode) : List Sym := N.p ++ wpow N.u N.n ++ N.q
def PumpNode.tgt (N : PumpNode) : List Sym := N.p ++ wpow N.u (N.n + N.c) ++ N.q
def PumpNode.Admissible (d : ℕ) (N : PumpNode) : Prop :=
  d - 1 ≤ N.n ∧ ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ N.c

/-- A cycle of `k` pumped pairs for dimension `d`. -/
def PumpCycle (d k : ℕ) : Prop :=
  ∃ N : ℕ → PumpNode,
    (∀ i, i < k → (N i).Admissible d) ∧
    (∀ i, i < k → Rewrites (N i).src (N ((i + 1) % k)).tgt) ∧
    (∀ r : Rule, ∃ i, i < k ∧ ∃ m₁ m₂,
      Rewrites (N i).src m₁ ∧ Step r m₁ m₂ ∧ Rewrites m₂ (N ((i + 1) % k)).tgt)

-- THE CYCLE REDUCTION
theorem theoremN_of_pumpCycle {k : ℕ} (h : PumpCycle d k) : TheoremN d

-- k = 1 is the certificate of TheoremN.lean
theorem pumpCycle_one_iff : PumpCycle d 1 ↔ PumpCert d
theorem theoremN_of_pumpCert' (h : PumpCert d) : TheoremN d   -- via the cycle theorem

theorem PumpCycle.mono {d d' k : ℕ} (hd : d' ≤ d) (h : PumpCycle d k) : PumpCycle d' k

-- the combinatorial core
theorem cycle_le (k : ℕ) (f : ℕ → ℝ) (h : ∀ i, i < k → f ((i + 1) % k) ≤ f i) :
    ∀ i j, i < k → j < k → f j ≤ f i

-- stored form: one replayed path per edge; `edge r`, `pos r` locate rule `r`
theorem pumpCycle_of_runs (k : ℕ) (N : ℕ → PumpNode)
    (hadm : ∀ i, i < k → (N i).Admissible d) (path : ℕ → List (Rule × ℕ))
    (hrun : ∀ i, i < k → runDerivation (path i) (N i).src = some (N ((i + 1) % k)).tgt)
    (edge pos : Rule → ℕ) (hedge : ∀ r, edge r < k)
    (hmem : ∀ r, (r, pos r) ∈ path (edge r)) : PumpCycle d k

-- the exact shape a dimension-4 cycle search has to hit
theorem theoremN_four_of_cycle_runs (k : ℕ) (N : ℕ → PumpNode)
    (hn : ∀ i, i < k → 3 ≤ (N i).n) (hc : ∀ i, i < k → 6 ∣ (N i).c)
    (path : ℕ → List (Rule × ℕ)) (hrun : …) (edge pos : Rule → ℕ) (hedge : …) (hmem : …) :
    TheoremN 4

-- two blocks pumped by one derivation
theorem pumpCycle_two_of_double (p u q v r : List Sym) (n c m c' : ℕ)
    (hn : d - 1 ≤ n) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c)
    (hm : d - 1 ≤ m) (hc' : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c')
    (huse : UsesAllRules (p ++ wpow u n ++ q ++ wpow v m ++ r)
      (p ++ wpow u (n + c) ++ q ++ wpow v (m + c') ++ r)) : PumpCycle d 2
theorem theoremN_of_double_pump …  : TheoremN d     -- same hypotheses
```

Nodes are indexed by `ℕ` and only `i < k` matters; `PumpCycle d 0` is false (no edge
can carry a rule), so `0 < k` is not a separate hypothesis.

## 2. Build and axioms

```
cd projects/logic-unity/lean
lake build LogicUnity.Lanes.FableC1.TheoremNCycle
```

`Build completed successfully (2980 jobs)`. `sorry`, `native_decide`, `axiom`: grep
count 0. `#print axioms`:

| declaration | axioms |
|---|---|
| `theoremN_of_pumpCycle`, `cycle_le`, `theoremN_of_pumpCert'`, `theoremN_four_of_cycle_runs`, `theoremN_of_double_pump` | `propext`, `Classical.choice`, `Quot.sound` |
| `PumpCycle.mono`, `pumpCycle_one_iff` | `propext`, `Quot.sound` |
| `pumpCycle_of_runs`, `pumpCycle_two_of_double` | `propext` |
| `pump_colRestrict_three_two`, `pumping_nat_split4`, `pump_corner_split4`, `theoremN_four_of_splitCert` | `propext`, `Classical.choice`, `Quot.sound` |
| **`theoremN_four`**, `theoremN_le_four`, `dim4_natural` | `propext`, `Classical.choice`, `Quot.sound` |
| `splitCert4` | `propext`, `Quot.sound` |
| `cert71_runs` | none |

The new certificate `cert71` is replayed by `decide` (`cert71_runs`, `cert71_mem`), as
`cert31` and `cert73` are in `ProofsReal.lean`.

## 3. Step 2: the dimension-4 cycle search (bounded computation, not Lean-checked)

### Method

A node is `(p, u, n, c, q)` with source `◁p uⁿ q▷` (value `x`) and target
`◁p u^(n+c) q▷` (value `y`). Auxiliary rules preserve the value of a string and dynamic
rules apply the Collatz map `T`, so an edge `src(A) →* tgt(B)` forces `y_B` onto the
`T`-trajectory of `x_A` (`x_A` itself included, since an edge may be empty or use
auxiliary rules only). A cycle of pumped pairs is therefore a cycle of such *value
edges*. This is the trajectory test of U3, applied across nodes.

- **Values, not strings.** `x` and `y` depend on `p` only through the value of `◁p`, and
  on `q` only through its affine map. The search enumerates distinct prefix values and
  distinct suffix maps (53 and 90 at side length ≤ 3, 485 and 966 at ≤ 5, 1,457 and 3,025
  at ≤ 6, against 156, 3,906 and 19,531 words). It covers every string node with sides
  of the stated lengths; counts below are string-level candidate nodes.
- **Stage 1, climbing hits.** Let `G = min ⌊y/x⌋` over the family (`G = 57` here). Round a
  cycle `∏ y_{i+1}/x_i = ∏ y_i/x_i ≥ G^k`, so some edge has `y_{i+1} ≥ G·x_i`. Stage 1
  lists all pairs (start value `x`, target value `z`) with `z` on the trajectory of `x`
  and `z ≥ G·x`. No such pair, no cycle. Vectorised trajectories in `int64` below `2^59`
  (anything larger is redone in Python integers), with a table of trajectory maxima
  below `2^25` to drop trajectories that can no longer reach `G·x`.
- **Stage 2, closure.** Every cycle passes through a climbing hit `A → B` and then stays
  in the forward closure of `B` under value edges. Stage 2 builds that closure (target
  values are decoded back to nodes exactly, in Python integers) and peels nodes without
  successor or predecessor. The remainder is non-empty iff the family has a value cycle.
- **Stage 3, replay.** A value cycle would be decoded to strings and each edge replayed
  with `pump4_search.confirm`; a certificate would then go through
  `theoremN_four_of_cycle_runs`. Never reached in dimension-4 shape.

Two-block nodes `◁p uⁿ q vᵐ r▷ → ◁p u^(n+c) q v^(m+c') r▷`, `(c, c') ≠ (0, 0)`, are
legitimate by `pumpCycle_two_of_double`.

### Validation (outside the budget)

`python3 cycle4_value_search.py validate`, 21 s, dimension-3 shape (`n ≥ 2`,
`c ∈ {2, 4}`; 95,070 candidate nodes in three families, one of them two-block). Compared
with an independent string-level computation (`naive`): `G`, the 7,766 climbing hits and
the 58-value cyclic core all agree; the decoder agrees with enumeration on every target
value; 31 → 283 and 145 → 577 are found as value self-loops, and stage 3 replays 41
certificates on strings, among them `◁t11▷ →⁺ ◁t1111▷` and `◁tffff1▷ →⁺ ◁tffffff1▷`.
`check_table.py`: the maxima table is exact for every `z < 2^14` and on 20,005 samples
below `2^25`.

### Budget

Counted against the twenty minutes (dimension-4 searching, single process, wall clock):

| run | seconds | outcome |
|---|---|---|
| `cycle4_search.py run probe` (first version, sides ≤ 3) | 0.2 | complete, no cycle |
| `cycle4_value_search.py run probe 240` | 28.9 | **complete, no cycle** |
| `split_certs.py 120` (§4) | 23.1 | certificates found |
| `gen_cert.py` (§4) | 1 | certificate written |
| `cycle4_value_search.py run main 640` | 700 (its limit) | **killed, no result** |
| `cycle4_value_search.py run main2 400` | 406.4 | **stage 1 only, no conclusion** |
| `e4_scan.py` (twice), `e4b_scan.py` (next-step input) | 1.3 | none found |
| total | about 1,161 | of 1,200 |

So 1,107 of the 1,161 seconds went to two runs that concluded nothing; the bounded
negative rests on the 28.9 s run.

Not counted: tool validation in dimension-3 shape (about 3.5 minutes in all, plus about
6 minutes lost to an endless loop in the first validation run), `check_table.py`, and the
matrix checks `check_split*.py` (about 30 s), which search nothing.

### Family and outcome of the completed run (`v2_search_probe.json`)

| family | block | sides | n | c | candidate nodes |
|---|---|---|---|---|---|
| p1 | one letter | \|p\|, \|q\| ≤ 5 | 3..12 | 6, 12, 18 | 2,288,525,400 |
| p2 | two letters, primitive | ≤ 3 | 3..8 | 6, 12, 18 | 8,760,960 |
| p3 | two one-letter blocks `u`, `v` | \|p\|, \|q\|, \|r\| ≤ 2 | n, m in 3..6 | (c, c′) ∈ {0, 6, 12}² ∖ (0, 0) | 95,331,200 |
| pooled | | | | | **2,392,617,560** |

Sides are all words up to the stated length (a side may end or begin with the block
letter, so some strings occur with several `n`). At value level: 105,478,540 nodes,
7,519,997 distinct start values, 84,268,066 target values below `2^61`.

- Stage 1: 108,986,528 trajectory steps, 1,138,287 climbing values tested,
  **83,225 climbing hits**.
- Stage 2: 13,219 seeds, closure of 14,477 start values with 57,765 value edges, 15,462
  target values decoded, **cyclic core empty**.

**Bounded negative.** No cycle of pumped pairs, of any length, has all its nodes in
p1 ∪ p2 ∪ p3. It contains the C-R07 §3 range (18,750 nodes, sides ≤ 2, `n ≤ 8`,
`c ∈ {6, 12}`, 32 minutes of capped BFS) and is exact where that was capped. A single
pair is a cycle of length 1, so it also contains U3 stages A, B, C and H, and completes
H (sides of length 5), which U3 left unfinished. It does not contain U3 stages D
(three-letter blocks), E–G and F (`n > 12` or `c > 18`) or I (two-letter blocks with
sides of length 4).

**Observation (bounded).** Unlike single pairs (U3: zero value hits in 77.6 million),
cross-node climbing hits are plentiful, 83,225 here. They do not close up: the value
graph on the closure is acyclic. Climbing is cheap, returning is not.

### The two larger runs

- `main` (single-letter blocks with sides ≤ 6, `n ≤ 12`; two-, three- and four-letter
  blocks; two-block strings; 6.4 × 10¹⁰ candidate nodes): killed at 700 s, nothing
  written. See "What failed".
- `main2` (`v2_search_main2.json`; 29,776,956,780 candidate nodes: single-letter blocks
  with sides ≤ 6, `n = 3..8`, `c ∈ {6, 12}`; two-letter blocks with sides ≤ 5;
  three-letter with sides ≤ 4; four-letter with sides ≤ 3; two-block strings with sides
  ≤ 2 and ≤ 3, 2, 3). Stage 1 completed: 64,097,622 distinct start values,
  1,460,865,196 trajectory steps, **676,957 climbing hits** (largest:
  2³⁰ − 1 → 205,891,132,094,648); 8 trajectories left the `int64` range and were redone
  exactly, no hit among them. Stage 2 ran out of budget while decoding the hit targets
  (pure-Python decoding through the two-block families, 176 s, not finished). **No
  conclusion about cycles from this run.**

## 4. Theorem N in dimension 4 by splitting the period (Lean-checked)

### The argument

The pumping lemma asks for `1, …, d − 1 ∣ c` because a walk among the `d − 1` middle
states of the matrix `A` of the block may close a cycle of any of those lengths. In
dimension 4 there are three middle states, and the two periods can be served by two
different certificates on the same block. Let `A` be `5 × 5` with natural entries,
`A₀₀ ≥ 1`, last row `e₄`.

- **If every middle state lies on a closed walk of length 3**, every diagonal entry of
  `A³` is at least 1 (states `0` and `4` carry loops), so `A^(n+3) ≥ A^n` for all `n ≥ 0`.
- **Otherwise** `A^(n+2) ≥ A^n` for all `n ≥ 3`. A walk that avoids states `0` and `4`
  for three steps returns somewhere. A first return of length 1 or 2 is a closed walk
  whose length divides 2. A first return of length 3 either repeats an intermediate
  state, which again gives a closed walk of length 2 at the start, or runs round all
  three middle states, which puts every middle state on a closed walk of length 3 and
  is the first case.

So for one block word `u`: a derivation `p uⁿ q →⁺ p u^(n+2) q` with `n ≥ 3` and a
derivation `p' u^n' q' →⁺ p' u^(n'+3) q'` (any `n'`), each applying all eleven rules,
give Theorem N in dimension 4. Both exist for `u = f`.

Neither period suffices alone: `check_split.py` finds matrices of the stated shape where
`A^(n+2) ≥ A^n` fails for some `n ≥ 3` (576 of the 524,288 zero-one matrices) and where
`A^(n+3) ≥ A^n` fails; and with `n ≥ 2` in place of `n ≥ 3` the second case fails (3,552
zero-one matrices), so `cert31` (`n = 2`) cannot serve as the period-2 certificate.

### Exact statements (all Lean-checked)

```lean
-- the new matrix lemma: pumping by 2 inside three states
theorem pump_colRestrict_three_two (A : Matrix ι ι ℕ) (T : Finset ι) (hT : T.card = 3)
    (hno : ∃ x ∈ T, (A ^ 3) x x = 0) :
    ∀ i ∈ T, ∀ n, 3 ≤ n → ∀ j,
      (colRestrict A T ^ n) i j ≤ (colRestrict A T ^ (n + 2)) i j

-- `pow_add_ge_of_monotone_rows` with the middle pumping as a hypothesis
theorem pow_add_ge_of_monotone_rows_mid (A : Matrix ι ι ℕ) (P : Finset ι)
    (hP : ∀ p ∈ P, ∀ n j, (A ^ n) p j ≤ (A ^ (n + 1)) p j) (c m : ℕ) (hm : 1 ≤ m)
    (hmid : ∀ i ∈ Pᶜ, ∀ n, m ≤ n → ∀ j,
      (colRestrict A Pᶜ ^ n) i j ≤ (colRestrict A Pᶜ ^ (n + c)) i j)
    (n : ℕ) (hn : m ≤ n) (i j : ι) : (A ^ n) i j ≤ (A ^ (n + c)) i j

-- the dichotomy
theorem pumping_nat_split4 (A : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℕ) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last 4) j = if j = Fin.last 4 then 1 else 0) :
    (∀ n i j, (A ^ n) i j ≤ (A ^ (n + 3)) i j) ∨
      (∀ n, 3 ≤ n → ∀ i j, (A ^ n) i j ≤ (A ^ (n + 2)) i j)

theorem pump_corner_split4 (I : MatrixInterp 4) (hnat : I.IsNatural)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (u : List Sym) :
    (∀ (p q : List Sym) (n : ℕ),
        MatGE (I.eval (p ++ wpow u (n + 3) ++ q)) (I.eval (p ++ wpow u n ++ q))) ∨
      (∀ (p q : List Sym) (n : ℕ), 3 ≤ n →
        MatGE (I.eval (p ++ wpow u (n + 2) ++ q)) (I.eval (p ++ wpow u n ++ q)))

def SplitCert4 : Prop :=
  ∃ u : List Sym,
    (∃ (p q : List Sym) (n : ℕ), 3 ≤ n ∧
      UsesAllRules (p ++ wpow u n ++ q) (p ++ wpow u (n + 2) ++ q)) ∧
    (∃ (p q : List Sym) (n : ℕ),
      UsesAllRules (p ++ wpow u n ++ q) (p ++ wpow u (n + 3) ++ q))

theorem theoremN_four_of_splitCert (h : SplitCert4) : TheoremN 4

theorem splitCert4 : SplitCert4     -- u = f; cert71 (period 2, n = 3), cert73 (period 3, n = 3)

/-- Theorem N in dimension 4. -/
theorem theoremN_four : TheoremN 4
theorem theoremN_le_four {d : ℕ} (hd : d ≤ 4) : TheoremN d
theorem dim4_natural (I : MatrixInterp 4) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r
```

`TheoremN 4` unfolds to: for every `I : MatrixInterp 4` with natural entries and
`1 ≤ I.mat σ 0 0` for all seven symbols, `I.WeaklyOrients → ∀ r, ¬ I.StrictlyOrients r`.
It is the statement of `dim3_natural` with 3 replaced by 4, `h00` kept, no shape
assumption.

### The two certificates

- Period 3: `cert73 : ◁tf³1▷ →⁺ ◁tf⁶1▷` (73 → 577), already in `ProofsReal.lean`
  (`cert73_runs`, `cert73_mem`). Not touched.
- Period 2, `n ≥ 3`: **new**, `cert71 : ◁f³ttt▷ →⁺ ◁f⁵ttt▷` (71 → 263), 79 steps, one
  path through all eleven rules, in `TheoremNCycle.lean`, replayed by `decide`.

How they were found (bounded computation, `split_certs.py`, 23.1 s, counted in the
budget): with `pump4_search.scan`, sides ≤ 3, single-letter blocks,

| kind | n | c | candidates | value hits | derivations found, all with all eleven rules |
|---|---|---|---|---|---|
| period 2 | 3..6 | 2, 4 | 312,500 | 114 | 114, every one on block `f` |
| period 3 | 0..6 | 3 | 546,875 | 312 | 312: 275 on block `f`, 37 on block `t` |
| period 9 | 0..6 | 9 | 546,875 | 0 | — |

and none for two-letter blocks (sides ≤ 2; 54,000 and 108,000 candidates). Again every
value hit was a real derivation using all rules. `f` is the only block with both kinds.

### Numerical check of the lemma (before the Lean; `check_split.py`, 9.5 s)

All 524,288 zero-one matrices of the shape and 900,000 random ones with entries 0..3,
`n ≤ 9`: no violation of the dichotomy.

## What failed and why

- **The large search run (`main`) produced nothing.** It was killed at its 700 s limit
  while sorting the target table. Cause: my collector merged the accumulated start
  values after every chunk once past 60 million, which made the first family take
  616 s instead of about 100 s. Fixed (amortised merge). Those 700 s are counted.
- **The rerun (`main2`) did not finish either.** Collection and stage 1 took 226 s as
  planned; stage 2 then had to decode 676,957 hit targets back to nodes and the
  pure-Python decoder (slowest through the two-block families) did not get through
  them in the remaining 176 s. I sized the run from the probe (83,225 hits, 12 s) and
  underestimated. A vectorised decoder, or decoding only the targets that lie above
  the smallest start that can climb, would fix it; not done, the budget was spent.
- **The first validation run looped forever** (values 1 and 2 alternate, and the loop
  only looked every fourth step). Fixed; cost about six minutes of wall clock outside
  the search budget.
- **`cycle_validate.json` is 433 MB**, see Files.
- Two Lean errors on the first build of the split section (a `rw [Nat.add_comm]` that
  hit `Fin (4 + 1)`, and a `simp [hbot]` that no longer fired once `Fin.last 4` was
  normalised); both fixed by stating the step explicitly. The main lemma
  `pump_colRestrict_three_two` compiled on the first build.
- Three shell commands were refused (a heredoc, a `python3 -c` compound, a `sleep`
  chain); I used script files instead.

## Register text for LU-C-T7

Proposed replacement of the status line (the statement itself is unchanged; its range
grows from `d ≤ 3` to `d ≤ 4`):

> Status 2026-12-13 (claudep U4-cycles): **Theorem N is proved for every dimension
> d ≤ 4**, kernel-checked (Lean 4, standard axioms) in
> `Lanes/FableC1/TheoremNCycle.lean`: `theoremN_four : TheoremN 4`, `dim4_natural`,
> `theoremN_le_four`. Dimension 4 does not use a derivation of period 6. For the block
> `f` there are a derivation of period 2 with n ≥ 3 (`cert71 : ◁f³ttt▷ →⁺ ◁f⁵ttt▷`,
> 71 → 263, new) and one of period 3 (`cert73 : ◁tf³1▷ →⁺ ◁tf⁶1▷`, 73 → 577), each
> applying all eleven rules; and for a 5 × 5 natural matrix A with A₀₀ ≥ 1 and last row
> e₄, either A^(n+3) ≥ Aⁿ for all n, or A^(n+2) ≥ Aⁿ for all n ≥ 3
> (`pumping_nat_split4`). Also kernel-checked: Theorem N in any dimension d follows from
> a cycle of pumped pairs `sᵢ →* pᵢ₊₁ uᵢ₊₁^(nᵢ₊₁+cᵢ₊₁) qᵢ₊₁` with n ≥ d − 1,
> 1, …, d−1 ∣ c, the edges together applying all eleven rules (`theoremN_of_pumpCycle`;
> `PumpCert` is the case k = 1). EXECUTED bounded negative for period 6: no such cycle
> with n ≥ 3, 6 ∣ c among 2.39 × 10⁹ candidate nodes (single-letter blocks, sides ≤ 5,
> n ≤ 12; two-letter blocks, sides ≤ 3; strings with two pumped blocks, sides ≤ 2),
> exact at the level of Collatz trajectories. Dimension 5 is OPEN: periods 2 and 3 on
> `f` leave one support shape of the matrix of `f` (a single 4-cycle on the middle
> states), and no derivation of period 4 or 8 on `f` exists with sides ≤ 3.

Also for the body of LU-C-T7: the certificates are now 47 → 425 (d ≤ 2), 31 → 283
(d ≤ 3), and the pair 71 → 263, 73 → 577 (d = 4).

In the status table of C-R07 §4 the row "natural matrices, dimension ≤ 3" becomes
"dimension ≤ 4", and the open row becomes "dimension ≥ 5".

## Single next step

**Dimension 5 by the same split, starting from the one support shape that survives.**

What is known (paper argument plus numerical check, **not Lean-checked**). In dimension 5
there are four middle states. Take a period-2 and a period-3 certificate on `f`, both
with `n ≥ 4` (they exist: `◁tf⁴1▷ →⁺ ◁tf⁶1▷`, 145 → 577, replayed in validation;
`◁f⁶tt▷ →⁺ ◁f⁹tt▷`, 259 → 2051, in `split_certs_summary.json`). A walk of length ≥ 4
among the middle states that defeats period 2 closes a simple cycle of length 3 or 4;
one that defeats period 3 closes one of length 2 or 4, away from every 3-cycle. Both can
happen only if the support of the 4 × 4 middle block of the matrix of `f` is exactly one
4-cycle, with no middle state on a closed walk of length 2 or 3. `check_split5b.py`:
of 2,400,000 random 6 × 6 matrices of the shape, 740 defeat both periods, and all 740
have that support.

So Theorem N in dimension 5 holds for every interpretation except possibly those where
`f` acts on the middle states as a weighted cyclic shift of order 4. That shape is
killed by any certificate on `f` with `4 ∣ c`, and none exists as a single pair with
sides ≤ 3 (`c = 4`, `n = 0..6`: 109,375 candidates; `c = 8`, `n = 0..6`: 109,375; zero
value hits, bounded computation).

The step, in order:

1. Decide the residual shape by a **boolean support computation**. Weak orientation of
   each rule forces `supp M(rhs) ⊆ supp M(lhs)`. Fix the support of `M(f)` to a 4-cycle
   on the middle states and search the supports of the other six symbols (a SAT
   instance of about 200 variables). Unsatisfiable means dimension 5 is done on paper;
   a model says exactly which certificate is still missing.
2. Formalize: the analogue of `pump_colRestrict_three_two` for four states, then
   `TheoremN 5` in the form step 1 leaves.

Why this and not a larger period-6 search: `cycle4_value_search.py` can also look for
cycles of `f`-block nodes with `4 ∣ c`, but its stage 2 needs a faster decoder first
(the Python decoding of two-block targets is what stopped `main2`). And period 6 comes
back by itself at dimension 6, where a 3-cycle and a disjoint 2-cycle among five middle
states defeat periods 2, 3 and 4 at once.
