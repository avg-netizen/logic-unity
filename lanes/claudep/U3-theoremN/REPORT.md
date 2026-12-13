# U3-theoremN — Theorem N in arbitrary dimension as a certificate reduction (2026-12-13)

## Result

1. **Done, Lean-checked.** The general reduction is stated and proved:
   a pumping certificate for dimension `d` implies Theorem N in dimension `d`
   (`theoremN_of_pumpCert`, and `no_strict_of_pump_cert` for a replayed path).
2. **Done, Lean-checked.** The statements of `dim3_natural` and `dim2_natural` are
   re-derived from the reduction and the existing certificates `cert31` and `cert47`
   (`dim3_natural'`, `dim2_natural'`). One certificate, `cert31`, gives every `d ≤ 3`
   (`theoremN_le_three`).
3. **Done, bounded negative (computation, not Lean-checked).** Existing code was reused
   (`tracks/C-collatz/code/rewriting.py`, the module under `orbit_certificates.py`). In
   599.2 s of compute over 77,611,960 candidates there is **no dimension-4 certificate**
   in the family searched — not even a candidate that passes the necessary arithmetic
   condition. Dimension 4 stays open.

Stop rule met (ten-minute search finished). No existing file was edited.

## Files written

- `lean/LogicUnity/Lanes/FableC1/TheoremN.lean` (194 lines; the only file under `lean/`).
  Not imported from `lean/LogicUnity.lean`; the parent should add
  `import LogicUnity.Lanes.FableC1.TheoremN` if it wants it in the default target.
- `lanes/claudep/U3-theoremN/pump4_search.py` — the search (modes `validate`, `dim4`, `ext`).
- `lanes/claudep/U3-theoremN/check_filter.py` — sanity checks of the filter.
- `search_dim4.json`, `search_dim4_ext.json` — the two passes of the budgeted search.
- `search_validate.json` — tool validation output. **18.6 MB** (it stores eleven
  derivations per rediscovered certificate, twice). Probably not worth committing; I left
  it in place per the no-delete rule. `__pycache__/` was also created by Python.

## Exact statements (all Lean-checked)

Namespace `LogicUnity.Lanes.FableC1`; `Sym`, `Rule`, `Step`, `Rewrites`, `MatrixInterp`,
`runDerivation` are the existing Track C definitions.

```lean
/-- The word `u` repeated `n` times. -/
def wpow (u : List Sym) : ℕ → List Sym
  | 0 => []
  | n + 1 => u ++ wpow u n

/-- A derivation from `s` to `e` that applies every rule of `𝒯`. -/
def UsesAllRules (s e : List Sym) : Prop :=
  ∀ r : Rule, ∃ m₁ m₂, Rewrites s m₁ ∧ Step r m₁ m₂ ∧ Rewrites m₂ e

/-- A pumping certificate for dimension `d`. -/
def PumpCert (d : ℕ) : Prop :=
  ∃ (p u q : List Sym) (n c : ℕ), d - 1 ≤ n ∧ (∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) ∧
    UsesAllRules (p ++ wpow u n ++ q) (p ++ wpow u (n + c) ++ q)

/-- Theorem N (LU-C-T7) in dimension `d`. -/
def TheoremN (d : ℕ) : Prop :=
  ∀ I : MatrixInterp d, I.IsNatural → (∀ σ, 1 ≤ I.mat σ 0 0) → I.WeaklyOrients →
    ∀ r : Rule, ¬ I.StrictlyOrients r

-- THE GENERAL REDUCTION
theorem theoremN_of_pumpCert (h : PumpCert d) : TheoremN d

-- the same for a stored certificate (path replayed by `runDerivation`)
theorem no_strict_of_pump_cert (I : MatrixInterp d) (hnat : I.IsNatural)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (p u q : List Sym) (n c : ℕ) (hn : d - 1 ≤ n) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c)
    (path : List (Rule × ℕ))
    (hrun : runDerivation path (p ++ wpow u n ++ q) = some (p ++ wpow u (n + c) ++ q))
    (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path) : ∀ r : Rule, ¬ I.StrictlyOrients r

-- the pumping step it rests on (LU-C-L5 applied to the matrix of the word u)
theorem pump_corner (I : MatrixInterp d) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (p u q : List Sym) {n c : ℕ} (hn : d - 1 ≤ n) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) :
    MatGE (I.eval (p ++ wpow u (n + c) ++ q)) (I.eval (p ++ wpow u n ++ q))

theorem PumpCert.mono {d d' : ℕ} (hd : d' ≤ d) (h : PumpCert d) : PumpCert d'

-- step 2
theorem pumpCert_three : PumpCert 3        -- cert31: ◁t·1²·▷ →⁺ ◁t·1⁴·▷,  u = 1,  n = c = 2
theorem pumpCert_two   : PumpCert 2        -- cert47: ◁2·(02)·▷ →⁺ ◁2·(02)²·▷, u = 02, n = c = 1
theorem theoremN_le_three {d : ℕ} (hd : d ≤ 3) : TheoremN d
theorem dim3_natural' (I : MatrixInterp 3) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r   -- statement of dim3_natural
theorem dim2_natural' (I : MatrixInterp 2) …                      -- statement of dim2_natural

-- the exact shape a dimension-4 search has to hit
theorem theoremN_four_of_run (p u q : List Sym) (n c : ℕ) (hn : 3 ≤ n) (hc : 6 ∣ c)
    (path : List (Rule × ℕ))
    (hrun : runDerivation path (p ++ wpow u n ++ q) = some (p ++ wpow u (n + c) ++ q))
    (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path) : TheoremN 4
```

Points about the shape, so the statement is read correctly:

- **The block is a word, not a symbol.** `u : List Sym`. The pumping lemma is applied to
  `I.eval u`, which is natural, has first entry ≥ 1 and absorbing last row for any word.
  This is what lets `cert47` (`u = 02`) be a certificate; the brief's `x` is the case
  `u = [x]`.
- **`p` and `q` are arbitrary words.** In use `p` begins with `◁` and `q` ends with `▷`;
  the proof does not need it, so it is not a hypothesis.
- **"Uses all eleven rules"** is `UsesAllRules`: for each rule, *some* derivation from
  start to end applies it. A single path through all eleven (the `pos`/`hmem` form) is
  the special case; eleven different paths would also do.
- **`h00` is kept.** `TheoremN d` carries `∀ σ, 1 ≤ I.mat σ 0 0`, exactly as
  `dim3_natural` and `dim2_natural` do. It is not derived.
- `c = 0` is allowed and harmless (it would need a derivation from a word to itself).
- `d - 1` is truncated subtraction, so `d = 0` and `d = 1` need only `n ≥ 0`, any `c`.

## Build and axioms

```
cd projects/logic-unity/lean
lake build LogicUnity.Lanes.FableC1.TheoremN
```

`Build completed successfully (2979 jobs)`. No `sorry`, no `native_decide`, no `axiom`
(grep count 0). `#print axioms`:

| declaration | axioms |
|---|---|
| `pump_corner`, `theoremN_of_pumpCert`, `no_strict_of_pump_cert` | `propext`, `Classical.choice`, `Quot.sound` |
| `theoremN_le_three`, `dim3_natural'`, `dim2_natural'`, `theoremN_four_of_run` | `propext`, `Classical.choice`, `Quot.sound` |
| `PumpCert.mono`, `pumpCert_three`, `pumpCert_two` | `propext`, `Quot.sound` |

The certificates are replayed by `decide` in the existing files (`cert31_runs`,
`cert47_runs`); nothing new is decided here.

## Step 3: dimension-4 search (bounded computation, not Lean-checked)

**Tool.** `pump4_search.py` imports `RULES` and `value` from
`tracks/C-collatz/code/rewriting.py`. Per candidate `(p, u, q, n, c)`:

1. *Value filter (exact, no cap).* Each auxiliary rule preserves the value of a string and
   each dynamic rule applies the Collatz map `T`, so `◁s▷ →* ◁e▷` forces `value(e)` onto
   the `T`-trajectory of `value(s)`. A candidate failing this has no derivation at all.
2. *Replay search* for survivors: BFS pruned to strings whose value is on the trajectory
   segment, then one derivation per rule, each replayed with `applyAt` semantics.

**Validation (outside the budget).** `python3 pump4_search.py validate`, 2.4 s: in the
dimension-3 shape it rediscovers `◁t1²▷ →⁺ ◁t1⁴▷` (31 → 283) and `◁tf⁴1▷ →⁺ ◁tf⁶1▷`
(145 → 577), and in the dimension-2 shape `◁202▷ →⁺ ◁20202▷`. `check_filter.py`: the
filter agrees with the pre-existing blind BFS (`orbit_certificates.reach`, complete runs)
on 250 dimension-4-shaped and 750 dimension-3-shaped pairs (8 reached, 8 value hits, the
same 8), and `rules_respect_values(7)` is `True`.

**Budget.** Two invocations, 59.2 s + 540.0 s = 599.2 s wall clock, single process.
The first pass finished early, so the remainder went to a wider family.

```
timeout 700 python3 lanes/claudep/U3-theoremN/pump4_search.py dim4 600   # 59.2 s
timeout 640 python3 lanes/claudep/U3-theoremN/pump4_search.py ext 540    # 540.0 s
```

**Family and outcome.** Alphabet `{f,t,0,1,2}`, `u` primitive, `p` not ending in `u`,
`q` not starting with `u`. "sides" = lengths of `p` and `q`.

| stage | block | sides | n | c | candidates | value hits | complete |
|---|---|---|---|---|---|---|---|
| A | \|u\|=1 | ≤ 3 | 3..8 | 6, 12, 18 | 468,750 | 0 | yes |
| B | \|u\|=2 | ≤ 3 | 3..6 | 6, 12, 18 | 1,800,000 | 0 | yes |
| D | \|u\|=3 | ≤ 2 | 3..5 | 6, 12, 18 | 345,960 | 0 | yes |
| C | \|u\|=1 | ≤ 4, one side = 4 | 3..5 | 6, 12, 18 | 5,625,000 | 0 | yes |
| E | \|u\|=1 | ≤ 2 | 3..40 | 6, …, 36 | 118,750 | 0 | yes |
| G | \|u\|=1 | ≤ 3 | 9..20 | 6, 12, 18 | 937,500 | 0 | yes |
| F | \|u\|=2 | ≤ 2 | 3..14 | 6, …, 36 | 216,000 | 0 | yes |
| I | \|u\|=2 | ≤ 4, one side = 4 | 3..4 | 6, 12, 18 | 21,600,000 | 0 | yes |
| H | \|u\|=1 | ≤ 5, one side = 5 | 3..4 | 6, 12, 18 | 46,500,000 | 0 | **no** |

Stage H ran out of budget: blocks `f` and `t` are complete; block `0` stopped at
`p = t20ff`; blocks `1` and `2` at side length 5 were not reached.

**Bounded negative.** No pair `◁p uⁿ q▷ →⁺ ◁p u^(n+c) q▷` exists in stages A–I (and the
completed part of H). Because zero candidates passed the value filter, the replay search
never ran and no BFS cap enters the claim: the negative is exact for the family, given
that the rules preserve value or apply `T` (a one-line check per rule; executed for all
strings up to length 7) and that every trajectory reached 1 (all did; no step cap was
hit). It contains and sharpens the C-R07 §3 negative (single-letter blocks, `n = 3..6`,
sides ≤ 2), which depended on a 200,000-string BFS cap.

**Observation (bounded, not a theorem).** In validation every one of the 90 value hits
was a real derivation using all eleven rules, and the filter matched the blind BFS
exactly. In the range tested the arithmetic condition was sufficient as well as
necessary. So the contrast is sharp: 75 hits in 9,375 candidates at `c ∈ {2, 4}`, none in
77.6 million at `6 ∣ c`.

## What failed and why

- Nothing failed in steps 1–2. One proof step needed a fix on first build (the identity
  matrix case of `eval_natural`: `simp` did not unfold `1 i j`; replaced by
  `Matrix.one_apply`).
- Step 3 found no certificate. Not searched: side length 5 for blocks `0` (partly), `1`,
  `2`; sides ≥ 6; blocks of length ≥ 4; `c > 36`; cycles through several pumped pairs.
- Two shell commands were refused by the allow-list (a heredoc and an output redirect);
  I used the Edit tool and plain invocations instead.

## Register text for LU-C-T7

Proposed status line to append (the theorem statement itself is unchanged):

> Status 2026-12-13 (claudep U3-theoremN): Theorem N is reduced, in every dimension, to a
> derivation certificate, kernel-checked (Lean 4, standard axioms) in
> `Lanes/FableC1/TheoremN.lean`. `theoremN_of_pumpCert : PumpCert d → TheoremN d`, where
> `PumpCert d` is a derivation `p uⁿ q →⁺ p u^(n+c) q` (`u` any word) applying all eleven
> rules with `n ≥ d − 1` and `1, …, d−1 ∣ c`, and `TheoremN d` is the statement of
> `dim3_natural` at dimension `d` (natural entries, first diagonal entries ≥ 1, no shape
> assumption). `dim3_natural` and `dim2_natural` are recovered from it with `cert31` and
> `cert47` (`dim3_natural'`, `dim2_natural'`); `cert31` alone gives all `d ≤ 3`
> (`theoremN_le_three`). Dimension 4 is exactly the existence of one such derivation with
> `n ≥ 3`, `6 ∣ c` (`theoremN_four_of_run`) and is OPEN. EXECUTED bounded negative, 600 s:
> no pair with single-letter blocks (sides ≤ 4, n ≤ 5; sides ≤ 3, n ≤ 20; sides ≤ 2,
> n ≤ 40), two-letter blocks (sides ≤ 4, n ≤ 4; sides ≤ 3, n ≤ 6) or three-letter blocks
> (sides ≤ 2, n ≤ 5), c ∈ {6, 12, 18}: 77.6 million candidates, none has its target on
> the Collatz trajectory of its start, which a derivation requires.

Also, in the LU-C-T7 body, "Certificates: … 31 → 283 and 145 → 577 for d = 3" can note
that 31 → 283 suffices for every d ≤ 3.

## Single next step

Generalize the reduction from one pumped pair to a **cycle of pumped pairs** and search
for cycles with the value filter. C-R07 §3 found 50,512 cross-orbit edges ("`s` derives a
lengthening by 6 or 12 of `s'`") among 18,750 block strings but no cycle, in 32 minutes
of capped BFS; single pairs now look absent rather than merely unfound. The Lean side is
short (`pump_corner` already gives each edge's inequality; a cycle sums them). The search
side replaces BFS by the trajectory test, about 150,000 candidates per second here, so
the node set can grow by two to three orders of magnitude.
