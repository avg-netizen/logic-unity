# W21 — Closing Theorem 3.36 via `MuCruxAll` / `MtsRejectAll`: not possible as stated

Session 2026-12-16 (Opus 5.5, bonus round).

## Outcome

**The unconditional Theorem 3.36 was not proved.** The names `thm_3_36_full`, `thm_3_36_acc`,
`thm_3_36_1`, `thm_3_36_2`, `thm_3_36_3_iff` and `thm_3_36_3_cont` are **not** defined.

Instead, W21 found a configuration that refutes all three W20 hypotheses. The same
configuration also refutes Theorem 3.36(2) and (3) for the formalized definitions, and as far
as I can tell for the paper's definitions too.

- **[Lean]** If the configuration exists, all of the following fail: `MuCruxAll`,
  `MtsRejectAll`, `MtsLexMaxAll`, and the full Theorem 3.36 in W20's exact shape.
- **[paper]** A hand calculation gives explicit ordinals that satisfy the configuration.
- **[open]** Lean does not prove that the configuration exists. That would require evaluating
  ϑ, loc and ι on concrete terms in three different bases.

So the W20 plan (prove one of the three hypotheses) cannot succeed if the hand calculation is
right. Lemma 3.29(3) of [Wilken 2021] ("`mts` is the lexicographically maximal µ-covering") then
fails. So does the "Firstly …" step of [59] Thm. 3.20 case 4.2, and `o` is not injective on `TS`.

## The configuration

### Four-point form (`CruxConfig T c y u w`)

Take epsilons `T < c < y < u` and `w ∈ M` with:

- `u ≤ µ_c < w`;
- `w ≤ µ_y` and `w ≤ µ_u`;
- the `c`-localization of `y` is `(c, y)`;
- the `y`-localization of `w` has length 2.

### Evaluation form (`EvalConfig c y u w`)

Take `T = 1`, the four-point form, and three more localization facts:

- the `c`-localization of `u` is `(c, y, u)`;
- the `u`-localization of `w` is `(u, w)`;
- `c` is the last proper point of the `1`-localization of `y`.

### What follows, in Lean, with no ϑ-arithmetic

| claim | Lean |
|---|---|
| `ts^y(w) = (u, w)`, so `head ts^y(w) = u ≤ µ_c` | `CruxConfig.tsMult_yw` |
| `mts_c(w) = (c, y, w)`, and it is a µ-covering | `CruxConfig.mts_cw`, `CruxConfig.cov` |
| `(c, u, w)` is a µ-covering with `(c, u, w) >lex mts_c(w)` | `CruxConfig.cov_cuw` |
| `¬ MuCrux T`, `¬ MtsReject T c w`, `¬ MtsLexMax T c w` | `CruxConfig.not_muCrux`, `…not_mtsReject`, `…not_mtsLexMax` |
| all three `…All` hypotheses fail | `crux_hypotheses_fail_of_config` |
| `ts(y) = ts(c)⌢(y)`, `ts^c(u) = (y, u)`, `ts^y(u) = (u)`, `ts^u(w) = (w)`, `mts_y(w) = (y, w)` | `EvalConfig.tsBase_1y`, `…tsBase_cu`, `…tsBase_yu`, `…tsBase_uw`, `…mts_yw` |
| Def. 3.35 case 4 sends both sequences to `(c)⌢sk_w(y)` | `EvalConfig.fourth_cuw`, `EvalConfig.fourth_yuw` |
| **`o(c, u, w) = o(y, u, w)`**, although `(c, u, w) <lex (y, u, w)` and both are in `TS` | `EvalConfig.evalO_eq`, `…ext_cuw`, `…ext_yuw`, `…lex_lt` |
| Theorem 3.36(2) fails; Theorem 3.36(3) fails; the full W20-shaped statement fails | `EvalConfig.thm_3_36_2_fails`, `…thm_3_36_3_fails`, `…thm_3_36_full_fails` |
| summary: W20 reduction, W21 refutations, `EvalConfig` + any hypothesis ⊢ `False` | `thm_3_36_status`, `evalConfig_absurd` |

Two details of the evaluation argument:

- In `(c, u, w)` the pivot is `ts^c(u) = (y, u)`, so `γ = y`. In `(y, u, w)` the pivot is
  `ts(y) = ts(c)⌢(y)`, so `γ = c`.
- `h_w((c)⌢y)` and `h_w(c)` are both `(c)⌢sk_w(y)`, because `mts_y(w) = (y, w)` and
  `mts_c(w) = (c, y, w)`.

`evalO_eq` holds whether or not `o` terminates on `(c)⌢sk_w(y)`.

The brief anticipated a counterexample to the standalone four-point statement. This is not an
artifact of `MuCrux` dropping the `mts`/`loc` structure: `MtsRejectAll` itself fails at
`(T, g, b) = (T, c, w)`, which has its full `CovPath`.

## [paper] An explicit candidate (base `T = 1`; not machine-checked)

Write `ϑ^σ` for `ϑ₀` relativized to base `σ`. The upper `ϑ_k` (`k ≥ 1`) and `Ω_k` do not
depend on the base.

### The ordinals

- `y := ϑ^c(Ω₁·ϑ₁(Ω₂²·ω + 1))`.
  - Then `λ_y = ϑ₁(Ω₂²·ω+1)` and `ι_{c,y}(λ_y) = ϑ^y(Ω₁²·ω + 1) =: u'`, an epsilon.
  - So `µ_y = ω^{u'+χ} ≥ u'`.
- `u := ϑ^y(Ω₁²·ω)`.
  - Then `λ_u = Ω₁·ω = ϑ₁(1)` and `ι_{y,u}(ϑ₁(1)) = ϑ^u(1) = u·ω` (W2 `theta_one`).
  - So `µ_u = ω^{u·ω+χ}`.
- `w := ω^{u·ω} = ω^{ω^{u+1}} ∈ M`.
- `c := ϑ(Ω₁·λ)`, where the closed term `λ` is the index-shift (`ϑ^c_k ↦ ϑ_{k+1}`) of the
  closed base-`c` term for `u`.
  - Then `ι_{1,c}(λ) = u`, so by Def. 3.6 `µ_c = ω^{u+χ(u)} ∈ {u, u·ω}`.
  - The definition looks circular but is not. `u` is a closed term over `c`, and `ι` acts
    syntactically on closed terms (Def. 2.45). So `c` is a well-defined closed term.

### The inequalities

- `c < y < u < u'`.
- `u ≤ µ_c ≤ u·ω < w`.
- `w < u' ≤ µ_y`.
- `w ≤ µ_u`.
- `w ∈ M`.

### The localizations

These use Def. 2.32 (the localization step picks the subterm with maximal argument) and
Lemma 6.5 of [10] (localizations concatenate for points in `(δ, δ⁺)`).

- `c-loc(y) = (c, y)`, because `y` has no `ϑ₀`-subterm besides the base.
- `y-loc(w) = (y, u, w)`, because `w = ϑ^y(u·ω)` and `arg u = Ω₁²·ω > u·ω`.
- `c-loc(u) = (c, y, u)`.
- `u-loc(w) = (u, w)`.
- `1-loc(y) = 1-loc(c)⌢(y)`.

### Consistency with what Lean already proves

The candidate is consistent with the W2–W20 results I checked:

- Lemma 3.7 (`µ_c < c⁺`);
- Lemma 3.14(c) (`max E≤µ_c = u = max E≤λ_c`);
- Lemma 3.31 (`ŷ ≤ ĉ`);
- `single_above_mu`;
- `tsBase_prefix_of_mu`;
- Lemma 3.22.

### The mechanism

`µ` is not laminar. `u ∈ (y, µ_c]` and `y ∈ (c, µ_c]`, yet `µ_y > µ_c`. W20 suspected this
("brief's laminarity looks false"). W20's direct attempt failed because it tried to make `u`
a closed term over `c` that is larger than `y`. Here `u` is built over `y`, so it lies in
`(y, y⁺)`, and `c` is chosen afterwards so that `µ_c` reaches exactly `u`.

## [paper] Consequences for [Wilken 2021] (informal)

- **Lemma 3.29(3)** (= [59] L. 3.7(3)). `mts_c(w) = (c, y, w)` and `min-cov_c(w)` both exist,
  but `(c, u, w)` is an equally short µ-covering that is lexicographically larger. The proof
  in [59] says "immediate consequences of the definitions". It is not: on an abstract
  localization tree the claim fails with no further µ-facts.
- **[59] Thm. 3.20 case 4.2, "Firstly"**. At `γ₂ = y` we get `β₁² = head ts^y(w) = u ≤ µ_c`.
  So the scan of Def. 3.20.2.2 accepts at `y`, and `ts(o(y, u, w)) = (c, u, w)`.
- **Theorem 3.36**. `(y, u, w) ∈ TS` is not in the image of `ts`, and `o` identifies it with
  `(c, u, w)`.
- **[open]** What the right repair is: a different `mts`, a restricted `TS`, or a changed `o`.

## [open] What remains

1. **Existence of an `EvalConfig` in Lean.** This would turn the refutation into an
   unconditional `¬ Thm336Full`. It needs:
   - `arg0`/`argD` of the concrete terms;
   - `IT` derivations for `ι_{1,c}`, `ι_{c,y}`, `ι_{y,u}` on closed terms;
   - `locNext` computations;
   - the closed-term fixed point for `c`.

   It is a sizeable ϑ-computation project. It probably needs a small closed-term evaluator on
   top of W1–W11.
2. **Independent check of the hand calculation**, especially the localizations
   (Lemma 6.5 of [10]) and the closed-term construction of `c`.
3. **The bonus §3.3 (Def. 3.37, `nuTS`/`kappaTS`).** Not started. The theorem it depends on
   is refuted, at least conditionally.

## Files

All files are new. No W1–W20 file and no `lakefile.toml` were touched. No git operation was
run and nothing was deleted.

| module (`lean/LogicUnity/CrossRepo/`) | lines | content |
|---|---|---|
| `Wilken2021Thm336UncondCrux.lean` | 305 | generic `tsMult`/`loc` evaluators (`tsMult_of_locLen_one`, `tsIndex_eq_of`, `tsMult_at`, `tsMult_getLast`, `loc_eq_of_mem`); `CruxConfig`; refutations of `MuCrux`/`MtsReject`/`MtsLexMax` |
| `Wilken2021Thm336UncondEval.lean` | 304 | `EvalConfig`; Def. 3.35 case 4 on `(c,u,w)` and `(y,u,w)`; `evalO_eq`; failures of Thm. 3.36(2), (3), full |
| `Wilken2021Thm336Uncond.lean` | 71 | umbrella: `Thm336Full`, `thm_3_36_status`, `evalConfig_absurd` |

Total: 680 lines and 68 public theorems (36 + 29 + 3).

## Verification

- `lake build LogicUnity.CrossRepo.Wilken2021Thm336Uncond` gave
  `Build completed successfully (3775 jobs)`.
- The three new files produce **0 errors and 0 warnings**. This was checked with
  `grep -E "^(warning|error): LogicUnity/CrossRepo/Wilken2021Thm336Uncond"`.
- There are 68 `#print axioms` lines, one per public theorem. All 68 are
  `[propext, Classical.choice, Quot.sound]`.
- A grep of the new files finds no `sorry`, `admit`, `axiom` declaration, `native_decide` or
  `set_option`.

## Notes for a successor

- Do not try to prove `MuCruxAll`, `MtsRejectAll` or `MtsLexMaxAll`. If the candidate above is
  right, all three are false.
- To make the refutation unconditional, build the candidate. The cheapest route is probably:
  1. Fix `c` abstractly as any epsilon whose `ι_{1,c}(λ_c)` is an epsilon `u` with
     `y < u ∈ (y, y⁺)`.
  2. Prove the `EvalConfig` fields one by one, using `mu_normal` and `IT.theta`/`IT.add` on
     the specific arguments `Ω₁²·ω` and `Ω₁·ϑ₁(Ω₂²·ω+1)`.
- If the hand calculation turns out wrong, `CruxConfig` and `EvalConfig` say exactly what a
  proof of `MuCrux` must exclude. It is the only remaining obstruction (`thm_3_36_status`).
