# W6 — Wilken 2021 §3.1 (`χτ`, `̺τ`) and §1 (`τ^∞` on all of `Ord`, the `υ`-hierarchy)

Session date: 2026-12-16.

**Source read:** `gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`

* lines 195–330: Def 1.3, Def 1.5, Theorem 1.8;
* lines 1240–1375: Def 3.3 – Def 3.15.

The work is clean-room and ordinal-only.

* **Imports.**
  * `Wilken2021Chi` imports `Wilken2021Log`, which brings in W1–W4.
  * `Wilken2021Upsilon` imports `Wilken2021Chi` and `Wilken2021R2Bridge`.
* **Not touched.** Nothing from W5 was imported, created or edited: `Wilken2021FineLex`, `Wilken2021BaseChange` and §2.3 are all untouched. No W1–W4 file and no `lakefile.toml` was edited.

## Files created (only these)

| file | lines | public theorems |
|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021Chi.lean` | 753 | 68 |
| `lean/LogicUnity/CrossRepo/Wilken2021Upsilon.lean` | 510 | 51 |
| `lanes/wilken2021/W6-chi-upsilon/REPORT.md` | — | — |

## Build

The build command was:

```
cd …/logic-unity/lean && …/leanprover-lean4-v4.32.0-rc1/bin/lake build \
  LogicUnity.CrossRepo.Wilken2021Chi LogicUnity.CrossRepo.Wilken2021Upsilon
```

It printed `Build completed successfully (3714 jobs).`

* **Warnings:** the build output has no `error` or `warning` line for either file, linter warnings included. Deprecated names that turned up in early builds (`aleph_succ`, `Ordinal.succ_zero`, `Ordinal.add_one_ne_zero`) were replaced.
* **Forbidden constructs:** a Grep of both files for `sorry|admit|native_decide|^axiom |set_option` finds 0 matches.
* **Axioms:** all **119** `#print axioms` lines (68 + 51) read `[propext, Classical.choice, Quot.sound]`. The list is at the end, with the line-number prefixes dropped.
* **Build noise:** building `Wilken2021Upsilon` replays the modules imported through `R2Bridge` (`RnBeyondCore` and others), and those print warnings of their own. None of them are in W6 files.

## Design: how `χτ` avoids a termination proof

Each clause of Def 3.3 makes exactly one recursive call, so the recursion is a *walk*.

* **One step (`chiStep`).** For `x ≤ τ` the step is the identity. A non-principal `x > τ` steps to `end(x)`. A principal `x > τ` is written `ϑᵢ(ξ)`, `ξ = Δ + η`, using the unique preimage `thArg` (Lemma 2.26 injectivity). It then steps to `Δ` or to `ξ`, according to Wilken's test (`ChiDown`).
* **`chi Ω x := 1` iff some iterate of `chiStep` reaches `τ`**, and `0` otherwise.

All four clauses of Def 3.3 are then exact rewrite lemmas, valid for every ordinal, and no well-founded recursion is involved. Uniqueness on `Tτ` needs the walk to terminate there; that is open, see the grading section.

## Exact statements (`[Lean]`, namespace `LogicUnity.CrossRepo.Wilken2021`)

Notation: `τ = Ω 0`; `L : Ladder Ω`; `hE : ω ^ Ω 0 = Ω 0` (i.e. `τ ∈ E`).

### Uniqueness of `end` (W4 had left this open)

```lean
noncomputable def tEnd (x) := (lastSplit x).2
theorem tEnd_eq (hp : IsPrincipal (·+·) p) (hp0 : p ≠ 0) (hx : x = p * (c + 1)) : tEnd x = p
theorem tEnd_add (η) (hξ : ξ ≠ 0) : tEnd (η + ξ) = tEnd ξ            -- no NF hypothesis
theorem tEnd_of_principal (hP) (h0 : x ≠ 0) : tEnd x = x
theorem principal_mul_succ_inj : p * (c + 1) = q * (d + 1) → p = q    -- p, q principal ≠ 0
```

### Definition 3.3

```lean
def IsSupPtAt Ω i Δ η := ∀ σ < η, thetaLim Ω i (Δ + σ) ≤ η     -- level-i sup point; = IsSupPt at i = 0
def ChiDown Ω i ξ := IsSupPtAt Ω i (lvl Ω i ξ) (ξ % Ω (i+1)) ∨ logend (ξ % Ω (i+1)) = 0
noncomputable def chi Ω x : ℕ := if ∃ n, (chiStep Ω)^[n] x = Ω 0 then 1 else 0
noncomputable def chiDual Ω x : ℕ := 1 - chi Ω x

chi_of_lt     : x < Ω 0 → chi Ω x = 0                                       -- clause 1
chi_Omega0    : chi Ω (Ω 0) = 1                                             -- clause 2
chi_add (L) (η) (hξ : ξ ≠ 0) : chi Ω (η + ξ) = chi Ω ξ                       -- clause 3, stronger
chi_theta (L) (hΔ : Ω (i+1) ∣ Δ) (hη : η < Ω (i+1)) (hd : Δ + η < thetaLimSup Ω (i+1))
    (h0 : i = 0 → Δ + η ≠ 0) :
  chi Ω (thetaLim Ω i (Δ + η)) =
    if IsSupPtAt Ω i Δ η ∨ logend η = 0 then chi Ω Δ else chi Ω (Δ + η)      -- clause 4, verbatim
chi_tEnd (L) (hx : x ≠ 0) : chi Ω x = chi Ω (tEnd x)
chi_of_isTheta0 (L) (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) :
  chi Ω α = if zetaDeg Ω α = 0 then chi Ω (argD Ω α) else chi Ω (arg0 Ω α)
chiDown_zero_iff_zetaDeg : ChiDown Ω 0 (arg0 Ω α) ↔ zetaDeg Ω α = 0
chi_le_one, chi_add_chiDual : chi Ω x + chiDual Ω x = 1, chiDual_of_lt, chiDual_Omega0
```

### Lemma 3.5(a), base-change-free part (`L`, `hE`)

```lean
chi_opow (hx : x < Ω 1) : chi Ω (ω ^ x) = chi Ω x                           -- the engine
eps_of_isSupPt (hη0 : η ≠ 0) (hη : η < Ω 1) (hS : IsSupPtAt Ω 0 0 η) : ω ^ η = η ∧ Ω 0 < η
isSupPt_of_eps (hδ : ω ^ δ = δ) (hτδ : Ω 0 < δ) (hδ1 : δ < Ω 1) : IsSupPtAt Ω 0 0 δ
lemma_3_5a_add (β) (hα : α ≠ 0) : chi Ω (β + α) = chi Ω α
lemma_3_5a_logend (hP : principal α) (h0 : α ≠ 0) (hα1 : α < Ω 1) : chi Ω (logend α) = chi Ω α
lemma_3_5a_opow (hα1 : α < Ω 1) : chi Ω (ω ^ α) = chi Ω α
lemma_3_5a_mul (hP) (hτα : Ω 0 < α) (hα1 : α < Ω 1) (hβ0 : β ≠ 0) (hβ1 : β < Ω 1) :
  chi Ω (β * α) = chi Ω α
lemma_3_5a_div (hPα) (hPβ) (hβ0 : β ≠ 0) (hβα : β < α) (hα1 : α < Ω 1) : chi Ω (α / β) = chi Ω α
lemma_3_5a_leftDiv (…same…) (h : β * γ = α) : chi Ω γ = chi Ω α
```

These are stronger than the paper's hypotheses:

* `α` need only be principal in `(τ, Ω₁)`; it need not be a `ϑτ`-term in `Tτ`.
* `β < Ω₁` replaces `β < τ^∞`.

### Definition 3.11 and Lemma 3.12

```lean
noncomputable def limPart x := ω * (x / ω)
noncomputable def rhoOp Ω α :=
  Ω 0 * (limPart (logend α) + (logend α % ω - (chi Ω (limPart (logend α)) : Ordinal)))
rhoOp_eq (hl : ω ∣ lam) (he : logend α = lam + k) :
  rhoOp Ω α = Ω 0 * (lam + ((k - chi Ω lam : ℕ) : Ordinal))                  -- Wilken's form
lemma_3_12 (α) : rhoOp Ω α ≤ Ω 0 * logend α
rhoOp_cases : rhoOp Ω α = Ω 0 * logend α ∨
  (chi Ω (limPart (logend α)) = 1 ∧ logend α % ω ≠ 0 ∧ rhoOp Ω α + Ω 0 = Ω 0 * logend α)
rhoOp_of_chi_zero, rhoOp_of_mod_zero (limit/zero logend: equality), rhoOp_of_logend_eq_zero,
rhoOp_mono_nat (same λ, k ≤ k'), rhoOp_succ_of_chi_one, Omega0_mul_limPart_le, split_lim_nat,
exists_lim_nat
```

### Definition 3.15

```lean
chiExt Ω x := if x = oneInf Ω then 0 else chi Ω x;   chiExt_oneInf, chiExt_of_ne
rhoExt Ω α := if α = oneInf Ω then oneInf Ω else rhoOp Ω α;   rhoExt_oneInf, rhoExt_of_ne
infOp_infOp_upsilon (h : ξ ≠ 0) : infOp (infOp (upsilon ξ)) = upsilon (ξ + 2)  -- µ_{τ^∞} = (τ^∞)^∞
```

### `τ^∞` on all of `Ord` (`Wilken2021Upsilon`)

```lean
def IsE1 τ := τ = 1 ∨ ω ^ τ = τ
noncomputable def baseCard τ := max ℵ₀ τ.card
noncomputable def baseΩ τ : ℕ → Ordinal | 0 => τ | k+1 => (Order.succ^[k+1] (baseCard τ)).ord
baseLadder (hτ : IsE1 τ) : Ladder (baseΩ τ)
baseΩ_one : baseΩ 1 = stdΩ                                                    -- function equality
baseΩ_succ_of_lt_omega1 (h : τ < ω₁) (k) : baseΩ τ (k+1) = stdΩ (k+1)
noncomputable def infOp τ := oneInf (baseΩ τ)
infOp_one : infOp 1 = oneInf stdΩ
lt_infOp (hτ : IsE1 τ) : τ < infOp τ
opow_infOp (hτ : IsE1 τ) : ω ^ infOp τ = infOp τ
infOp_lt_baseΩ_one (hτ) : infOp τ < (Order.succ (max ℵ₀ τ.card)).ord
infOp_lt_omega1 (hτ) (h : τ < ω₁) : infOp τ < ω₁
-- for every ladder:
oneInf_isPrincipal L, opow_lt_oneInf L (ha : a < oneInf Ω) : ω ^ a < oneInf Ω, opow_oneInf L
```

### Definition 1.5: the `υ`-hierarchy

```lean
noncomputable def upsilon ξ := Ordinal.limitRecOn ξ 0 (fun _ u => infOp (max u 1))
                                 (fun o _ f => ⨆ ι : Iio o, f ι.1 ι.2)
upsilon_zero : upsilon 0 = 0
upsilon_one_eq : upsilon 1 = oneInf stdΩ
upsilon_succ (h : ξ ≠ 0) : upsilon (ξ + 1) = infOp (upsilon ξ)
upsilon_limit (ho : IsSuccLimit o) : upsilon o = ⨆ ι : Iio o, upsilon ι.1
upsilon_eps : ∀ ξ, ξ ≠ 0 → ω ^ upsilon ξ = upsilon ξ
upsilon_succ_eps (ξ) : ω ^ upsilon (ξ + 1) = upsilon (ξ + 1)
upsilon_strictMono : StrictMono upsilon
upsilon_isNormal : Order.IsNormal upsilon
upsilon_segment (α) : ∃! ξ, upsilon ξ ≤ α ∧ α < upsilon (ξ + 1)
upsilon_segment_cases (α) : α < infOp 1 ∨ ∃! ξ, ξ ≠ 0 ∧ upsilon ξ ≤ α ∧ α < infOp (upsilon ξ)
upsilon_no_between (h : ξ ≠ 0) : ¬ (upsilon ξ < upsilon ζ ∧ upsilon ζ < infOp (upsilon ξ))
upsilon_add_one_lt_omega1 : upsilon ξ < ω₁ → upsilon (ξ + 1) < ω₁
noncomputable def upsilonOmegaSq := upsilon (ω ^ 2)
upsilonOmegaSq_eq_iSup, opow_upsilonOmegaSq, upsilon_lt_upsilonOmegaSq
```

`upsilon_segment` is stronger than the disjunction in the brief ("`α = υ_λ` for a limit `λ`, or a unique segment"). Every `α` has a unique segment, and the first alternative is just the case `υ_ξ = α` with `ξ` a limit.

### Paper discrepancy, Lean-checked

```lean
lemma_3_5a_logend_fails_at_one : ∃ α, IsPrincipal (·+·) α ∧ stdΩ 0 < α ∧ α < stdΩ 1 ∧
    chi stdΩ (logend α) = 1 ∧ chi stdΩ α = 0
```

## Grading

### [Lean]

Everything listed above:

* **Def 3.3.** All four clauses as rewrite lemmas, valid for every ordinal. The ϑ-clause is stated verbatim at every level `i`. The level-0 form goes through `zetaDeg`.
* **Lemma 3.5(a).** Five of its six values: `β+α`, `logend α`, `ω^α`, `β·α`, and `(1/β)·α` (the last both as `α/β` and in left-division form).
* **Def 3.11** and the first claim of **Lemma 3.12**, plus the exact gap (`rhoOp_cases`).
* **Def 3.15.** The `χ` and `̺` values at `τ^∞`, and `µ_{υ_ξ} = υ_{ξ+2}` for `ξ > 0`.
* **Def 1.5** and the `τ^∞` facts listed in the brief: `υ` is normal, every `υ_ξ` with `ξ > 0` is an epsilon number, segments are unique, `(τ, τ^∞) ∩ Im υ = ∅` for `τ ∈ Im υ`, and `τ^∞` is countable when `τ` is.
* **Uniqueness of `end(x)`**, which W4 had left open.

### [open]

* **Uniqueness of `χτ` on `Tτ`.** The walk terminates on `Tτ`, so the four clauses determine `χτ` there. This is not Lean-checked.
  * *Paper argument:* every two steps the walk moves to a proper subterm in Wilken's term syntax (`end(x)` is a summand, `ξ` is the argument, `end(Δ)` is a summand of `ξ`), and term syntax is well-founded.
  * A Lean proof needs a strictly decreasing measure on `Sub`, for example a stratified `TLim` depth.
  * No theorem in this lane depends on it.
* **Not done:**
  * Lemma 3.12's second claim, `htτ(̺) ≤ max{1, htτ(α)}`: `htτ` is not formalized.
  * Lemma 3.5(a)'s clause `χτ(λτα)`.
  * Lemma 3.5(b), Lemma 3.4, Def 3.6 (`µ`), and Lemmas 3.7–3.14. All of these need W5's `π_{σ,τ}`, `ι_{τ,α}` and `λτ`.
* **[paper] claim, not proved:** "`τ^∞ ∈ Im(υ)` for every `τ ∈ E₁`", made before Def 3.15. For `τ ∉ Im(υ)`, for example `τ = ε₀ < υ₁`, it says `ε₀^∞ = υ₁`. That is a base-change statement.

## Paper remarks

1. **Lemma 3.5(a) needs `τ ∈ E`; `τ ∈ E₁` is not enough.** This is Lean-checked by `lemma_3_5a_logend_fails_at_one`.
   * Take `τ = 1` and `δ = 1^∞`, and let `α = ϑ₀(δ) = ω^(δ+1)`.
   * Then `χ₁(α) = χ₁(0) = 0`, because `δ` is a sup point.
   * But `logend α = δ + 1`, so `χ₁(logend α) = χ₁(1) = χ₁(τ) = 1`.
   * Def 3.3 and Lemma 3.5 do state `τ ∈ E`, and Def 3.6 uses `χ^α` only for `α ∈ E`. So this is not an error in the paper, but the hypothesis cannot be relaxed.
2. **Def 3.3's normal-form clause holds without its side conditions.** `χτ(η+ξ) = χτ(ξ)` needs neither `η + ξ =NF` nor `η + ξ > τ`; `ξ ≠ 0` is enough (`chi_add`). The reason is that `end(η+ξ) = end(ξ)` always holds.
3. **Def 1.5's `υ₁ = υ₀^∞ = 0^∞` is degenerate**: `τ = 0` is not a ladder base. I implemented `υ_{ξ+1} = (max υ_ξ 1)^∞`, which gives `υ₁ = 1^∞` as in Theorem 1.8 and in the brief.
4. **Choice of the ladder over `τ`.** `baseΩ τ` uses the successor cardinals above `max ℵ₀ |τ|`.
   * For countable `τ` it coincides with `stdΩ` above level `0`.
   * Whether `τ^∞` is independent of the choice of ladder is not proved. For countable `τ` there is no choice to make.

## Housekeeping

* No file outside the three listed was created or edited. W1–W4 and W5 files and `lakefile.toml` are untouched.
* No `git add`, `commit` or `push`. Nothing was deleted. No network use.
* Refused shell commands, neither of which wrote anything:
  * one `cd …/mathlib && grep …` survey (done with the Grep tool instead);
  * one `lake build … | grep | sed` (rerun without the `sed`).

## Single next step for W7

Once W5 delivers `π_{σ,τ}`, `ι_{τ,α}` and `λτ`, **prove Lemma 3.4, `χσ ∘ π_{σ,τ} = χτ` on `Tτ[σ]`**. Every later lemma in §3.1 uses it.

* **Approach:** use `chi_step` / `chiHits_step`. If `π` commutes with `chiStep` and fixes the relation to the base, the walks from `α` and `π(α)` correspond step by step, so `ChiHits` is preserved without any termination argument. Concretely `π` must:
  * commute with `end` (it is a `(<,+)`-isomorphism, Lemma 2.44);
  * commute with `thArg`, `lvl`, `% Ω₁` and `logend`;
  * preserve `IsSupPtAt`;
  * map `τ ↦ σ` and parameters `< τ` to parameters `< σ`.
* **Then Def 3.6:** `µτα := ω^(ι_{τ,α}(λ) + χ^α(ι_{τ,α}(λ)) + k)`. With `rhoOp` (Def 3.11) in hand, Lemma 3.14(a), `ι_{τ,α}(Δ) = ̺^α_{µτα}`, becomes the target.

## Verbatim `#print axioms` (119 lines; the `info: LogicUnity/CrossRepo/` prefix and line numbers are dropped)

Every line ends in `depends on axioms: [propext, Classical.choice, Quot.sound]`. The 68 `Wilken2021Chi.lean` lines are, in order:

```
principal_mul_succ_inj tEnd_spec exists_eq_tEnd_mul tEnd_le tEnd_eq tEnd_of_principal tEnd_one
principal_add_mul_absorb tEnd_add logend_eq_zero_iff_tEnd thArg_thetaLim isSupPtAt_zero_iff
chiStep_of_le chiStep_of_not_principal chiStep_down chiStep_up chi_eq_one_iff chi_eq_zero_iff
chi_le_one chi_add_chiDual iterate_chiStep_of_le chi_of_lt chi_Omega0 chiDual_of_lt chiDual_Omega0
chiHits_step chi_step chi_of_not_principal Omega0_lt_thetaLim chi_thetaLim_down chi_thetaLim_up
chi_theta chi_tEnd chi_add chiDown_zero_iff_zetaDeg chi_of_isTheta0 one_lt_Omega0 omega0_le_Omega0
log_Omega0_eps chi_one dom0_of_lt eps_of_isSupPt isSupPt_of_eps chi_opow opow_logend_of_principal
lemma_3_5a_add lemma_3_5a_logend lemma_3_5a_opow lemma_3_5a_mul lemma_3_5a_div lemma_3_5a_leftDiv
limPart_add_mod omega0_dvd_limPart split_lim_nat exists_lim_nat rhoOp_eq lemma_3_12
Omega0_mul_limPart_le rhoOp_of_logend_eq_zero rhoOp_of_chi_zero rhoOp_of_mod_zero rhoOp_cases
rhoOp_mono_nat rhoOp_succ_of_chi_one chiExt_oneInf chiExt_of_ne rhoExt_oneInf rhoExt_of_ne
```

The 51 `Wilken2021Upsilon.lean` lines are, in order:

```
oneInf_isPrincipal opow_lt_oneInf one_lt_oneInf opow_eq_self_of_closed opow_oneInf one_lt_of_eps
isSuccLimit_of_eps opow_eq_self_of_cofinal ord_add_one_ne_zero isE1_max baseΩ_zero baseΩ_succ
le_iterate_succ aleph0_le_iterate baseLadder iterate_succ_aleph0 baseCard_of_card_le baseΩ_one
card_le_aleph0_of_lt_omega1 baseΩ_succ_of_lt_omega1 infOp_one lt_infOp opow_infOp isE1_infOp
infOp_lt_baseΩ_one infOp_lt_omega1 upsilon_zero upsilon_add_one upsilon_limit upsilon_one
upsilon_one_eq upsilon_le_of_lt_limit upsilon_lt_add_one upsilon_eps upsilon_zero_or_eps
upsilon_succ_eps isE1_upsilon upsilon_succ upsilon_strictMono upsilon_isNormal le_upsilon
upsilon_segment upsilon_segment_cases upsilon_no_between infOp_infOp_upsilon
upsilon_add_one_lt_omega1 isSuccLimit_omega0_sq upsilonOmegaSq_eq_iSup opow_upsilonOmegaSq
upsilon_lt_upsilonOmegaSq lemma_3_5a_logend_fails_at_one
```

For example, the first line verbatim is
`info: LogicUnity/CrossRepo/Wilken2021Chi.lean:686:0: 'LogicUnity.CrossRepo.Wilken2021.principal_mul_succ_inj' depends on axioms: [propext, Classical.choice, Quot.sound]`.

A Grep count over the build output gives 119 matching lines and 0 lines with any other axiom set.
