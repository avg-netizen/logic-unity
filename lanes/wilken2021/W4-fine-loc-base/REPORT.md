# W4 — Wilken 2021 §2.2 fine localization: Lemma 2.30, Def 2.34 – Def 2.42

Session date 2026-12-16. Source read: `gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`,
lines 436–460 (notation: `=NF`, `end`, `logend`, `log`) and 780–1150 (§2.2 from Lemma 2.29, all of §2.3).

The work is clean-room and ordinal-only. It imports only `LogicUnity.CrossRepo.Wilken2021Localization`, which
brings in W1–W3. No `Partrec`/`Program` and no legacy `Alexander313/Wilken/` file is used. No W1–W3 file and no
`lakefile.toml` was edited.

## Files created (only these)

| file | lines | content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021FineLoc.lean` | 1138 | level-0 toolkit, `IsSupPt`/`supBelow`, **Lemma 2.30**, `lastSplit` (`=NF`), **Def 2.34** (`bar`), **Lemma 2.36**, **Lemma 2.37** (all three claims), **Def 2.38** (`fineIter`/`fineLen`/`fineLoc`), **Lemma 2.39**, half of the Lemma 2.40 gap property |
| `lean/LogicUnity/CrossRepo/Wilken2021Log.lean` | 361 | the exact value of `ϑτ` on fixed point level 0, **Lemma 2.41**, **Def 2.42** (`logend`, `zetaDeg`) |
| `lanes/wilken2021/W4-fine-loc-base/REPORT.md` | — | this report |

That is 1499 new Lean lines and 102 public theorems.

`Wilken2021BaseChange.lean` (§2.3) was **not** started; see the W5 blueprint at the end.

## Build

`cd …/logic-unity/lean && …/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021FineLoc
LogicUnity.CrossRepo.Wilken2021Log` → `Build completed successfully (959 jobs).`

* The build output has **no** `error` or `warning` lines for either file, linter warnings included.
* A Grep of both files for `sorry|admit|native_decide|^axiom |set_option` finds 0 matches.
* All **102** `#print axioms` lines read exactly `[propext, Classical.choice, Quot.sound]` (verbatim list at the end).

## Exact statements (`[Lean]`, namespace `LogicUnity.CrossRepo.Wilken2021`, all for `L : Ladder Ω`)

Notation: `τ = Ω 0`, `ϑτ = thetaLim Ω 0`, `ξ* = starLim Ω 0 ξ`. For `α = ϑτ(Δ + η)` the split is always `Ω 1 ∣ Δ`,
`η < Ω 1`.

### New definitions

```lean
def IsSupPt (Ω) (Δ η) : Prop := ∀ σ < η, thetaLim Ω 0 (Δ + σ) ≤ η              -- η = sup_{σ<η} ϑτ(Δ+σ)
noncomputable def supBelow (Ω) (Δ η) := sSup ((fun σ => thetaLim Ω 0 (Δ + σ)) '' Iio η)
def IsLastSplit (η' η₀ η) : Prop := η = η' + η₀ ∧ IsPrincipal (·+·) η₀ ∧ η₀ ≠ 0 ∧ η₀ ∣ η'   -- η =NF η' + η₀
noncomputable def lastSplit (η) : Ordinal × Ordinal          -- chosen split; (0,0) for η = 0
noncomputable def argD Ω α := lvl Ω 0 (arg0 Ω α)            -- Δ
noncomputable def argE Ω α := arg0 Ω α % Ω 1                -- η
noncomputable def preE Ω α := (lastSplit (argE Ω α)).1      -- η'
noncomputable def endE Ω α := (lastSplit (argE Ω α)).2      -- η₀ = end(η)
def BarFirst Ω α := argE Ω α ≠ 0 ∧ (endE Ω α = 1 ∨ ¬ IsSupPt Ω (argD Ω α) (preE Ω α))
noncomputable def bar Ω α := if BarFirst Ω α then thetaLim Ω 0 (argD Ω α + preE Ω α)
                             else loc Ω α (locLen Ω α - 1)                   -- Def 2.34, ᾱ
noncomputable def fineIter Ω α k := (bar Ω)^[k] α
noncomputable def fineLen Ω α : ℕ := sInf {k | fineIter Ω α k = Ω 0}
noncomputable def fineLoc Ω α i := fineIter Ω α (fineLen Ω α - i)            -- Def 2.38, indexed from τ
def FineGapAt Ω β := ∀ γ, IsTheta0 Ω γ → bar Ω β < γ → γ < β → bar Ω β ≤ bar Ω γ
def EpsTail (τ η) := ∃ δ (n : ℕ), ω ^ δ = δ ∧ τ < δ ∧ η = δ + n               -- η = δ+n, δ ∈ E_{>τ}
noncomputable def expoT (t η) := if EpsTail (ω ^ t) η then η + 1 else t + η
noncomputable def logend (η) := if η = 0 then 0 else log ω (lastSplit η).2
noncomputable def zetaDeg Ω α := if IsSupPt Ω (argD Ω α) (argE Ω α) then 0 else logend (argE Ω α)  -- Def 2.42
```

### Lemma 2.30 and the sup (`Wilken2021FineLoc`)

The three `supBelow` lemmas below take the hypotheses `hΔ : Ω 1 ∣ Δ`, `hη : η < Ω 1` and
`hd : Δ + η < thetaLimSup Ω 1`:

* `le_supBelow : η ≤ supBelow Ω Δ η`
* `supBelow_eq_iff : η = supBelow Ω Δ η ↔ IsSupPt Ω Δ η`
* `lt_supBelow_iff : η < supBelow Ω Δ η ↔ ¬ IsSupPt Ω Δ η`

**Lemma 2.30**:

```lean
lemma_2_30 (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1) (hd : Δ + η < thetaLimSup Ω 1) (hT : TLim Ω 0 (Δ + η)) (h1 : 1 < η) :
  IsSupPt Ω Δ η ↔ ∃ Γ ρ, Ω 1 ∣ Γ ∧ ρ < Ω 1 ∧ Γ + ρ < thetaLimSup Ω 1 ∧ TLim Ω 0 (Γ + ρ) ∧
    η = thetaLim Ω 0 (Γ + ρ) ∧ Δ < Γ ∧ starLim Ω 0 Δ < η
```

`lemma_2_30_exception`: if `Ω 0 = 1`, then `IsSupPt Ω 0 1` holds, but `1` is not `ϑτ(Γ+ρ)` with `Γ > 0`.

Level-0 toolkit:

* `thetaLim_add_lt`: `σ ↦ ϑτ(Δ+σ)` is strictly increasing on `[0, Ω₁)`.
* `lt_thetaLim_add`: `σ < ϑτ(Δ+σ)`.
* `starLim_add_low`: `(Δ+σ)* ≤ max(Δ*, σ)`.
* `starLim_Delta_le`: `Δ* ≤ (Δ+η)*`.
* `thetaLim_zero (m) : thetaLim Ω m 0 = Ω m`.

### The NF split and Definition 2.34

* `exists_lastSplit`: every `η ≠ 0` has a split. `lastSplit_spec : η ≠ 0 → IsLastSplit (lastSplit η).1 (lastSplit η).2 η`.
* `IsLastSplit.summand`: the summands of `η'` are summands of `η`. `IsLastSplit.lt`: `η' < η`.
  `IsLastSplit.le_pre`: `η' ≠ 0 → η₀ ≤ η'`.
* `bar_of_first`, `bar_of_not_first`, and `bar_Omega0 : bar Ω (Ω 0) = Ω 0` (so the iteration is stationary at `τ`).
* For `IsTheta0 Ω α`:
  * `bar_isTheta0`, `Omega_le_bar`;
  * `bar_lt : Ω 0 < α → bar Ω α < α`, i.e. `ᾱ ∈ [τ, α)`.

### Lemma 2.36

* `loc_prefix_of_sub`: from `β ∈ Pτ(α)`, `1 ≤ i ≤ n` and `αᵢ ∈ Pτ(β)` it follows that `i ≤ locLen β` and that the
  localization of `β` agrees with that of `α` up to `i`.
* `loc_prefix_between` (sandwich): a common prefix of the localizations of `β ≤ α` is a prefix of the localization
  of every `ϑτ`-term `γ ∈ [β, α]`.
* `lemma_2_36 (hα : IsTheta0 Ω α) (hβ : β ∈ PSet Ω 0 0 α) (hi : i ≤ locLen Ω α) (hαi : i = 0 ∨ loc Ω α i ∈ PSet Ω 0 0 β)
  (hγ : IsTheta0 Ω γ) (h1 : β ≤ γ) (h2 : γ ≤ α) : i ≤ locLen Ω γ ∧ ∀ j ≤ i, loc Ω γ j = loc Ω α j`.
  `lemma_2_36'` takes Wilken's hypothesis `β ∈ Pτ(ξ)` for `α = ϑτ(ξ)`.

### Lemma 2.37

```lean
lemma_2_37 (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) :
  bar Ω α = loc Ω α (locLen Ω α - 1) ∨
  (loc Ω α (locLen Ω α - 1) < bar Ω α ∧ bar Ω α ∉ PSet Ω 0 0 α ∧
   locLen Ω (bar Ω α) = locLen Ω α ∧ ∀ j < locLen Ω α, loc Ω (bar Ω α) j = loc Ω α j)
```

In the first case, the localization of `ᾱ = αₙ₋₁` is `(α₀, …, αₙ₋₁)` by W3's `loc_loc`. `lemma_2_37_mem` adds that
`ᾱ = τ ∨ ᾱ ∈ Pτ(α)` there.

* `lemma_2_37_star (hα) (h1 : 1 < Ω 0) (hcase : loc Ω α (locLen Ω α - 1) < bar Ω α) :
  starLim Ω 0 (arg0 Ω α) = starLim Ω 0 (arg0 Ω (bar Ω α))`, i.e. `(Δ+η)* = (Γ+ρ)*`.
* `lemma_2_37_star_exception (h0 : Ω 0 = 1) (hΔ : Ω 1 ∣ Δ) (hT : TLim Ω 1 Δ) : 1 ≤ starLim Ω 0 (Δ + 1)`.
* `starLim_Omega1 : starLim Ω 0 (Ω 1) = 0`.

### Definition 2.38 and Lemma 2.39

* `exists_fineIter_eq`, `fineIter_fineLen`, `fineIter_strictAnti` and `fineLoc_strictMono`: the fine localization is
  finite, strictly increasing, and runs from `τ` (`fineLoc_zero`) to `α` (`fineLoc_top`).
* The recursion of Definition 2.38:
  * `fineLen_bar : Ω 0 < α → fineLen Ω α = fineLen Ω (bar Ω α) + 1`;
  * `fineLoc_bar : i ≤ fineLen Ω (bar Ω α) → fineLoc Ω α i = fineLoc Ω (bar Ω α) i`;
  * `fineLen_Omega0 = 0`, which gives the `(τ, α)` case.
* **Lemma 2.39**:
  * `lemma_2_39 (hα) (hi : i ≤ locLen Ω α) : ∃ j ≤ fineLen Ω α, fineLoc Ω α j = loc Ω α i`;
  * `lemma_2_39_subseq`: a strictly increasing index map `g` with `fineLoc Ω α (g i) = loc Ω α i`.

### Lemma 2.40 (partial)

`fineGapAt_of_eq_loc (hβ) (hτ : Ω 0 < β) (h : bar Ω β = loc Ω β (locLen Ω β - 1)) : FineGapAt Ω β`.

### Lemma 2.41 and Definition 2.42 (`Wilken2021Log`)

* `thetaLim_zero_least`: for `η < Ω₁`, `ϑτ(η) ≤ θ` for every additively principal `θ` with `τ ≤ θ`, `η < θ` and
  `ϑτ(ζ) < θ` for all `ζ < η`. The proof is by induction on Wilken's hull `Candidate`.
* `thetaLim_zero_eq_opow : ∀ η < Ω 1, thetaLim Ω 0 η = ω ^ expoT (log ω (Ω 0)) η`. This is the exact value of
  `ϑτ` on fixed point level 0, which is Lemma 2.4(b) at the limit; W3 had left it `[open]`. The ordinal arithmetic
  behind it is `expoT_strictMono`, `expoT_least`, `lt_opow_expoT` and `add_le_expoT`.
* **Lemma 2.41**, for any ladder:

  ```lean
  lemma_2_41 (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1) (hd : Δ + η < thetaLimSup Ω 1) :
    log ω (thetaLim Ω 0 (Δ + η)) =
      if 0 < Δ then thetaLim Ω 0 (Δ + η) else if EpsTail (Ω 0) η then η + 1 else log ω (Ω 0) + η
  ```

* `log_Omega0_of_E1 : τ = 1 ∨ ω ^ τ = τ → 1 + log ω τ = τ`, i.e. `log τ = -1 + τ` for `τ ∈ E₁`.
  `lemma_2_41_E1` packages the two into Wilken's exact statement.
* **Definition 2.42**:
  * `zetaDeg_eq (hα : IsTheta0 Ω α)`: `zetaDeg Ω α = if η < supBelow Ω Δ η then logend η else 0`, Wilken's literal
    form;
  * `zetaDeg_eq_zero_iff`: `zetaDeg Ω α = 0 ↔ IsSupPt Ω Δ η ∨ η = 0 ∨ end(η) = 1`;
  * `opow_logend : η ≠ 0 → ω ^ logend η = end(η)`;
  * `logend_eq_zero_iff : logend η = 0 ↔ η = 0 ∨ end(η) = 1`.

## Grading

* **[Lean]** everything listed above:
  * Lemma 2.30 for `η > 1`;
  * Def 2.34;
  * Lemma 2.36 in a stronger form (`β ∈ Pτ(α)` suffices, `β = α` allowed);
  * Lemma 2.37: all three claims, with the edge cases noted below;
  * Def 2.38 and Lemma 2.39;
  * Lemma 2.41, for every ladder, plus Wilken's `τ ∈ E₁` form;
  * Def 2.42;
  * the exact value of `ϑτ` on level 0.
* **[Lean, partial]** Lemma 2.40. The gap property `FineGapAt Ω β` is proved when `β̄ = βₙ₋₁`.
* **[paper argument, not Lean-checked]** Lemma 2.40 follows from `∀ β, FineGapAt Ω β`, by induction along the
  `·̄`-chain of `β`: find `j` with `bᵢ₊₁ ≤ α < bᵢ`; the gap property makes the chain of `α` pass through `bᵢ₊₁`;
  then the first difference of the two fine localizations is an entry `≤ α < bᵢ`.
* **[open]**
  * Lemma 2.40 itself. It needs `FineGapAt` in the case `β̄ = ϑτ(Δ+η') > βₙ₋₁`; plan below.
  * §2.3: not started.
  * `coreBound = oneInf stdΩ` is open, as before.

## Paper discrepancies and remarks

All the edge cases are Lean-checked; the readings are marked as such.

1. **Lemma 2.30 fails literally at `η ≤ 1`.**
   * `η = 0` satisfies `η = sup ∅ = 0`, but `0` is not a `ϑτ`-value.
   * For `τ = 1`, `Δ = 0`, `η = 1`: `1 = sup_{σ<1} ϑτ(σ) = ϑτ(0)`, but `Γ > 0` is impossible (`lemma_2_30_exception`).
   * The lemma holds for `η > 1` (`lemma_2_30`). Def 2.34 and Def 2.42 only use the sup through "`η < sup`", which
     `lt_supBelow_iff` shows is just `¬ IsSupPt`. So neither definition is affected.
2. **Lemma 2.37, the "`ᾱ ∈ Pτ(α)`" dichotomy, at `ᾱ = τ`.** For `α = ϑτ(1) = τ·ω` with `τ > 1` (reading claim):
   * `ᾱ = ϑτ(0) = τ`, yet `τ ∉ Pτ(α)`, since the parameter `1 < τ` contributes no subterm.
   * The paper's "otherwise" branch would therefore give the localization `(τ, τ)`.
   * The Lean statement uses the dichotomy `ᾱ = αₙ₋₁` versus `ᾱ > αₙ₋₁`. This is the paper's dichotomy everywhere
     except this degenerate case (`lemma_2_37_mem`).
3. **Lemma 2.37's `(Δ+η)* = (Γ+ρ)*` fails for `τ = 1`.**
   * Take `α = ε₁ = ϑ₀(Ω₁ + 1)`, so `ᾱ = ε₀ = ϑ₀(Ω₁)`. Then `1 = ϑ₀(0)` is a `ϑτ`-subterm, so `(Ω₁ + 1)* = 1`
     (`lemma_2_37_star_exception`), but `(Ω₁)* = 0` (`starLim_Omega1`).
   * That this `α` falls in the second case of Lemma 2.37 is a reading claim, by Def 2.34 with `η = 1`, `η' = 0`.
   * The equation holds whenever `τ > 1` (`lemma_2_37_star`). For `τ = 1` the Lean proof shows that the only
     obstruction is `end(η) = 1 = τ`.
4. **Lemma 2.41 "corrected 4.10".**
   * The corrected statement is **right**, and the Lean proof covers every `η < Ω₁`, not only `η ∈ Tτ`.
   * For a general ladder the third value must read `log(τ) + η`. Wilken's `(-1+τ) + η` agrees exactly when
     `τ ∈ E₁` (`log_Omega0_of_E1`), which is his standing assumption on `τ`.
   * The `E_{>τ}` restriction in the second case is essential. For an epsilon `δ ≤ τ`, `η = δ + n` falls in the
     third case. The proof of `lt_opow_expoT` uses precisely this: `η` epsilon and not a tail force `η ≤ log τ`.
   * I cannot see [55], so what the uncorrected 4.10 said is unknown to me. A likely candidate is a missing `> τ`.
5. **Domains.**
   * `zetaDeg` and `bar` are total functions. Junk values for non-`ϑτ`-terms are harmless: every theorem assumes
     `IsTheta0`.
   * `lastSplit` is chosen by choice. Its uniqueness, which the paper takes from the uniqueness of the normal form,
     is **not** proved; nothing above needs it.
6. No mathematical error was found in Def 2.34, Lemmas 2.36 and 2.39, or Def 2.38 / 2.42.

## Housekeeping

* No file outside the three listed was created or edited. W1–W3 files and `lakefile.toml` are untouched.
* No `git add`/`commit`/`push`. Nothing was deleted. No network use.
* Refused shell commands:
  * one `sed -i` rename, redone with the Edit tool;
  * one `lake build … > /tmp/w4axioms.txt; wc …` compound, rerun as a single piped `lake build … | grep`.

  Neither wrote a file.

## Single next step for W5

**Prove `FineGapAt Ω β` in the first case of Definition 2.34**, i.e. `β̄ = ϑτ(Δ+η') > βₙ₋₁`. This, together with
`fineGapAt_of_eq_loc` and the chain argument above, gives Lemma 2.40.

Let `γ = ϑτ(ζ) ∈ (β̄, β)`. By `loc_gap`, `ζ < Δ + η`. There are two sub-cases.

* **`ζ ≥ Δ + η'`** (done on paper). Then `ζ = Δ + σ` with `η' < σ < η' + η₀`. Hence `σ =NF (η' + r') + r₀`, and
  `γ̄ = ϑτ(Δ + η' + r') ≥ β̄` by `thetaLim_add_le`. The second case of Def 2.34 is impossible here: Lemma 2.30 would
  make `η' + r'` principal.
  * This needs `lastSplit` uniqueness, about 30 lines. Let `x = p(u+1) = q(v+1)` with `p = ω^e`, `q = ω^f`. If
    `e < f`, then `ω^(e+1) ∣ x` forces `ω ∣ u+1`, which is impossible for a successor.
* **`ζ < Δ + η'`** (open). Then:
  * `β̄ ≤ ζ*` (`thetaLim_le_starLim`) and `lvl ζ < Δ`;
  * by the sandwich, `loc γ` extends `(β₀, …, βₙ₋₁)`.

  Show `β̄ ∈ Pτ(γ)` with W3's `descent` on `S = Pτ(γ)`, which needs every `γ' ∈ S ∩ [β̄, γ]` to have argument
  `≤ Δ + η'`. Then use `lemma_2_36` to put `β̄` into `loc γ`, and Lemma 2.37 for `γ` to get `γ̄ ≥ γₘ₋₁ ≥ β̄`.

After Lemma 2.40, start §2.3 in `Wilken2021BaseChange.lean`:

1. `Par` with parameters `< τ` atomic (W3 Remark 2): add a `j`-guard to `Sub` or define it separately.
2. `Tτ[σ]`.
3. Base transformation `π_{σ,τ}`, defined semantically through `thetaLim` for two ladders that differ only at
   `Ω 0`. Lemma 2.44 (`π` is a `(<,+)`-isomorphism commuting with `loc`, `bar` and `zetaDeg`) is the first target.

## Verbatim `#print axioms` output (the 102 new theorems)

```
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1057:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_add_mod0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1058:0: 'LogicUnity.CrossRepo.Wilken2021.dvd_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1059:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_split0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1060:0: 'LogicUnity.CrossRepo.Wilken2021.dom0_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1061:0: 'LogicUnity.CrossRepo.Wilken2021.mod_lt_thetaLim0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1062:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1063:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_one_lvl' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1064:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_zero_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1065:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_zero_lvl' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1066:0: 'LogicUnity.CrossRepo.Wilken2021.dom_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1067:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_add_low' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1068:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_lvl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1069:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_Delta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1070:0: 'LogicUnity.CrossRepo.Wilken2021.lt_thetaLim_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1071:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_add_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1072:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1073:0: 'LogicUnity.CrossRepo.Wilken2021.dom0_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1074:0: 'LogicUnity.CrossRepo.Wilken2021.supBelow_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1075:0: 'LogicUnity.CrossRepo.Wilken2021.le_supBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1076:0: 'LogicUnity.CrossRepo.Wilken2021.supBelow_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1077:0: 'LogicUnity.CrossRepo.Wilken2021.supBelow_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1078:0: 'LogicUnity.CrossRepo.Wilken2021.lt_supBelow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1079:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_30' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1080:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_30_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1081:0: 'LogicUnity.CrossRepo.Wilken2021.exists_lastSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1082:0: 'LogicUnity.CrossRepo.Wilken2021.lastSplit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1083:0: 'LogicUnity.CrossRepo.Wilken2021.summand_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1084:0: 'LogicUnity.CrossRepo.Wilken2021.lt_of_dvd_summand' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1085:0: 'LogicUnity.CrossRepo.Wilken2021.summand_add_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1086:0: 'LogicUnity.CrossRepo.Wilken2021.IsLastSplit.summand' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1087:0: 'LogicUnity.CrossRepo.Wilken2021.IsLastSplit.lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1088:0: 'LogicUnity.CrossRepo.Wilken2021.IsLastSplit.le_pre' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1089:0: 'LogicUnity.CrossRepo.Wilken2021.bar_of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1090:0: 'LogicUnity.CrossRepo.Wilken2021.bar_of_not_first' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1091:0: 'LogicUnity.CrossRepo.Wilken2021.isSupPt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1092:0: 'LogicUnity.CrossRepo.Wilken2021.BarFirst.split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1093:0: 'LogicUnity.CrossRepo.Wilken2021.BarFirst.end_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1094:0: 'LogicUnity.CrossRepo.Wilken2021.argD_add_argE' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1095:0: 'LogicUnity.CrossRepo.Wilken2021.one_le_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1096:0: 'LogicUnity.CrossRepo.Wilken2021.isTheta0_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1097:0: 'LogicUnity.CrossRepo.Wilken2021.loc_isTheta0'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1098:0: 'LogicUnity.CrossRepo.Wilken2021.one_le_locLen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1099:0: 'LogicUnity.CrossRepo.Wilken2021.locLen_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1100:0: 'LogicUnity.CrossRepo.Wilken2021.arg0_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1101:0: 'LogicUnity.CrossRepo.Wilken2021.bar_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1102:0: 'LogicUnity.CrossRepo.Wilken2021.first_data' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1103:0: 'LogicUnity.CrossRepo.Wilken2021.bar_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1104:0: 'LogicUnity.CrossRepo.Wilken2021.bar_isTheta0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1105:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_le_bar' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1106:0: 'LogicUnity.CrossRepo.Wilken2021.loc_prefix_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1107:0: 'LogicUnity.CrossRepo.Wilken2021.loc_prefix_between' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1108:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_36' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1109:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_36'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1110:0: 'LogicUnity.CrossRepo.Wilken2021.first_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1111:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_37' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1112:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_37_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1113:0: 'LogicUnity.CrossRepo.Wilken2021.summand_log' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1114:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_37_star' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1115:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_37_star_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1116:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_Omega1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1117:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1118:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_succ'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1119:0: 'LogicUnity.CrossRepo.Wilken2021.fineLoc_top' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1120:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_isTheta0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1121:0: 'LogicUnity.CrossRepo.Wilken2021.exists_fineIter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1122:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_fineLen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1123:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1124:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_lt_fineIter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1125:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1126:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1127:0: 'LogicUnity.CrossRepo.Wilken2021.fineLen_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1128:0: 'LogicUnity.CrossRepo.Wilken2021.fineLen_bar' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1129:0: 'LogicUnity.CrossRepo.Wilken2021.fineLoc_bar' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1130:0: 'LogicUnity.CrossRepo.Wilken2021.fineLoc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1131:0: 'LogicUnity.CrossRepo.Wilken2021.fineLoc_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1132:0: 'LogicUnity.CrossRepo.Wilken2021.fineLoc_isTheta0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1133:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_39_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1134:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_39' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1135:0: 'LogicUnity.CrossRepo.Wilken2021.fineGapAt_of_eq_loc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLoc.lean:1136:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_39_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:340:0: 'LogicUnity.CrossRepo.Wilken2021.expoT_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:341:0: 'LogicUnity.CrossRepo.Wilken2021.expoT_of_not_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:342:0: 'LogicUnity.CrossRepo.Wilken2021.lt_of_epsTail_base' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:343:0: 'LogicUnity.CrossRepo.Wilken2021.epsTail_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:344:0: 'LogicUnity.CrossRepo.Wilken2021.principal_of_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:345:0: 'LogicUnity.CrossRepo.Wilken2021.add_le_expoT' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:346:0: 'LogicUnity.CrossRepo.Wilken2021.le_expoT' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:347:0: 'LogicUnity.CrossRepo.Wilken2021.lt_opow_expoT' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:348:0: 'LogicUnity.CrossRepo.Wilken2021.add_omega0_le_of_not_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:349:0: 'LogicUnity.CrossRepo.Wilken2021.natCast_add_one_lt_omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:350:0: 'LogicUnity.CrossRepo.Wilken2021.expoT_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:351:0: 'LogicUnity.CrossRepo.Wilken2021.expoT_least' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:352:0: 'LogicUnity.CrossRepo.Wilken2021.opow_log_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:353:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_zero_least' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:354:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_zero_eq_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:355:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_41' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:356:0: 'LogicUnity.CrossRepo.Wilken2021.log_Omega0_of_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:357:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_41_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:358:0: 'LogicUnity.CrossRepo.Wilken2021.opow_logend' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:359:0: 'LogicUnity.CrossRepo.Wilken2021.logend_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:360:0: 'LogicUnity.CrossRepo.Wilken2021.zetaDeg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Log.lean:361:0: 'LogicUnity.CrossRepo.Wilken2021.zetaDeg_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The line numbers are from the build just before the final docstring edit, which added two lines to the FineLoc
header. The final rebuild after that edit also completed with no errors or warnings.
