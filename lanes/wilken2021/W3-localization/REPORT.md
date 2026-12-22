# W3 — Wilken 2021: Lemma 2.26 at the limit, Def 2.23 / Remark 2.25, Lemma 2.29, §2.2 through Lemma 2.35

Session date 2026-12-16. Source read: `gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`,
lines 700–980 (end of §2.1, all of §2.2, and the opening of §2.3).

The work is clean-room and ordinal-only. It imports only `LogicUnity.CrossRepo.Wilken2021Limit` (W1 + W2) and
`Mathlib.Order.ConditionallyCompleteLattice.Finset`. No `Partrec`/`Program` and no legacy `Alexander313/Wilken/`
file is used. No W1/W2 file was edited.

## Files created (only these)

| file | lines | content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021LimCompare.lean` | 474 | `starLim` + `n`-invariance, **Lemma 2.26** for `ϑₘ = thetaLim Ω m`, principal decomposition of `Tᵢ`, bounds `ω^ξ ≤ ϑₘ(ξ) ≤ ω^(Ωₘ+ξ+1)`, **Lemma 2.29** |
| `lean/LogicUnity/CrossRepo/Wilken2021Subterm.lean` | 491 | semantic **Def 2.23** (`Sub`, `PSet`), finiteness, hull ↔ subterms (`mem_K_iff`), **Remark 2.25.3** and **Def 2.23**'s `α*ₘ = max(Pₘ(α) ∪ {0})` for `starLim`, the `Δ + η` split |
| `lean/LogicUnity/CrossRepo/Wilken2021Localization.lean` | 598 | `lvl` (= `Δ`), **Lemma 2.31**, **Def 2.32** (`loc`, `locLen`), **Lemma 2.33 (a), (b), (c)**, **Lemma 2.35** |
| `lanes/wilken2021/W3-localization/REPORT.md` | — | this report |

That is 1563 new Lean lines and 112 public theorems.

## Build

`cd …/logic-unity/lean && …/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021LimCompare
LogicUnity.CrossRepo.Wilken2021Subterm LogicUnity.CrossRepo.Wilken2021Localization` →
`Build completed successfully (957 jobs).`

* The build output has **no** `error` or `warning` lines. That includes linter warnings: unused variables,
  unused section variables, and the deprecated `mul_le_mul_left'`, which I replaced.
* A Grep of the three files for `sorry|admit|native_decide|^axiom |set_option` finds 0 matches.
* All **112** `#print axioms` lines read exactly `[propext, Classical.choice, Quot.sound]` (verbatim list below).

## Method: what replaced the term syntax

1. **Limit level.** `starLim Ω m ξ := star Ω n m ξ` for the least suitable `n` (`starIndex`).
   * `star_succ` gives `n`-invariance. `easy_incl` gives `≥` and `K_agree` gives `≤`, with `α = 0` in both.
   * `starLim_eq` then shows the value is the same for **every** `n > m` with `ξ ∈ Tⁿₘ₊₁`.
   * The domain of `ϑₘ` is exactly `θₘ₊₁ = Tₘ₊₁ ∩ Ωₘ₊₂` (`lt_thetaLimSup_iff_TLim`).
   * Every limit statement is proved by choosing one common `n` for all arguments (`thetaLim_eventually`,
     `TLim_eventually`) and then quoting W2's stepwise lemma.
2. **Subterms without terms.** `Sub Ω j β α` is an inductive relation with three rules:
   * `refl`;
   * `summand`: decompose along a normal-form summand `ω^e < α`;
   * `app`: decompose `α = ϑₖ(ζ)` for `k ≥ j` with `ζ` in the domain.

   Lemma 2.26 makes the decomposition unique (`Sub.app_cases`, `Sub.add_cases`). That is all Wilken's recursion "on
   the build-up of `Tτ`" needs.
3. **The bridge W2 lacked.** `mem_K_iff`: for `ξ ∈ Tⁿₘ₊₁` and `δ ≤ Ωₘ₊₁`, `ξ ∈ Cⁿₘ(0, δ)` holds iff every
   principal subterm in `[Ωₘ, Ωₘ₊₁)` (with `ϑₖ`, `k ≤ m`, atomic) is `< δ`. The proof is two hull/derivation
   inductions in the style of `K_agree`. From it, W2's semantic `star` **is** Wilken's `α*ₘ` (`starLim_isGreatest`,
   `starLim_isGreatest_P`). W2's reading claim is therefore now Lean-checked.
4. **Localization.**
   * `locNext Ω α γ := ϑτ(sSup (arg0 '' (Pτ(α) \ (γ+1))))`. `Pτ(α)` is finite (`PSet_finite`), so the `sSup` is a
     maximum.
   * The structural lemmas all come from one **descent** argument (`descent`). Suppose `S ⊆ {ϑτ-terms}` is closed
     under `ϑτ(ξ) ↦ ξ*`, and some `γ ∈ S` above `ϑτ(ζ)` has only arguments `≤ ζ` in `S ∩ [ϑτ(ζ), γ]`. Then
     `ϑτ(ζ) ∈ S`.
   * The proof iterates Lemma 2.26: if `ζ > ξ_γ` and `ϑτ(ζ) < γ`, then `ϑτ(ζ) ≤ ξ_γ* ∈ S`, and `ξ_γ* < γ`.
5. **Fixed point level.** `lvl Ω m ξ := Ωₘ₊₁ · (ξ / Ωₘ₊₁)` is `Δ`, and `ξ % Ωₘ₊₁` is `η`. The engine of §2.2 is
   `lvl_lt_of_gt`: if `ζ < ξ` but `ϑₘ(ξ) < ϑₘ(ζ)`, then `Δ(ζ) < Δ(ξ)`. The proof:
   * `ϑ(ξ) ≤ ζ* ≤ max(Δ*, ρ)`;
   * `Δ* ≤ ξ* < ϑ(ξ)` (normal-form summands of `Δ` are summands of `ξ`);
   * `ρ < η < ϑ(ξ)` (`mod_lt_thetaLim`).

## Exact statements (`[Lean]`, namespace `LogicUnity.CrossRepo.Wilken2021`, all for `L : Ladder Ω`)

New definitions:

```lean
noncomputable def starLim (Ω) (m) (ξ) := star Ω (starIndex Ω m ξ) m ξ                 -- ξ*ₘ at the limit
inductive Sub (Ω) (j : ℕ) (β : Ordinal) : Ordinal → Prop                              -- β ∈ Subτⱼ(α)
  | refl : Sub Ω j β β
  | summand {α e} : Summand e α → ω ^ e < α → Sub Ω j β (ω ^ e) → Sub Ω j β α
  | app {k ζ} : j ≤ k → ζ < thetaLimSup Ω (k + 1) → Sub Ω j β ζ → Sub Ω j β (thetaLim Ω k ζ)
def PSet (Ω) (j m) (α) := {β | Sub Ω j β α ∧ IsPrincipal (·+·) β ∧ Ω m ≤ β ∧ β < Ω (m+1)}  -- Pₘ(α) = PSet Ω m m α
noncomputable def lvl (Ω) (m) (ξ) := Ω (m + 1) * (ξ / Ω (m + 1))                    -- Δ of ξ = Δ + η
def IsTheta0 (Ω) (α) := TLim Ω 0 α ∧ IsPrincipal (·+·) α ∧ Ω 0 ≤ α ∧ α < Ω 1          -- α = ϑτ(ξ) ∈ Tτ
noncomputable def arg0 (Ω) (α) := sInf {ξ | ξ < thetaLimSup Ω 1 ∧ thetaLim Ω 0 ξ = α}   -- that ξ
noncomputable def locNext (Ω) (α γ) := thetaLim Ω 0 (sSup (arg0 Ω '' candSet Ω α γ))    -- candSet = Pτ(α) \ (γ+1)
noncomputable def loc (Ω) (α) : ℕ → Ordinal                                             -- Def 2.32
  | 0 => Ω 0 | i + 1 => if loc Ω α i < α then locNext Ω α (loc Ω α i) else loc Ω α i
noncomputable def locLen (Ω) (α) : ℕ := sInf {i | loc Ω α i = α}                       -- n
def LocLexLT (Ω) (α β) : Prop :=                                                         -- <lex on localizations
  (locLen Ω α < locLen Ω β ∧ ∀ i ≤ locLen Ω α, loc Ω α i = loc Ω β i) ∨
  ∃ k, 1 ≤ k ∧ k ≤ locLen Ω α ∧ k ≤ locLen Ω β ∧ (∀ i < k, loc Ω α i = loc Ω β i) ∧ loc Ω α k < loc Ω β k
```

### Lemma 2.26 at the limit (`Wilken2021LimCompare`)

* `starLim_eq : m < n → Tp Ω n m ξ → starLim Ω m ξ = star Ω n m ξ` (`n`-invariance)
* `lt_thetaLimSup_iff_TLim : ξ < thetaLimSup Ω (k+1) ↔ TLim Ω (k+1) ξ ∧ ξ < Ω (k+2)` (domain of `ϑₖ`)
* `thetaLim_principal`, `Omega_le_thetaLim` (unconditional);
  `thetaLim_lt : ξ < thetaLimSup Ω (k+1) → thetaLim Ω k ξ < Ω (k+1)`
* `thetaLim_inj : ζ < thetaLimSup Ω (j+1) → ξ < thetaLimSup Ω (k+1) → thetaLim Ω j ζ = thetaLim Ω k ξ → j = k ∧ ζ = ξ`
* `starLim_lt_thetaLim : α < thetaLimSup Ω (m+1) → starLim Ω m α < thetaLim Ω m α`
* `thetaLim_lt_thetaLim_iff : α < thetaLimSup Ω (m+1) → γ < thetaLimSup Ω (m+1) →
  (thetaLim Ω m α < thetaLim Ω m γ ↔ (α < γ ∧ starLim Ω m α < thetaLim Ω m γ) ∨ thetaLim Ω m α ≤ starLim Ω m γ)`
* `TLim_principal : TLim Ω i x → IsPrincipal x → x < Ω i ∨ ∃ k ζ, i ≤ k ∧ ζ < Ω (k+2) ∧ TLim Ω i ζ ∧ x = thetaLim Ω k ζ`
* `TLim_principal_unique : TLim Ω m x → IsPrincipal x → Ω m ≤ x → x < Ω (m+1) →
  ∃ α, (α < thetaLimSup Ω (m+1) ∧ TLim Ω m α ∧ x = thetaLim Ω m α) ∧ ∀ γ, γ < thetaLimSup Ω (m+1) → x = thetaLim Ω m γ → γ = α`
* `TLim_summand`, `TLim_theta_inv` (closure of `Tᵢ` under ANF summands and under taking `ϑₖ`-arguments)

### Lemma 2.29 and the Lemma 2.4 bounds

* `opow_le_thetaLim : ξ < Ω (m+1) → ω ^ ξ ≤ thetaLim Ω m ξ`
* `thetaLim_le_opow : ξ < Ω (m+1) → thetaLim Ω m ξ ≤ ω ^ (Ω m + ξ + 1)`
* `thetaLim_epsilon_iff : ξ < thetaLimSup Ω (m+1) →
  (ω ^ thetaLim Ω m ξ = thetaLim Ω m ξ ∧ Ω m < thetaLim Ω m ξ ↔ Ω (m+1) ≤ ξ)`
* **Lemma 2.29** `thetaLim_epsilon_iff_Delta : Ω (m+1) ∣ Δ → η < Ω (m+1) → Δ + η < thetaLimSup Ω (m+1) →
  (ω ^ ϑₘ(Δ+η) = ϑₘ(Δ+η) ∧ Ω m < ϑₘ(Δ+η) ↔ 0 < Δ)` (`ϑₘ = thetaLim Ω m`; at `m = 0` this is `α ∈ E_{>τ} ↔ Δ > 0`).
  The stepwise forms are `theta_epsilon_iff`, `opow_le_theta`, `theta_le_opow`.

### Def 2.23 and Remark 2.25 (`Wilken2021Subterm`)

* `Sub.app_cases : Sub Ω j β (thetaLim Ω k ζ) → ζ < thetaLimSup Ω (k+1) → β = thetaLim Ω k ζ ∨ (j ≤ k ∧ Sub Ω j β ζ)`
* `Sub.add_cases : Sub Ω j β (a + b) → β = a + b ∨ Sub Ω j β a ∨ Sub Ω j β b`
* `Sub.TLim_of : i ≤ j → Sub Ω j β α → TLim Ω i α → TLim Ω i β`; `Sub.trans`; `Sub.mono`
* `PSet_finite : TLim Ω 0 α → (PSet Ω j m α).Finite`
* `mem_K_iff : Tp Ω n m ξ → δ ≤ Ω (m+1) → (C Ω n m 0 δ ξ ↔ ∀ β ∈ PSet Ω (m+1) m ξ, β < δ)`
* **Remark 2.25.3** `starLim_isGreatest : TLim Ω (m+1) ξ → IsGreatest (insert 0 (PSet Ω (m+1) m ξ)) (starLim Ω m ξ)`
* **Def 2.23** `starLim_isGreatest_P : TLim Ω (m+1) ξ → IsGreatest (insert 0 (PSet Ω m m ξ)) (starLim Ω m ξ)`
* Toolkit:
  * `starLim_add_le`: `(a+b)* ≤ max(a*, b*)`
  * `starLim_le_self`: `ρ* ≤ ρ` for `ρ < Ωₘ₊₁`
  * `starLim_thetaLim`: `ϑₘ(ζ)* = ϑₘ(ζ)`
  * `starLim_le_of_summands`
  * `summand_split`, `mod_lt_thetaLim : ξ < thetaLimSup Ω (m+1) → ξ % Ω (m+1) < thetaLim Ω m ξ` (`η < ϑ(Δ+η)`)

### §2.2 (`Wilken2021Localization`)

* `lvl_split : Ω (m+1) ∣ Δ → η < Ω (m+1) → lvl Ω m (Δ + η) = Δ ∧ (Δ + η) % Ω (m+1) = η` (Convention 2.28)
* `lvl_lt_of_gt : ζ, ξ < thetaLimSup Ω (m+1) → ζ < ξ → thetaLim Ω m ξ < thetaLim Ω m ζ → lvl Ω m ζ < lvl Ω m ξ`
* **Lemma 2.31** `lemma_2_31_split : Ω (m+1) ∣ Δ → η < Ω (m+1) → Ω (m+1) ∣ Γ → ρ < Ω (m+1) → Δ+η, Γ+ρ < thetaLimSup Ω (m+1) →
  ϑₘ(Δ+η) < ϑₘ(Γ+ρ) → ϑₘ(Γ+ρ) < ϑₘ(Δ+η+1) → Γ < Δ`. The argument form is `lemma_2_31`.
* **Def 2.32 well-defined**:
  * `locNext_spec : IsTheta0 Ω α → γ < α →
    locNext Ω α γ ∈ PSet Ω 0 0 α ∧ γ < locNext Ω α γ ∧ ∀ β ∈ PSet Ω 0 0 α, γ < β → arg0 Ω β ≤ arg0 Ω (locNext Ω α γ)`
  * `exists_loc_eq`, `loc_locLen : loc Ω α (locLen Ω α) = α`
  * `loc_lt_of_lt_locLen`, `loc_strictMono : i < j → j ≤ locLen Ω α → loc Ω α i < loc Ω α j`
  * `loc_mem_PSet : 1 ≤ i → loc Ω α i ∈ PSet Ω 0 0 α`
* Decreasing arguments: `arg_loc_lt' : 1 ≤ i → i < k → k ≤ locLen Ω α → arg0 Ω (loc Ω α k) < arg0 Ω (loc Ω α i)`
* **Lemma 2.33(a)** `loc_gap : IsTheta0 Ω α → i < locLen Ω α → ζ < thetaLimSup Ω 1 →
  loc Ω α i < thetaLim Ω 0 ζ → thetaLim Ω 0 ζ < loc Ω α (i+1) → ζ < arg0 Ω (loc Ω α (i+1))`.
  The level form is `loc_gap_lvl`.
* **Lemma 2.33(b)**:
  * `lvl_loc_lt' : 1 ≤ i → i < k → k ≤ locLen Ω α → lvl Ω 0 (arg0 Ω (loc Ω α k)) < lvl Ω 0 (arg0 Ω (loc Ω α i))`
  * each `Δᵢ` is a multiple of `Ω₁` by `lvl_dvd`
* **Lemma 2.33(c)** `loc_loc : IsTheta0 Ω α → i ≤ locLen Ω α →
  locLen Ω (loc Ω α i) = i ∧ ∀ j ≤ i, loc Ω (loc Ω α i) j = loc Ω α j`
* **Lemma 2.35**:
  * `lemma_2_35 : IsPrincipal α → IsPrincipal β → Ω 0 < α → β < oneInf Ω → α < β → LocLexLT Ω α β`
  * the general form is `loc_lex` (any two `ϑτ`-terms)
  * `isTheta0_of_lt_oneInf` (`(τ, τ^∞) ∩ P` consists of `ϑτ`-terms)

## Verbatim `#print axioms` output (the 112 new theorems)

```
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:436:0: 'LogicUnity.CrossRepo.Wilken2021.principal_add_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:437:0: 'LogicUnity.CrossRepo.Wilken2021.lt_thetaLimSup_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:438:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLimSup_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:439:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_lt_thetaLimSup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:440:0: 'LogicUnity.CrossRepo.Wilken2021.dom_le_thetaLimSup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:441:0: 'LogicUnity.CrossRepo.Wilken2021.eventually_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:442:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:443:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:444:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:445:0: 'LogicUnity.CrossRepo.Wilken2021.lt_thetaLimSup_iff_TLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:446:0: 'LogicUnity.CrossRepo.Wilken2021.Tp_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:447:0: 'LogicUnity.CrossRepo.Wilken2021.star_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:448:0: 'LogicUnity.CrossRepo.Wilken2021.star_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:449:0: 'LogicUnity.CrossRepo.Wilken2021.starIndex_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:450:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:451:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:452:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:453:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_le_thetaLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:454:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:455:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:456:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:457:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_lt_thetaLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:458:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_lt_thetaLim_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:459:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_le_starLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:460:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:461:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:462:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_summand' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:463:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_theta_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:464:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_principal_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:465:0: 'LogicUnity.CrossRepo.Wilken2021.theta_strictMono_low' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:466:0: 'LogicUnity.CrossRepo.Wilken2021.theta_eq_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:467:0: 'LogicUnity.CrossRepo.Wilken2021.opow_le_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:468:0: 'LogicUnity.CrossRepo.Wilken2021.omega0_lt_Omega_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:469:0: 'LogicUnity.CrossRepo.Wilken2021.theta_le_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:470:0: 'LogicUnity.CrossRepo.Wilken2021.theta_epsilon_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:471:0: 'LogicUnity.CrossRepo.Wilken2021.opow_le_thetaLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:472:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_le_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:473:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_epsilon_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021LimCompare.lean:474:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_epsilon_iff_Delta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:459:0: 'LogicUnity.CrossRepo.Wilken2021.mem_PSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:460:0: 'LogicUnity.CrossRepo.Wilken2021.PSet_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:461:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:462:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:463:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.of_summand' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:464:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.le_of_lt_Omega' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:465:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.add_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:466:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.app_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:467:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.TLim_of' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:468:0: 'LogicUnity.CrossRepo.Wilken2021.Sub.of_summands_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:469:0: 'LogicUnity.CrossRepo.Wilken2021.sub_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:470:0: 'LogicUnity.CrossRepo.Wilken2021.PSet_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:471:0: 'LogicUnity.CrossRepo.Wilken2021.K_PSet_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:472:0: 'LogicUnity.CrossRepo.Wilken2021.K_of_PSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:473:0: 'LogicUnity.CrossRepo.Wilken2021.mem_K_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:474:0: 'LogicUnity.CrossRepo.Wilken2021.le_star_of_PSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:475:0: 'LogicUnity.CrossRepo.Wilken2021.star_mem_PSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:476:0: 'LogicUnity.CrossRepo.Wilken2021.le_starLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:477:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:478:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:479:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:480:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_le_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:481:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_thetaLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:482:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:483:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_of_summands_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:484:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_le_of_summands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:485:0: 'LogicUnity.CrossRepo.Wilken2021.le_starLim_of_P' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:486:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_isGreatest_P' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:487:0: 'LogicUnity.CrossRepo.Wilken2021.summand_of_summand_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:488:0: 'LogicUnity.CrossRepo.Wilken2021.summand_of_summand_div' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:489:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.eq_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:490:0: 'LogicUnity.CrossRepo.Wilken2021.summand_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Subterm.lean:491:0: 'LogicUnity.CrossRepo.Wilken2021.mod_lt_thetaLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:559:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_add_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:560:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:561:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:562:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:563:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_lvl' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:564:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:565:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_lt_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:566:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_31' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:567:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_31_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:568:0: 'LogicUnity.CrossRepo.Wilken2021.loc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:569:0: 'LogicUnity.CrossRepo.Wilken2021.loc_succ_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:570:0: 'LogicUnity.CrossRepo.Wilken2021.loc_succ_of_not_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:571:0: 'LogicUnity.CrossRepo.Wilken2021.arg0_thetaLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:572:0: 'LogicUnity.CrossRepo.Wilken2021.IsTheta0.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:573:0: 'LogicUnity.CrossRepo.Wilken2021.IsTheta0.of_PSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:574:0: 'LogicUnity.CrossRepo.Wilken2021.PSet_le_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:575:0: 'LogicUnity.CrossRepo.Wilken2021.PSet_star_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:576:0: 'LogicUnity.CrossRepo.Wilken2021.descent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:577:0: 'LogicUnity.CrossRepo.Wilken2021.IsTheta0.self_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:578:0: 'LogicUnity.CrossRepo.Wilken2021.locNext_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:579:0: 'LogicUnity.CrossRepo.Wilken2021.loc_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:580:0: 'LogicUnity.CrossRepo.Wilken2021.exists_loc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:581:0: 'LogicUnity.CrossRepo.Wilken2021.loc_locLen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:582:0: 'LogicUnity.CrossRepo.Wilken2021.loc_lt_of_lt_locLen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:583:0: 'LogicUnity.CrossRepo.Wilken2021.loc_mem_PSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:584:0: 'LogicUnity.CrossRepo.Wilken2021.loc_isTheta0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:585:0: 'LogicUnity.CrossRepo.Wilken2021.loc_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:586:0: 'LogicUnity.CrossRepo.Wilken2021.eq_of_arg0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:587:0: 'LogicUnity.CrossRepo.Wilken2021.arg_loc_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:588:0: 'LogicUnity.CrossRepo.Wilken2021.arg_loc_lt'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:589:0: 'LogicUnity.CrossRepo.Wilken2021.loc_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:590:0: 'LogicUnity.CrossRepo.Wilken2021.loc_gap_lvl' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:591:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_loc_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:592:0: 'LogicUnity.CrossRepo.Wilken2021.lvl_loc_lt'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:593:0: 'LogicUnity.CrossRepo.Wilken2021.locNext_loc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:594:0: 'LogicUnity.CrossRepo.Wilken2021.loc_loc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:595:0: 'LogicUnity.CrossRepo.Wilken2021.isTheta0_of_lt_oneInf' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:596:0: 'LogicUnity.CrossRepo.Wilken2021.arg_lt_of_between' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:597:0: 'LogicUnity.CrossRepo.Wilken2021.loc_lex' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Localization.lean:598:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_35' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Grading

* **[Lean]** Everything listed above, for every `Ladder Ω`:
  * Lemma 2.26 for the limit `ϑₘ`, every part: values, injectivity, `α* < ϑ(α)`, comparison, unique preimage;
  * Def 2.23 and Remark 2.25.3 (as semantic theorems about `starLim`), Convention 2.28, Lemma 2.29, Lemma 2.31;
  * Def 2.32: well-definedness and termination;
  * Lemma 2.33 (a), (b), (c);
  * Lemma 2.35.
* **[Lean, but a bound only]** Lemma 2.4. I proved `ω^ξ ≤ ϑₘ(ξ) ≤ ω^(Ωₘ+ξ+1)` for `ξ < Ωₘ₊₁`, which is all that
  Lemma 2.29 needs. The exact `ϑₘ(1+α) = ω̄^{Ωₘ+α}` (the "barred" exponential) is **[open]**.
* **[paper / not formalized]**
  * Def 2.21 and Lemma 2.22 (term height `htτ`);
  * `Parτ` (Def 2.23, last line) and Remark 2.25.1/2/4/5;
  * Lemma 2.30;
  * the whole fine-localization block: Def 2.34 (`ᾱ`), Lemmas 2.36, 2.37, Def 2.38, Lemmas 2.39–2.41 (`log`), and
    Def 2.42 (`ζ`).

  None of these was attempted. The session stopped after Lemma 2.35, which was the brief's minimum target.
* **[open]** Nothing new. `coreBound = oneInf stdΩ` remains open, as in W1/W2.

## Discrepancies and remarks (reading claims, not Lean-checked)

1. **Domains are larger than Wilken's.**
   * Lemma 2.26 is proved for `α, γ < θₘ₊₁ = Tₘ₊₁ ∩ Ωₘ₊₂`, which contains Wilken's `Tτ ∩ Ωₘ₊₂`.
   * `starLim Ω m` is meaningful on all of `Tₘ₊₁` (`α*ₘ` uses subterms of any size).
   * Lemma 2.31 holds at every level `m`, not just `m = 0`.
   * Lemma 2.33(c) is proved for `i ≤ n`; the paper says `i < n`, and `i = n` is trivial.
   * Lemma 2.35 holds for all `ϑτ`-terms, including `α = τ`.
2. **`Sub` differs from Def 2.23 in two harmless ways.**
   * It decomposes parameters `< τ` along their normal form, where Wilken keeps them atomic.
   * It does not list the partial sums `ξ` of `α =NF ξ + η` as subterms.

   Neither change affects `Pₘ` (principal subterms `≥ Ωₘ ≥ τ`) or `α*ₘ`. Both **do** matter for `Parτ` (§2.3, Def
   2.43). W4 must either add an `atomic below τ` guard to `Sub` or define `Par` separately.
3. **`τ = 1`.** Then `1 = ϑτ(0)` lies in `[Ω₀, Ω₁)` and is principal, so `1 ∈ Pτ(α)` can happen. This is consistent
   with Wilken, since `τ` is the term `ϑτ(0)`. `lemma_2_31` handles it through `starLim_le_self` (`1* ≤ 1 < α⁺`).
4. **`E_{>τ}`** is formalized as `ω^α = α ∧ Ω₀ < α`. `τ` itself may be an epsilon number, so the strict `> τ`
   matters exactly when `Δ + η = 0`.
5. **The paper's informal picture is now Lean-checked.** Wilken describes `αᵢ` as the greatest earlier ordinal of
   strictly greater fixed point level. That follows from `loc_gap_lvl` (nothing in `(αᵢ, αᵢ₊₁)` exceeds level
   `Δᵢ₊₁`) together with `lvl_loc_lt'`.
6. I found no mathematical error in §2.2 up to Lemma 2.35. The only editorial issue noticed is still W1's text slip at
   line 455. "Lemma 2.41 (corrected 4.10)" already marks itself as a correction; I did not check it.

## Housekeeping

* No file outside the four listed was created or edited. W1/W2 files and `lakefile.toml` are untouched.
* No `git add`/`commit`/`push`. Nothing was deleted. No network use.
* One refused shell command: a `lake build … > /tmp/w3build.log 2>&1; grep …` compound. I reran it as a single piped
  `lake build … | grep`. It wrote no file.

## Single next step for W4

Prove **Lemma 2.30** at `m = 0`: for `ξ = Δ + η` in the domain,
`η = sup_{σ<η} ϑτ(Δ+σ)` ⟺ `η = ϑτ(Γ+ρ)` with `Γ > Δ` and `η > Δ*`.

* `⇐`: for `σ < η`, use `starLim_add_le` + `starLim_le_self` to get `(Δ+σ)* ≤ max(Δ*, σ) < η`. Then
  `thetaLim_lt_of_lt` gives `ϑ(Δ+σ) < ϑ(Γ+ρ) = η`, because `Δ + σ < Δ + Ω₁ ≤ Γ`. Cofinality follows from
  `σ < ϑ(Δ+σ)`.
* `⇒`: `η` is a limit of `ϑτ`-values below `ϑτ(Δ+η)`, so it is principal and `≥ τ`. Then:
  * get `η = ϑτ(Γ+ρ)` from `TLim_principal_unique`;
  * rule out `Γ ≤ Δ` with `lvl_lt_of_gt` / `lemma_2_31`;
  * rule out `η ≤ Δ*` with `thetaLim_le_starLim`.

Lemma 2.30 is the input that Def 2.34 (`ᾱ`) and Def 2.42 (`ζ`) both test. After it, define `ᾱ` on top of
`loc`/`locLen` and prove Lemma 2.37; Lemma 2.39 and Lemma 2.40 then follow from the same `descent` +
`arg_lt_of_between` pattern that proved `loc_lex`.
