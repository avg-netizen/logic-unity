# W5 — Wilken 2021: Lemma 2.40 (end of §2.2) and §2.3 base transformation (Def 2.43, Lemma 2.44)

Session date 2026-12-16. Source read: `gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`,
lines 140–215 (the term system `Tτ`), 725–790 (Def 2.23, `Par`, Remark 2.25), 840–1185 (§2.2 from Def 2.34, all
of §2.3, start of §3).

The work is clean-room and ordinal-only. The new modules import `Wilken2021Log`, which brings in W1–W4. Nothing
uses `Partrec`/`Program` or the legacy `Alexander313/Wilken/` files. No W1–W4 file and no `lakefile.toml` was edited.

## Files created (only these)

| file | lines | public theorems | content |
|---|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021FineLex.lean` | 413 | 21 | `lastSplit` uniqueness, the open gap case of W4, **Lemma 2.40** |
| `lean/LogicUnity/CrossRepo/Wilken2021BaseChange.lean` | 551 | 27 | `Par`, `Tτ[σ]`, `π_{σ,τ}` (**Def 2.43**), **Lemma 2.44**: order isomorphism, `*`-commutation |
| `lean/LogicUnity/CrossRepo/Wilken2021BaseAdd.lean` | 537 | 27 | **Lemma 2.44**: additivity, domain `= Tτ[σ]`, range `= Tσ`, inverse, composition, `Par` preservation; Remark 2.25.5 examples |
| `lean/LogicUnity/CrossRepo/Wilken2021BaseLoc.lean` | 117 | 8 | **Lemma 2.44**: `π` commutes with τ-localization |
| `lanes/wilken2021/W5-base-change/REPORT.md` | — | — | this report |

In total, 1618 new Lean lines and 86 public theorems.

## Build

```
cd …/logic-unity/lean && …/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021FineLex \
  LogicUnity.CrossRepo.Wilken2021BaseChange LogicUnity.CrossRepo.Wilken2021BaseAdd LogicUnity.CrossRepo.Wilken2021BaseLoc
→ Build completed successfully (963 jobs).
```

* No `error` or `warning` lines mention any of the four files; linter warnings are included in that check.
* A Grep of the four files for `sorry|admit|native_decide|^axiom |set_option` finds 0 matches.
* All **86** `#print axioms` lines read exactly `[propext, Classical.choice, Quot.sound]`. The verbatim list is at
  the end.

## Exact statements (`[Lean]`, namespace `LogicUnity.CrossRepo.Wilken2021`)

### Lemma 2.40 (`Wilken2021FineLex`, for `L : Ladder Ω`)

```lean
theorem IsLastSplit.unique (ha : IsLastSplit a p x) (hb : IsLastSplit b q x) : a = b ∧ p = q
theorem lastSplit_eq (h : IsLastSplit a p x) : lastSplit x = (a, p)
theorem IsLastSplit.append (hP : IsPrincipal (·+·) η₀) (h0 : η₀ ≠ 0) (hdvd : η₀ ∣ η')
    (hr : IsLastSplit r' r₀ r) (hrlt : r < η₀) : IsLastSplit (η' + r') r₀ (η' + r)
theorem IsSupPt.principal (hΔ : Ω 1 ∣ Δ) (hx : x < Ω 1) (hd : Δ + x < thetaLimSup Ω 1)
    (hs : IsSupPt Ω Δ x) : IsPrincipal (·+·) x
theorem fineGapAt_of_first (hβ : IsTheta0 Ω β) (hτ : Ω 0 < β)
    (hcase : loc Ω β (locLen Ω β - 1) < bar Ω β) : FineGapAt Ω β        -- W4's open case
theorem fineGapAt (hβ : IsTheta0 Ω β) (hτ : Ω 0 < β) : FineGapAt Ω β

def FineLexLT (Ω) (α β) : Prop :=
  (fineLen Ω α < fineLen Ω β ∧ ∀ i ≤ fineLen Ω α, fineLoc Ω α i = fineLoc Ω β i) ∨
    ∃ k, k ≤ fineLen Ω α ∧ k ≤ fineLen Ω β ∧ (∀ i < k, fineLoc Ω α i = fineLoc Ω β i) ∧
      fineLoc Ω α k < fineLoc Ω β k

theorem lemma_2_40 (hα : IsTheta0 Ω α) (hβ : IsTheta0 Ω β) : α < β ↔ FineLexLT Ω α β
theorem lemma_2_40' (hαP : IsPrincipal (·+·) α) (hβP : IsPrincipal (·+·) β) (hα1 : Ω 0 ≤ α) (hβ1 : Ω 0 ≤ β)
    (hα2 : α < oneInf Ω) (hβ2 : β < oneInf Ω) : α < β ↔ FineLexLT Ω α β      -- Wilken's [τ, τ^∞) ∩ P
```

Supporting lemmas:

* `fineChain_through`: by the gap property, the `·̄`-chain of every `α ∈ (β̄, β)` passes through `β̄`.
* `fineLen_iter`: `fineLen (ᾱ^k) + k = fineLen α`.
* `fineLoc_iter`: the fine localization of `ᾱ^k` is a prefix of that of `α`.
* `FineLexLT.irrefl` and `FineLexLT.asymm`.

**The proof of the open gap case.** Let `γ = ϑτ(ζ) ∈ (β̄, β)`.

* **If `ζ ≥ Δ+η'`:**
  1. `ζ = Δ + η' + r` with `0 < r < η₀` (by `loc_gap`).
  2. `IsLastSplit.append` and uniqueness identify `γ`'s split as `(η'+r') + r₀`.
  3. `γ` is in the first case of Def 2.34. Otherwise `η'+r'` would be a sup point, hence principal, which is
     impossible for a sum of two nonzero terms below it.
  4. So `γ̄ = ϑτ(Δ+η'+r') ≥ β̄`.
* **If `ζ < Δ+η'`:**
  1. The localization of `γ` runs through `βₙ₋₁` to some `γₙ ≥ β̄` (by `loc_lex`).
  2. `γ ≠ γₙ`. Otherwise W3's `descent` puts `β̄` into `Pτ(γ)`, and the maximality of `ζ` gives `Δ+η' ≤ ζ`.
  3. Hence `γ̄ ≥ γₘ₋₁ ≥ γₙ ≥ β̄`.

### Definition 2.43 (`Wilken2021BaseChange`)

The setting has two ladders: `Ω` (with `τ = Ω 0`) and `Ω'` (with `σ = Ω' 0`).

```lean
inductive ParMem (Ω) : Ordinal → Ordinal → Prop            -- p ∈ Parτ(α) = Subτ₀(α) ∩ τ
  | atom    : α ≠ 0 → α < Ω 0 → ParMem Ω α α                -- 0 < α < τ is atomic
  | summand : Ω 0 ≤ α → Summand e α → ω ^ e < α → ParMem Ω p (ω ^ e) → ParMem Ω p α
  | app     : ζ < thetaLimSup Ω (k + 1) → ParMem Ω p ζ → ParMem Ω p (thetaLim Ω k ζ)
def Par (Ω) (α) := {p | ParMem Ω p α}
def TSub (Ω) (σ α) : Prop := TLim Ω 0 α ∧ ∀ p ∈ Par Ω α, p < σ          -- α ∈ Tτ[σ]

inductive BT (Ω Ω') : ℕ → Ordinal → Ordinal → Prop           -- π_{σ,τ}(α) = α', derivation size n
  | par   : ξ < Ω 0 → ξ < Ω' 0 → BT Ω Ω' 0 ξ ξ
  | add   : Ω 0 ≤ a + p → IsPrincipal (·+·) p → p ≠ 0 → p ∣ a → a ≠ 0 →
            BT Ω Ω' n a a' → BT Ω Ω' m p p' → p' ∣ a' → BT Ω Ω' (n + m + 1) (a + p) (a' + p')
  | theta : ξ < thetaLimSup Ω (k + 1) → BT Ω Ω' n ξ ξ' → BT Ω Ω' (n + 1) (thetaLim Ω k ξ) (thetaLim Ω' k ξ')
noncomputable def baseT (Ω Ω') (α) : Ordinal    -- the function π_{σ,τ}; junk 0 off the domain
```

`BT` is "replace every `ϑₖ` of the `Ω`-system by the `ϑₖ` of the `Ω'`-system in the unique term". The rule `add`
records that the image is again a normal form (`p' ∣ a'`). That condition is then *proved* to hold on all of
`Tτ[σ]` (`BT.total`), so it restricts nothing.

### Lemma 2.44

All statements are for `L : Ladder Ω` and `L' : Ladder Ω'`. **No relation between the ladders is assumed**,
except `σ ≤ τ` for surjectivity.

```lean
-- order (BaseChange)
theorem BT.lt_iff (hα : BT Ω Ω' i α α') (hβ : BT Ω Ω' j β β') : α < β ↔ α' < β'
theorem BT.le_iff … : α ≤ β ↔ α' ≤ β'      theorem BT.eq_iff … : α = β ↔ α' = β'
theorem BT.unique (h1 : BT Ω Ω' i α α') (h2 : BT Ω Ω' j α α'') : α' = α''      -- π is a function
theorem BT.inj (h1 : BT Ω Ω' i α α') (h2 : BT Ω Ω' j β α') : α = β             -- π is injective
theorem baseT_eq (h : BT Ω Ω' n α α') : baseT Ω Ω' α = α'
theorem BT.facts (h : BT Ω Ω' n α α') : TLim Ω 0 α ∧ TLim Ω' 0 α' ∧ (∀ k, α < Ω k ↔ α' < Ω' k) ∧
    (α < Ω 0 → α' = α) ∧ (α = 0 ↔ α' = 0) ∧ (IsPrincipal (·+·) α ↔ IsPrincipal (·+·) α')
theorem BT.sub_fwd (h : BT Ω Ω' n α α') : β ∈ PSet Ω j m α → ∃ i ≤ n, ∃ β', BT Ω Ω' i β β' ∧ β' ∈ PSet Ω' j m α'
theorem BT.sub_bwd (h : BT Ω Ω' n α α') : β' ∈ PSet Ω' j m α' → ∃ i ≤ n, ∃ β, BT Ω Ω' i β β' ∧ β ∈ PSet Ω j m α
theorem BT.star_comm (h : BT Ω Ω' n ξ ξ') (hξd : ξ < thetaLimSup Ω (k + 1)) :
    (starLim Ω k ξ = 0 ∧ starLim Ω' k ξ' = 0) ∨ ∃ i ≤ n, BT Ω Ω' i (starLim Ω k ξ) (starLim Ω' k ξ')
-- `+`, domain, range, inverse, composition, parameters (BaseAdd)
theorem BT.add_dom (β) (hα : BT Ω Ω' n α α') (hβ : BT Ω Ω' m β β') : ∃ k, BT Ω Ω' k (α + β) (α' + β')
theorem baseT_add (hα : BT Ω Ω' i α α') (hβ : BT Ω Ω' j β β') :
    baseT Ω Ω' (α + β) = baseT Ω Ω' α + baseT Ω Ω' β
theorem baseT_theta (hξ : BT Ω Ω' n ξ ξ') (hξd : ξ < thetaLimSup Ω (k + 1)) :
    baseT Ω Ω' (thetaLim Ω k ξ) = thetaLim Ω' k (baseT Ω Ω' ξ)
theorem BT.inv_split (h : BT Ω Ω' n α α') (hs : IsLastSplit a p α) (ha0 : a ≠ 0) :
    ∃ n₁ n₂ a' p', BT Ω Ω' n₁ a a' ∧ BT Ω Ω' n₂ p p' ∧ α' = a' + p' ∧ p' ∣ a'
theorem BT.inv_theta (h : BT Ω Ω' n (thetaLim Ω k ξ) α') (hξd : ξ < thetaLimSup Ω (k + 1)) :
    ∃ m ξ', BT Ω Ω' m ξ ξ' ∧ α' = thetaLim Ω' k ξ'
theorem BT.flip (h : BT Ω Ω' n α α') : BT Ω' Ω n α' α                       -- π_{σ,τ}⁻¹ = π_{τ,σ}
theorem baseT_flip (h : BT Ω Ω' n α α') : baseT Ω' Ω (baseT Ω Ω' α) = α
theorem BT.comp (L'' : Ladder Ω'') (h : BT Ω Ω' n α α') :
    BT Ω' Ω'' m α' α'' → ∃ k, BT Ω Ω'' k α α''                              -- π_{ρ,σ} ∘ π_{σ,τ} = π_{ρ,τ}
theorem BT.tsub (h : BT Ω Ω' n α α') : TSub Ω (Ω' 0) α                      -- domain ⊆ Tτ[σ]
theorem BT.total (h : TSub Ω (Ω' 0) α) : ∃ n α', BT Ω Ω' n α α'             -- Tτ[σ] ⊆ domain
theorem BT.surj (hστ : Ω' 0 ≤ Ω 0) (h : TLim Ω' 0 α') : ∃ n α, BT Ω Ω' n α α'   -- range = Tσ
theorem BT.iso (hστ : Ω' 0 ≤ Ω 0) :
    (∀ α, TSub Ω (Ω' 0) α ↔ ∃ n α', BT Ω Ω' n α α') ∧ (∀ α', TLim Ω' 0 α' ↔ ∃ n α, BT Ω Ω' n α α') ∧
    (∀ {i j α α' β β'}, BT Ω Ω' i α α' → BT Ω Ω' j β β' →
      (α < β ↔ α' < β') ∧ ∃ k, BT Ω Ω' k (α + β) (α' + β'))
theorem BT.par_iff (h : BT Ω Ω' n α α') (q) : ParMem Ω q α ↔ ParMem Ω' q α'      -- Parτ(α) = Parσ(π α)
theorem par_example_atom (hτ : ω + 1 < Ω 0) (q) : ParMem Ω q (ω + 1) ↔ q = ω + 1
theorem par_example_sum (ht : Ω 0 ≤ t) (htP : IsPrincipal (·+·) t) (hωt : ω < t) (hωτ : ω < Ω 0)
    (hpar : ∀ q, ¬ ParMem Ω q t) (q) : ParMem Ω q (t + ω + 1) ↔ q = ω ∨ q = 1
-- localization (BaseLoc)
theorem BT.Omega0 : BT Ω Ω' 1 (Ω 0) (Ω' 0)                                     -- π(τ) = σ
theorem BT.locNext_comm (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) (hγ : BT Ω Ω' m γ γ') (hγα : γ < α) :
    ∃ k, BT Ω Ω' k (locNext Ω α γ) (locNext Ω' α' γ')
theorem BT.loc_comm (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) : ∀ i, ∃ k, BT Ω Ω' k (loc Ω α i) (loc Ω' α' i)
theorem BT.locLen_comm (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) : locLen Ω' α' = locLen Ω α
theorem baseT_loc (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) (i) :
    baseT Ω Ω' (loc Ω α i) = loc Ω' (baseT Ω Ω' α) i
```

**The proof of `BT.lt_iff`** is a strong induction on the sum of the two derivation sizes.

1. Comparisons involving a parameter are settled by the level facts in `BT.facts`.
2. Two `ϑₖ`-terms of different `k` are compared by level.
3. Two `ϑₖ`-terms of the same `k` use W2's `thetaLim_lt_thetaLim_iff` (Lemma 2.26) in both systems:
   * `ξ* < ϑ(ζ)` becomes "every `Pₖ(ξ)`-element is `< ϑ(ζ)`" (`starLim_lt_iff'`);
   * `ϑ(ξ) ≤ ζ*` becomes "some `Pₖ(ζ)`-element is `≥ ϑ(ξ)`" (`le_starLim_iff'`);
   * the two conditions are transported by `BT.sub_fwd` and `BT.sub_bwd`.
4. Sums are compared through their last summands, using the ordinal lemmas `lt_split_iff` and `cmp_split`.

Building the normal-form condition into the `add` rule keeps the facts in `BT.facts` and the `Pₘ`-correspondence
free of order arguments, so a single induction suffices.

## Grading

* **[Lean]** everything listed above:
  * **Lemma 2.40**, so all of §2.2 is Lean-checked, apart from the readings and edge cases W4 recorded for Lemmas
    2.30 and 2.37;
  * `lastSplit` uniqueness;
  * **Definition 2.43**: `Par`, `Tτ[σ]` and `π_{σ,τ}`, with `dom π = Tτ[σ]` exactly;
  * **Lemma 2.44**:
    * `π` is an order isomorphism of `Tτ[σ]` onto `Tσ` (for `σ ≤ τ`) and is additive on all of its domain;
    * it commutes with `ϑₖ`, with `*ₖ` and with τ-localization;
    * `Parτ(α) = Parσ(π(α))`;
    * plus the inverse and composition laws.
* **[open]**
  * Lemma 2.44 / Lemma 2.50.2 for `·̄`, for the fine localization and for `ζ^τ_α`. See discrepancy 3 below: for
    `σ = 1` these fail, so they need `σ ∈ E`.
  * Def 2.45 onward: `Tτ↾α`, `ι_{τ,α}`, `λ^τ_α`, Lemmas 2.46–2.51 and translation `t^τ_α`. These were **not
    started**. The brief's "push as far through §2.3 as fits" stopped at Lemma 2.44.
  * `π ∘ log = log ∘ π` (in the brief) is not proved. It is not part of the paper's Lemma 2.44, and it fails at
    `α = τ`, `σ = 1`: `log(τ) = τ ↦ 1`, but `log(π τ) = log 1 = 0` (hand computation).
  * `coreBound = oneInf stdΩ` remains open, as before.

## Paper discrepancies and remarks

1. **Lemma 2.44 needs much less than the paper assumes.** All of the following hold for *any* two ladders, with
   no agreement of `Ωₖ` and `Ω'ₖ` for `k ≥ 1` and with no `τ ∈ E` or `σ ∈ E₁` [Lean]:
   * the order isomorphism, additivity, `*`- and `Par`-preservation;
   * localization commutation;
   * inverse and composition.

   `σ ≤ τ` is used only for surjectivity onto `Tσ`. The base transformation is purely structural: Lemma 2.26 has
   the same form in every system.
2. **`(<, +)`-isomorphism in the strong sense.** The paper does not spell out what "`+`" means. `BT.add_dom`
   proves `π(α + β) = π α + π β` for *all* `α, β` in the domain, not only for normal-form sums, and proves that
   the domain is closed under `+`.
3. **For `σ = 1`, `ζ` and `·̄` do not commute with `π_{1,τ}`.** This is a hand computation, not Lean-checked.
   * **Setup.** Take `τ = ε₀` and `σ = 1`, and put `η' = ϑτ(Ω₁) = ε_{ε₀+1}` and `α = ϑτ(η' + τ) = ω^{η'+τ}`.
     * `Par(α) = ∅`, so `α ∈ T_{ε₀}[1]`.
     * `π(α) = ϑ₁(ε₀ + 1) = ω^{ε₀+2}`, writing `ϑ₁` for the `ϑ₀` of the `τ = 1` system.
   * **`ζ`.** The paper gives:
     * `ζ^τ_α = logend(η' + τ) = log ε₀ = τ`, since `η' + τ < ϑτ(η')`, so `η' + τ` is not a sup point;
     * `ζ^1_{π α} = logend(ε₀ + 1) = 0`.

     But `π(τ) = 1 ≠ 0`.
   * **`·̄`.** `η = η' + τ` has `η₀ = τ ≠ 1`, and `η'` is a sup point. So `ᾱ = αₙ₋₁ = η'`, because the
     τ-localization of `α` is `(τ, η', α)`.
     * Then `π(ᾱ) = ϑ₁(Ω₁) = ε₀`.
     * But `π(α)` has `η₀ = 1`, so its bar is `ϑ₁(ε₀) = ω^{ε₀+1} ≠ ε₀`.
   * **Diagnosis.** The two failures have the same cause: the end summand `τ = ϑτ(0)` maps to `σ = 1`, which
     switches on the `η₀ = 1` clause of Def 2.34 and the `logend = 0` clause of Def 2.42. This is the same
     `-1+τ` phenomenon W4 found in Lemma 2.41.
   * **What the paper claims.** Def 2.43 allows `σ ∈ {1} ∪ E ∩ τ`, and Lemma 2.44 then claims commutation
     with `ζ`. Lemmas 2.48(e) and 2.50 are stated for `σ ∈ E ∩ τ`, where no conflict arises. The `ζ` and `·̄`
     claims of 2.44 should be read with `σ ∈ E`.
4. **Wilken's `Par` excludes `0`.** By Remark 2.25.5, `Par_{ε₀}(ε₀+ω+1) = {1, ω}`, so the `0` in
   `ε₀ = ϑ₀(ϑ₁(0))` is not a parameter. `ParMem.atom` therefore requires `α ≠ 0`. With that convention
   `par_example_sum` reproduces his example: with `t = ε₀`, the hypothesis `hpar` is the reading that `ε₀` has no
   parameters.
5. **A stale W4 docstring.** W4's `Wilken2021FineLoc` header docstring mentions `lastSplit_unique`, which W4 never
   proved. It now exists as `IsLastSplit.unique` and `lastSplit_eq` in `Wilken2021FineLex`. The W4 file was not
   edited.
6. **No mathematical error** was found in Lemma 2.40 or in the order, `+`, `Par` and localization parts of
   Lemma 2.44.

## Housekeeping

* No file outside the five listed was created or edited. W1–W4, `lakefile.toml` and `lanes/astra` are untouched.
* No `git add`/`commit`/`push`. Nothing was deleted. No network use.
* Refused shell commands:
  * a `grep -rn` over Mathlib plus `LogicUnity` (redone with the Grep tool);
  * a `lake build … | grep … > /tmp/w5_build.txt; wc -l` compound, rerun as a plain piped `lake build … | grep`.

  Neither wrote a file.
* `lanes/wilken2021/W5-base-change/` already contained `PROMPT.md`, `receipt.json`, `started.txt`, `stderr.txt` and
  `stream.jsonl` from the launcher. They were left as they were.

## Single next step for W6

**Prove that `π_{σ,τ}` commutes with `·̄` and `ζ` for `σ ∈ E` (Lemma 2.44 / 2.50.2).** Then fine localization
follows by induction along `fineIter`. The ingredients:

1. **Transfer the split `ξ = Δ + η`.**
   * Summands of domain elements are in the domain: induct on `BT`, then use `BT.recon`.
   * With `BT.add_dom` and `BT.facts`, this gives `π(lvl ξ) = lvl(π ξ)` and `π(ξ % Ω₁) = π ξ % Ω'₁`.
   * Divisibility by `Ω₁` is transported because `q ∣ x ↔ x = 0 ∨ q ≤ end(x)` for principal `q`, and `end` is
     preserved by `BT.inv_split`.
2. **Transfer `lastSplit`.** Use `BT.inv_split`. In the principal case, use `IsLastSplit 0 p p`.
3. **Transfer `IsSupPt Ω Δ η` for `η > 1`.** Go through `lemma_2_30`, `BT.inv_theta`, `BT.star_comm` and
   `BT.lt_iff`. For the converse, apply the same argument to `BT.flip`.
4. **Show `end(η) = 1 ↔ end(π η) = 1`.** This holds once `σ > 1`, because `1` is then a parameter fixed by `π`.
5. **Conclude.** `BarFirst` transfers, so `π(ᾱ) = (π α)‾` follows. Use `BT.loc_comm` in the second case of
   Def 2.34.

After that, start Def 2.45 (`Tτ↾α`, `ι_{τ,α}`), built as a `BT`-style relation with a parameter rule for
`ξ < α`.

## Verbatim `#print axioms` output (the 86 new theorems)

```
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:393:0: 'LogicUnity.CrossRepo.Wilken2021.add_mod_opow_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:394:0: 'LogicUnity.CrossRepo.Wilken2021.principal_eq_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:395:0: 'LogicUnity.CrossRepo.Wilken2021.dvd_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:396:0: 'LogicUnity.CrossRepo.Wilken2021.IsLastSplit.not_lt_end' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:397:0: 'LogicUnity.CrossRepo.Wilken2021.IsLastSplit.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:398:0: 'LogicUnity.CrossRepo.Wilken2021.IsLastSplit.ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:399:0: 'LogicUnity.CrossRepo.Wilken2021.lastSplit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:400:0: 'LogicUnity.CrossRepo.Wilken2021.IsLastSplit.append' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:401:0: 'LogicUnity.CrossRepo.Wilken2021.IsSupPt.principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:402:0: 'LogicUnity.CrossRepo.Wilken2021.fineGapAt_of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:403:0: 'LogicUnity.CrossRepo.Wilken2021.fineGapAt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:404:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:405:0: 'LogicUnity.CrossRepo.Wilken2021.FineLexLT.irrefl' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:406:0: 'LogicUnity.CrossRepo.Wilken2021.FineLexLT.asymm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:407:0: 'LogicUnity.CrossRepo.Wilken2021.fineLen_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:408:0: 'LogicUnity.CrossRepo.Wilken2021.fineLoc_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:409:0: 'LogicUnity.CrossRepo.Wilken2021.fineIter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:410:0: 'LogicUnity.CrossRepo.Wilken2021.fineChain_through' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:411:0: 'LogicUnity.CrossRepo.Wilken2021.fineLex_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:412:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_40' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021FineLex.lean:413:0: 'LogicUnity.CrossRepo.Wilken2021.lemma_2_40'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:525:0: 'LogicUnity.CrossRepo.Wilken2021.add_lt_principal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:526:0: 'LogicUnity.CrossRepo.Wilken2021.not_principal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:527:0: 'LogicUnity.CrossRepo.Wilken2021.summand_add_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:528:0: 'LogicUnity.CrossRepo.Wilken2021.summand_lift_end' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:529:0: 'LogicUnity.CrossRepo.Wilken2021.lt_split_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:530:0: 'LogicUnity.CrossRepo.Wilken2021.add_lt_add_of_lt_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:531:0: 'LogicUnity.CrossRepo.Wilken2021.cmp_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:532:0: 'LogicUnity.CrossRepo.Wilken2021.eq_iff_of_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:533:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:534:0: 'LogicUnity.CrossRepo.Wilken2021.lt_Omega_iff_of_level' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:535:0: 'LogicUnity.CrossRepo.Wilken2021.Omega0_le_thetaLim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:536:0: 'LogicUnity.CrossRepo.Wilken2021.starLim_lt_iff'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:537:0: 'LogicUnity.CrossRepo.Wilken2021.le_starLim_iff'' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:538:0: 'LogicUnity.CrossRepo.Wilken2021.BT.facts' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:539:0: 'LogicUnity.CrossRepo.Wilken2021.BT.dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:540:0: 'LogicUnity.CrossRepo.Wilken2021.BT.window' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:541:0: 'LogicUnity.CrossRepo.Wilken2021.BT.ge_Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:542:0: 'LogicUnity.CrossRepo.Wilken2021.BT.sub_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:543:0: 'LogicUnity.CrossRepo.Wilken2021.BT.sub_bwd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:544:0: 'LogicUnity.CrossRepo.Wilken2021.BT.lt_iff_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:545:0: 'LogicUnity.CrossRepo.Wilken2021.BT.lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:546:0: 'LogicUnity.CrossRepo.Wilken2021.BT.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:547:0: 'LogicUnity.CrossRepo.Wilken2021.BT.eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:548:0: 'LogicUnity.CrossRepo.Wilken2021.BT.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:549:0: 'LogicUnity.CrossRepo.Wilken2021.BT.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:550:0: 'LogicUnity.CrossRepo.Wilken2021.baseT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseChange.lean:551:0: 'LogicUnity.CrossRepo.Wilken2021.BT.star_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:511:0: 'LogicUnity.CrossRepo.Wilken2021.ParMem.lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:512:0: 'LogicUnity.CrossRepo.Wilken2021.ParMem.inv_low' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:513:0: 'LogicUnity.CrossRepo.Wilken2021.ParMem.of_summand' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:514:0: 'LogicUnity.CrossRepo.Wilken2021.ParMem.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:515:0: 'LogicUnity.CrossRepo.Wilken2021.BT.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:516:0: 'LogicUnity.CrossRepo.Wilken2021.BT.inv_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:517:0: 'LogicUnity.CrossRepo.Wilken2021.BT.inv_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:518:0: 'LogicUnity.CrossRepo.Wilken2021.principal_dvd_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:519:0: 'LogicUnity.CrossRepo.Wilken2021.BT.mk_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:520:0: 'LogicUnity.CrossRepo.Wilken2021.BT.add_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:521:0: 'LogicUnity.CrossRepo.Wilken2021.BT.add_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:522:0: 'LogicUnity.CrossRepo.Wilken2021.BT.flip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:523:0: 'LogicUnity.CrossRepo.Wilken2021.baseT_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:524:0: 'LogicUnity.CrossRepo.Wilken2021.BT.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:525:0: 'LogicUnity.CrossRepo.Wilken2021.BT.tsub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:526:0: 'LogicUnity.CrossRepo.Wilken2021.BT.recon' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:527:0: 'LogicUnity.CrossRepo.Wilken2021.BT.total_summand' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:528:0: 'LogicUnity.CrossRepo.Wilken2021.BT.total' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:529:0: 'LogicUnity.CrossRepo.Wilken2021.BT.surj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:530:0: 'LogicUnity.CrossRepo.Wilken2021.BT.iso' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:531:0: 'LogicUnity.CrossRepo.Wilken2021.baseT_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:532:0: 'LogicUnity.CrossRepo.Wilken2021.baseT_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:533:0: 'LogicUnity.CrossRepo.Wilken2021.parMem_split_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:534:0: 'LogicUnity.CrossRepo.Wilken2021.parMem_theta_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:535:0: 'LogicUnity.CrossRepo.Wilken2021.BT.par_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:536:0: 'LogicUnity.CrossRepo.Wilken2021.par_example_atom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseAdd.lean:537:0: 'LogicUnity.CrossRepo.Wilken2021.par_example_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:110:0: 'LogicUnity.CrossRepo.Wilken2021.BT.Omega0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:111:0: 'LogicUnity.CrossRepo.Wilken2021.BT.isTheta0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:112:0: 'LogicUnity.CrossRepo.Wilken2021.BT.arg0_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:113:0: 'LogicUnity.CrossRepo.Wilken2021.BT.locNext_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:114:0: 'LogicUnity.CrossRepo.Wilken2021.BT.loc_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:115:0: 'LogicUnity.CrossRepo.Wilken2021.BT.locLen_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:116:0: 'LogicUnity.CrossRepo.Wilken2021.baseT_loc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021BaseLoc.lean:117:0: 'LogicUnity.CrossRepo.Wilken2021.baseT_locLen' depends on axioms: [propext, Classical.choice, Quot.sound]
```
