# W2 — Wilken 2021 §2.1 completed: comparison, Theorem 2.13, end-extension, direct limit

Session date 2026-12-16. Source read: `gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`
§2.1 (lines 466–788) and the opening of §2.2 (lines 789–857, only to choose the W3 step).
The work is clean-room and ordinal-only. It imports only W1's `Wilken2021{Theta,OneInf}` (via `Hull`) and
Mathlib (`Mathlib.Order.Lattice.Nat` for `Nat.sInf`). No `Partrec`/`Program` and no legacy `Alexander313/Wilken/`
file is used, and no W1 file was edited.

## Files created (only these)

| file | lines | content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021Compare.lean` | 566 | Lemma 2.2(a), ANF summands / Lemma 2.3(c), principal decomposition, Cor 2.8, Lemma 2.7 for all of `Tⁿₘ₊₁`, **Lemma 2.11(b)**, semantic `α*`, **Lemma 2.10(b,c,d)**, **Lemma 2.11(a)** |
| `lean/LogicUnity/CrossRepo/Wilken2021Segment.lean` | 207 | `Θⁿₘ(k)` strictly increasing, **Theorem 2.13**, **Corollary 2.14**, the end-extension domain `dom` |
| `lean/LogicUnity/CrossRepo/Wilken2021EndExt.lean` | 322 | **Lemma 2.15** (functions and hulls), **Corollary 2.16**, `θⁿₘ = ϑⁿ⁺¹ₘ(θⁿₘ₊₁) = Θⁿ⁺¹ₘ(1)`, `θⁿₘ < θⁿ⁺¹ₘ` |
| `lean/LogicUnity/CrossRepo/Wilken2021Limit.lean` | 237 | **Def 2.17** (`thetaLim`, `thetaLimSup`, `TLim`), **Theorem 2.18**, **Corollary 2.19**, **Convention 2.20** for `oneInf` |
| `lanes/wilken2021/W2-theta-endext/REPORT.md` | — | this report |

Total: 1332 new Lean lines and 74 public theorems.

## Build

Each module was built individually with
`cd …/logic-unity/lean && …/leanprover-lean4-v4.32.0-rc1/bin/lake build LogicUnity.CrossRepo.Wilken2021<Name>`,
and then all four together:
`lake build LogicUnity.CrossRepo.Wilken2021{Compare,Segment,EndExt,Limit}` → `Build completed successfully (954 jobs).`

* A grep of the four files for `sorry|admit|native_decide|^axiom |set_option` finds 0 matches.
* The build output contains no warning lines for any of the four files. That includes linter warnings: I removed the
  deprecated `push_neg`, `Ordinal.induction`, `Ordinal.not_lt_zero` and the unused-variable / unused-section-variable
  hits.

## Method (why no term syntax was needed)

Wilken's §2.1 proofs (in [55]) run on term syntax: `Pⁿₘ(ξ)`, unique normal forms, recursion on term build-up.
I replaced every such use with a **semantic** argument on the inductive hull predicate `Hull` of W1:

* **Lemma 2.11(b)** (`hull_closed`) is proved by induction on `α`, and inside that by induction on the hull. The
  invariant is: "every `x ∈ Cⁿₘ(α,β)` lies in `Cⁿₘ(ξ₀, η)` for *every* bound `ξ₀`, from parameters `η ⊆ Cⁿₘ(α,β)`,
  `η < Ωₘ₊₁`." Self-applications `ϑ(ζ)` with `ζ ≥ ξ₀` are turned into parameters.
* **`α*`** is defined semantically: `star Ω n m ξ := sInf {δ | ξ ∈ Cⁿₘ(0, δ+1)}`.
  `Cⁿₘ(0, ·)` has no self clause, so it is exactly "terms built from parameters with the higher `ϑₖ` only". This is
  Wilken's `max((Pⁿₘ(ξ)\Ωₘ)∪{0})`.
* **Injectivity and comparison** are hull-theoretic one-liners. For `α < γ`, both collapsed:
  `ϑα < ϑγ ↔ α ∈ C(γ, ϑγ)` (`theta_lt_theta_iff`). From this, Wilken's `α*`-criterion follows through
  `mem_iff_star`.
* **End-extension** (`agree`): descending induction on `m`, then induction on `α`, with three lemmas:
  * `easy_incl`: `Cⁿ ⊆ Cⁿ⁺¹`, using Cor 2.14.
  * `K_agree`: on `Tⁿₘ₊₁` the parameter hulls `Cⁿₘ(0,η)` and `Cⁿ⁺¹ₘ(0,η)` agree. This is an induction on the
    `n`-derivation, carried through ANF summands. It uses principal decomposition, the level of a collapsed value, and
    injectivity of `ϑⁿ⁺¹ₖ`.
  * `low_agree`: the two hulls agree below `Ωₘ₊₁`, by induction on the ordinal, using `ξ ∈ Cⁿ⁺¹ₘ(0, ϑⁿ⁺¹ₘ(ξ))`.

## Exact statements of the main results (`[Lean]`, namespace `LogicUnity.CrossRepo.Wilken2021`)

The notation is W1's: `C Ω n m α β = Cⁿₘ(α,β)`, `theta Ω n m = ϑⁿₘ`, `bigTheta Ω n k m = Θⁿₘ(k)`,
`thetaSup Ω n m = θⁿₘ`. New definitions:

```lean
def Tp (Ω) (n m : ℕ) : Ordinal → Prop := C Ω n m 0 (Ω (m + 1))          -- Tⁿₘ₊₁ (Cor 2.8 form)
def T  (Ω) (n m : ℕ) : Ordinal → Prop := C Ω n m (Ω (m + 2)) 0          -- Tⁿₘ  (Def 2.5)
def Summand (e x : Ordinal) : Prop := ω ^ e ≤ x % ω ^ (e + 1)           -- ω^e is an ANF summand of x
noncomputable def rho  (Ω) (n m) (α β) := sInf {x | ¬ (C Ω n m α β x ∧ x < Ω (m + 1))}
noncomputable def star (Ω) (n m) (ξ)   := sInf {δ | C Ω n m 0 (δ + 1) ξ}                  -- ξ*ⁿₘ
noncomputable def dom  (Ω) (n k) := if k + 1 < n then thetaSup Ω n (k + 1) else Ω (k + 1)
def Agree (Ω) (n k) : Prop := ∀ ξ < dom Ω n k, theta Ω n k ξ = theta Ω (n + 1) k ξ
noncomputable def thetaLimSup (Ω) (m) := ⨆ d : ℕ, thetaSup Ω (d + m + 1) m                 -- θₘ
noncomputable def thetaLim (Ω) (m) (α) := theta Ω (limIndex Ω m α) m α                    -- ϑₘ
inductive TLim (Ω) (m) : Ordinal → Prop   -- Tₘ: lowΩ | add | high (m ≤ k, ξ < Ω (k+2)) ↦ thetaLim Ω k ξ
noncomputable def nest (Ω) (n m) := if m < n then thetaLim Ω m (nest Ω n (m+1)) else thetaLim Ω m 0
```

All of the following assume `L : Ladder Ω`.

* **Lemma 2.2(a)** `Hull.of_subset : (∀ y < δ, Hull … α β y) → Hull … α δ x → Hull … α β x`.
* **Lemma 2.3(c)**: `summand_mem (hm : m < n) : C Ω n m α β x → ∀ e, Summand e x → C Ω n m α β (ω ^ e)`
  and `mem_of_summands : (∀ e, Summand e x → C Ω n m α β (ω ^ e)) → C Ω n m α β x`.
* **Cor 2.8 / Lemma 2.7**:
  * `lift : m ≤ k → k < N → β ≤ Ω (m+1) → C Ω N m α β x → Tp Ω N k x`
  * `Tp_iff_T : m + 1 < n → (Tp Ω n m x ↔ T Ω n (m+1) x)`
  * `theta_lt_of_Tp : k < N → Tp Ω N k ξ → theta Ω N k ξ < Ω (k+1)`
* **Lemma 2.11(b)** `hull_closed (hm : m < n) (α) : ∀ β, β < Ω (m+1) → ∀ x, C Ω n m α β x → x < Ω (m+1) → ∀ y < x, C Ω n m α β y`.
* `theta_sub : η < Ω (m+1) → C Ω n m ζ η ζ → ∀ y < theta Ω n m ζ, C Ω n m ζ η y`.
* **Lemma 2.10(d), injectivity** `theta_injective : theta α < Ω (m+1) → theta γ < Ω (m+1) → theta α = theta γ → α = γ`.
* **Lemma 2.10(b)** `mem_iff_star : β < Ω (m+1) → Tp Ω n m ξ → (C Ω n m α β ξ ↔ C Ω n m α β (star Ω n m ξ))`.
* **Lemma 2.10(c)** `star_lt_theta : Tp Ω n m α → star Ω n m α < theta Ω n m α`.
* **Lemma 2.10(d)** `theta_lt_theta_iff_star : Tp Ω n m α → Tp Ω n m γ →
  (theta Ω n m α < theta Ω n m γ ↔ (α < γ ∧ star Ω n m α < theta Ω n m γ) ∨ theta Ω n m α ≤ star Ω n m γ)`.
* **Lemma 2.11(a)** `hull_star_eq : Tp Ω n m α → (C Ω n m α (star Ω n m α + 1) x ↔ C Ω n m α (theta Ω n m α) x)`.
* **Theorem 2.13** `T_iff_lt_thetaSup : m < n → x < Ω (m+1) → (T Ω n m x ↔ x < thetaSup Ω n m)`.
* **Cor 2.14** `lt_dom : m ≤ k → k < n → β ≤ Ω (m+1) → C Ω n m α β x → x < Ω (k+2) → x < dom Ω n k`.
* **Lemma 2.15**, in three parts:
  * `agree : ∀ m, m < n → Agree Ω n m`
  * `theta_endext : m < n → α < dom Ω n m → theta Ω n m α = theta Ω (n+1) m α`
  * `hull_endext : m < n → α ≤ dom Ω n m → β < Ω (m+1) → x < dom Ω n m → (C Ω n m α β x ↔ C Ω (n+1) m α β x)`
* **Lemma 2.15, first claim**:
  * `thetaSup_lt_succ : m < n → thetaSup Ω n m < thetaSup Ω (n+1) m`
  * `thetaSup_top_lt : m + 1 = n → thetaSup Ω n m < thetaSup Ω (n+1) n` (this is the case `m = n` under the
    convention `θⁿₙ := θⁿₙ₋₁`)
* **Cor 2.16**:
  * `T_subset : m < n → T Ω n m x → T Ω (n+1) m x`
  * `theta_agree_T : m ≤ k → k < n → T Ω n m ξ → ξ < Ω (k+2) → theta Ω n k ξ = theta Ω (n+1) k ξ`
* `bigTheta_one_eq : ∀ m, m < n → bigTheta Ω (n+1) 1 m = thetaSup Ω n m`, i.e. `Θⁿ⁺¹ₘ(1) = θⁿₘ`.
* **Def 2.17, well-definedness** `thetaLim_eq : m + 1 < n → α < thetaSup Ω n (m+1) → thetaLim Ω m α = theta Ω n m α`.
* **Theorem 2.18**:
  * `TLim_iff : TLim Ω m x ↔ ∃ n, m < n ∧ T Ω n m x`
  * `TLim_iff_lt : x < Ω (m+1) → (TLim Ω m x ↔ x < thetaLimSup Ω m)`
  * `thetaLimSup_eq_iSup_nest (m) : thetaLimSup Ω m = ⨆ d : ℕ, nest Ω (d + m + 1) m`
* **Cor 2.19**:
  * `thetaSup_eq_nest : m < n → thetaSup Ω n m = nest Ω n m`
  * `T_iff_lt_nest : m < n → x < Ω (m+1) → (T Ω n m x ↔ x < nest Ω n m)`
* **Conv 2.20**:
  * `oneInf_eq_iSup_nest : oneInf Ω = ⨆ d : ℕ, nest Ω (d + 1) 0`
  * `TLim_zero_iff_lt_oneInf : x < Ω 1 → (TLim Ω 0 x ↔ x < oneInf Ω)`

## Verbatim `#print axioms` output (the 74 new theorems)

```
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:533:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:534:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.principal_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:535:0: 'LogicUnity.CrossRepo.Wilken2021.not_lt_zero0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:536:0: 'LogicUnity.CrossRepo.Wilken2021.summand_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:537:0: 'LogicUnity.CrossRepo.Wilken2021.summand_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:538:0: 'LogicUnity.CrossRepo.Wilken2021.summand_opow_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:539:0: 'LogicUnity.CrossRepo.Wilken2021.eq_of_summand_opow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:540:0: 'LogicUnity.CrossRepo.Wilken2021.summand_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:541:0: 'LogicUnity.CrossRepo.Wilken2021.of_summands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:542:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.isSuccLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:543:0: 'LogicUnity.CrossRepo.Wilken2021.summand_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:544:0: 'LogicUnity.CrossRepo.Wilken2021.mem_of_summands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:545:0: 'LogicUnity.CrossRepo.Wilken2021.theta_lt_of_Tp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:546:0: 'LogicUnity.CrossRepo.Wilken2021.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:547:0: 'LogicUnity.CrossRepo.Wilken2021.Tp_top_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:548:0: 'LogicUnity.CrossRepo.Wilken2021.Tp_iff_T' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:549:0: 'LogicUnity.CrossRepo.Wilken2021.lt_sInf_iff_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:550:0: 'LogicUnity.CrossRepo.Wilken2021.closure_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:551:0: 'LogicUnity.CrossRepo.Wilken2021.hull_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:552:0: 'LogicUnity.CrossRepo.Wilken2021.theta_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:553:0: 'LogicUnity.CrossRepo.Wilken2021.lt_rho_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:554:0: 'LogicUnity.CrossRepo.Wilken2021.le_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:555:0: 'LogicUnity.CrossRepo.Wilken2021.rho_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:556:0: 'LogicUnity.CrossRepo.Wilken2021.mem_param_hull' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:557:0: 'LogicUnity.CrossRepo.Wilken2021.theta_lt_theta_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:558:0: 'LogicUnity.CrossRepo.Wilken2021.theta_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:559:0: 'LogicUnity.CrossRepo.Wilken2021.exists_star' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:560:0: 'LogicUnity.CrossRepo.Wilken2021.star_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:561:0: 'LogicUnity.CrossRepo.Wilken2021.star_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:562:0: 'LogicUnity.CrossRepo.Wilken2021.mem_iff_star' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:563:0: 'LogicUnity.CrossRepo.Wilken2021.star_lt_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:564:0: 'LogicUnity.CrossRepo.Wilken2021.lt_iff_star_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:565:0: 'LogicUnity.CrossRepo.Wilken2021.theta_lt_theta_iff_star' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Compare.lean:566:0: 'LogicUnity.CrossRepo.Wilken2021.hull_star_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:197:0: 'LogicUnity.CrossRepo.Wilken2021.union_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:198:0: 'LogicUnity.CrossRepo.Wilken2021.bigTheta_lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:199:0: 'LogicUnity.CrossRepo.Wilken2021.bigTheta_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:200:0: 'LogicUnity.CrossRepo.Wilken2021.lt_thetaSup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:201:0: 'LogicUnity.CrossRepo.Wilken2021.iterate_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:202:0: 'LogicUnity.CrossRepo.Wilken2021.bigTheta_mem_T' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:203:0: 'LogicUnity.CrossRepo.Wilken2021.T_iff_lt_thetaSup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:204:0: 'LogicUnity.CrossRepo.Wilken2021.lt_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:205:0: 'LogicUnity.CrossRepo.Wilken2021.Tp_of_lt_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:206:0: 'LogicUnity.CrossRepo.Wilken2021.dom_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Segment.lean:207:0: 'LogicUnity.CrossRepo.Wilken2021.T_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:307:0: 'LogicUnity.CrossRepo.Wilken2021.easy_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:308:0: 'LogicUnity.CrossRepo.Wilken2021.low_K' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:309:0: 'LogicUnity.CrossRepo.Wilken2021.level_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:310:0: 'LogicUnity.CrossRepo.Wilken2021.K_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:311:0: 'LogicUnity.CrossRepo.Wilken2021.low_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:312:0: 'LogicUnity.CrossRepo.Wilken2021.agree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:313:0: 'LogicUnity.CrossRepo.Wilken2021.theta_endext' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:314:0: 'LogicUnity.CrossRepo.Wilken2021.hull_endext' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:315:0: 'LogicUnity.CrossRepo.Wilken2021.T_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:316:0: 'LogicUnity.CrossRepo.Wilken2021.theta_agree_T' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:317:0: 'LogicUnity.CrossRepo.Wilken2021.dom_eq_bigTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:318:0: 'LogicUnity.CrossRepo.Wilken2021.thetaSup_eq_theta_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:319:0: 'LogicUnity.CrossRepo.Wilken2021.bigTheta_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:320:0: 'LogicUnity.CrossRepo.Wilken2021.thetaSup_lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:321:0: 'LogicUnity.CrossRepo.Wilken2021.thetaSup_top_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021EndExt.lean:322:0: 'LogicUnity.CrossRepo.Wilken2021.thetaSup_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:225:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:226:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_lt_thetaSup_top' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:227:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLim_eq_of_lt_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:228:0: 'LogicUnity.CrossRepo.Wilken2021.T_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:229:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:230:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_iff_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:231:0: 'LogicUnity.CrossRepo.Wilken2021.nest_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:232:0: 'LogicUnity.CrossRepo.Wilken2021.thetaSup_eq_nest' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:233:0: 'LogicUnity.CrossRepo.Wilken2021.T_iff_lt_nest' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:234:0: 'LogicUnity.CrossRepo.Wilken2021.thetaLimSup_eq_iSup_nest' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:235:0: 'LogicUnity.CrossRepo.Wilken2021.oneInf_eq_thetaLimSup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:236:0: 'LogicUnity.CrossRepo.Wilken2021.oneInf_eq_iSup_nest' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Limit.lean:237:0: 'LogicUnity.CrossRepo.Wilken2021.TLim_zero_iff_lt_oneInf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Grading

* **[Lean]** Everything listed above, for every `Ladder Ω`.
  * §2.1 is now Lean-checked through Lemma 2.2(a), 2.3(c), 2.7 (all of `Tⁿₘ₊₁`), Cor 2.8, Lemma 2.10(b,c,d)
    (with the semantic `α*`), 2.11(a,b), Theorem 2.13, Cor 2.14, Lemma 2.15 (both claims, including `m = n`),
    Cor 2.16, Def 2.17 (with well-definedness), Theorem 2.18 (all three claims), Cor 2.19 and Conv 2.20.
  * This closes W1's `[paper]` gap: `Tτ ∩ Ω₁ = θ₀ = oneInf` is now Lean-checked as `TLim_zero_iff_lt_oneInf`.
    For `τ = 1` (`stdLadder`) it holds by instantiation. I did not add a separate bridge theorem.
* **[paper / not formalized]**
  * Def 2.9's syntactic `Pⁿₘ` and Lemma 2.10(a) (well-definedness of `Pⁿₘ`). I did not formalize a term syntax.
    The identification `star Ω n m ξ = max((Pⁿₘ(ξ)\Ωₘ)∪{0})` is a reading claim, argued as follows. `Cⁿₘ(0,·)` is
    closed only under `+` and `ϑₖ` (`k>m`). By `Hull.exists_lt_of_isSuccLimit_beta`, `star+1` is the least
    parameter bound. Every consequence Wilken draws from `Pⁿₘ` in §2.1 (2.10(b,c,d), 2.11(a)) is Lean-checked for
    `star`.
  * Lemma 2.4 for `α > 0` (`ϑⁿₘ(1+α) = ω̄^{Ωₘ+α}`). It is not needed by 2.13–2.19. Only `α = 0` is done (W1's
    `theta_one`).
  * Lemma 2.6 (the inductive characterisation of `Tⁿₘ`) and the equality `Tⁿₘ₊₁ = Cⁿₘ(Ωₘ₊₂, Ωₘ₊₁)` in Cor 2.8.
    Both are easy and not needed. `Tⁿₘ ⊆ Tⁿₘ₊₁ = Cⁿₘ(0,Ωₘ₊₁)` *is* Lean-checked (`lift`, `Tp_iff_T`).
  * Def 2.21–Lemma 2.26 (term height, `Subτₘ`, `Pτₘ`, Lemma 2.26 for the limit `ϑₘ`), Remark 2.25/2.27.
* **[open]** Nothing that the brief listed for W2. `coreBound = oneInf stdΩ` (Thm 4.2 at `ι=1`) remains open, as
  in W1.

## Discrepancies and remarks (reading)

1. **Top-level domain (a generalization).** Wilken sets `θⁿₙ := θⁿₙ₋₁` and states Lemma 2.15 for
   `α < θⁿₘ₊₁`. At `m = n-1` my `dom Ω n (n-1) = Ωₙ`, which is strictly larger, and the agreement
   `ϑⁿₙ₋₁ = ϑⁿ⁺¹ₙ₋₁` holds on all of `Ωₙ`. The hull clause of Lemma 2.15 is also proved for `α ≤ dom` (inclusive).
2. **Lemma 2.11(b) holds for every `α`**, not only `α < Ωₘ₊₂`. The self-applications to `ζ ≥ ξ₀` are absorbed as
   parameters. Likewise Lemma 2.7 needs no `∩ Ωₘ₊₂`: every element of `Cⁿₘ(0,Ωₘ₊₁)` is collapsed
   (`theta_lt_of_Tp`).
3. **Cor 2.19's nested term uses `ϑₙ`, which does not exist in the system `Tⁿ`.** This is correct, and
   Lean-checked: `θⁿₘ = ϑⁿ⁺¹ₘ(θⁿₘ₊₁) = Θⁿ⁺¹ₘ(1)` (`thetaSup_eq_theta_dom`, `bigTheta_one_eq`). The equality is
   exact, not a supremum.
4. **Theorem 2.18's `sup_{n≥m}`** includes the term `n = m`, `ϑₘ(0) = Ωₘ`, which is redundant. I prove the `n > m`
   form. The two are equal because `Ωₘ < θᵐ⁺¹ₘ`.
5. **Lemma 2.10(b)** in Wilken reads `ξ ∈ C ⇔ Pⁿₘ(ξ) ⊆ C`. Mine reads `ξ ∈ C ⇔ ξ* ∈ C`. They are equivalent by
   2.11(b), since `Pⁿₘ(ξ) ⊆ Ωₘ₊₁` and `Ωₘ ⊆ C` [reading].
6. No mathematical error was found in §2.1. W1's text slip at line 455 is still the only editorial issue noticed.

## Housekeeping

* No file outside the five listed was created or edited. In particular `lakefile.toml`, the W1 files, `O*Gain2*`,
  `Rn*`, `HardyVeblen*` and the other excluded families were not touched.
* No `git add`, `git commit` or `git push` was run, and nothing was deleted.
* No network was used.

## Single next step for W3 (§2.2 Localization)

Prove **Lemma 2.26 for the limit functions** (`thetaLim Ω m` on `TLim Ω m ∩ Ω_{m+2}`):
* injectivity;
* values in `P ∩ [Ωₘ, Ωₘ₊₁)`;
* `α* < ϑₘ(α)`;
* the `α*`-comparison.

Define a limit star `starLim Ω m := star Ω n m` for `n` large. Its `n`-invariance on `Tⁿₘ₊₁` follows directly from
`K_agree` + `easy_incl` with `α = 0`. Then transport `theta_lt_theta_iff_star` through `thetaLim_eq_of_lt_dom` and
`T_subset`.

That lemma is the "used without further mention" tool for §2.2. Once it holds, Lemma 2.29
(`ϑ₀(Δ+η) ∈ E ↔ Δ > 0`) and the localization sequence of Def 2.32 can be built on `star`/`Hull.principal_cases`.
