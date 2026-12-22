# W10 — partial completion at wrap-up

[Lean] Created the following files (repo-relative), checked individually with `check_lean` in dependency order; each final check passed with zero warnings, errors or integrity hits. Scratch oleans built except for the last file, which was checked without emitting an olean.

1. `lean/LogicUnity/CrossRepo/Wilken2021MuProbe.lean` — low collapse interval and IT division (not a scratch test).
2. `lean/LogicUnity/CrossRepo/Wilken2021MuNormal.lean` — imports MuProbe.
3. `lean/LogicUnity/CrossRepo/Wilken2021MuLaws.lean` — imports MuNormal.
4. `lean/LogicUnity/CrossRepo/Wilken2021Mu.lean` — imports MuLaws and the three assigned upstream modules.
5. `lean/LogicUnity/CrossRepo/Wilken2021MuChi.lean` — imports MuLaws; separate branch.
6. `lean/LogicUnity/CrossRepo/Wilken2021MuLambda.lean` — imports MuChi. Not yet re-exported by Mu; import MuLambda as well as Mu to see all results.
7. `lanes/openai/W10-mu-operators/REPORT.md`.

## [Lean] Public API and checks

Namespace `LogicUnity.CrossRepo.Wilken2021`. Below, statements use shared binder abbreviations: `L : Ladder Ω`, `M : Ladder A`, `N : Ladder B`, `e : A 0 = α`, `t : IsTheta0 Ω α`, `d : argD Ω α ≠ 0`, `s : ∀ i, A (i+1) = Ω (i+1)`. Write `I := iotaT Ω A (argD Ω α)`, `μ := muOp Ω A α`, `λ := lambdaOp Ω A α`. Ordinals are universe zero; `k,n,i` are naturals unless otherwise specified. **Each** public theorem listed below has a trailing `#print axioms` checked with output `'LogicUnity.CrossRepo.Wilken2021.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]` exactly.

MuProbe:
- `mu_eps_succ L m : ω ^ Ω (m+1) = Ω (m+1)`.
- `mu_mul_closed (h : ω ^ x = x) : IsPrincipal (· * ·) x`.
- `IT.divideOmega L M (hi : A 0 < oneInf Ω) (lo : Ω 0 ≤ A 0) (ea : ω ^ A 0 = A 0) (t : IT Ω A n x y) (d : Ω 1 ∣ x) : ∃ k q r, IT Ω A k q r ∧ x = Ω 1 * q ∧ y = A 0 * r`.

MuNormal: `muOp` uses `q := argD Ω α / Ω 1`, `x := iotaT Ω A (limPart q)`, value `ω ^ (x + ↑(chi A x) + q % ω)`. `muBase τ α := muOp (baseΩ τ) (baseΩ α) α`; `muExt Ω α`, `lambdaExt Ω α` use `baseΩ α` off the endpoint and `infOp α` there. `lambdaUpsilon i := upsilon (i+1)` is the separate limit-index clause, totalized on all indices.
- `muExt_oneInf : muExt Ω (oneInf Ω) = infOp (oneInf Ω)`.
- `lambdaExt_oneInf : lambdaExt Ω (oneInf Ω) = infOp (oneInf Ω)`.
- `muOp_isPrincipal : IsPrincipal (· + ·) μ`.
- `muOp_eq L (hx : ω ∣ x) (h : argD Ω α = Ω 1 * (x + ↑k)) : μ = ω ^ (iotaT Ω A x + ↑(chi A (iotaT Ω A x)) + ↑k)`.
- `mu_normal L M e t d : ∃ x : Ordinal.{0}, ∃ k : ℕ, ω ∣ x ∧ x + ↑k ≠ 0 ∧ I = α * (x + ↑k) ∧ μ = ω ^ (x + ↑(k + chi A x))`.
- `omega_le_muOp L M e t d : ω ≤ μ`; `one_lt_muOp L M e t d : 1 < μ`.
- `mu_log_pow a : logend (ω ^ a) = a`.
- `lemma_3_14a L M e t d : I = rhoOp A μ ∧ λ = rhoOp A μ + zetaDeg Ω α`.

MuLaws:
- `lemma_3_7_bounds L M e t d : μ < alphaPlus Ω α ∧ μ < oneInf A`.
- `lemma_3_14b L M e t d : (∀ β ≤ μ, rhoOp A β ≤ λ) ∧ (∀ β < μ, chi A β = 0 → rhoOp A β + α ≤ λ)`.
- `lemma_3_14c L M e t d : (μ < α → α ≤ λ ∧ λ < α * α) ∧ (α ≤ μ → ∀ δ : Ordinal.{0}, ω ^ δ = δ → (δ ≤ μ ↔ δ ≤ λ))`.
- `lemma_3_14d L M e t d (f : ω ^ λ = λ) (l : α < λ) : μ = if chi A λ = 1 then λ * ω else λ`.

Mu:
- `muOp_from_lambda L M e t d : μ = ω ^ (λ / α + ↑(chi A (limPart (λ / α))))`.
- `lemma_3_8 L M N s (hτ : ω ^ Ω 0 = Ω 0) (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) (l : A 0 < β) (h : β < alphaPlus Ω (A 0)) (p : IsPrincipal (· + ·) β) (e : B 0 = β) : muOp Ω B β = muOp A B β`.
- `BT.eq_of_base_eq M N (e : A 0 = B 0) (b : BT A B n x y) (l : x < A 1) : x = y`.
- `muOp_independent L M N e (f : B 0 = α) t d : μ = muOp Ω B α`.

MuChi:
- `IT.down_shift L M (hi : A 0 < oneInf Ω) (ea : ω ^ A 0 = A 0) (h : IT Ω A n x y) (d : x < thetaLimSup Ω (i+2)) : ChiDown Ω (i+1) x ↔ ChiDown A i y`.
- `lemma_3_5b L M (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) (h : TRestr Ω (A 0) x) (j : chi A (iotaT Ω A x) = 1) : chi Ω x = 0`.

MuLambda:
- `mu_upper_theta L M s (p : 0 < i) : thetaLim A i = thetaLim Ω i`. Private `readZero` also checks the translated χ branch on `(A 0, alphaPlus Ω (A 0))`.

## Scope / next step

[paper] Wilken 2021 lines 1296–1393, especially 3.6, 3.14 and endpoint clauses of 3.15. The algebraic normal form required proving actual division transport, not assuming ι preserves arbitrary multiplication.

[open] 3.5(a) λ clause and 3.9 base commutation are not complete. 3.7 has the requested oneInf alternative, not the stronger paper successor or height claims. 3.8 uses W9's shared-upper-cardinal and epsilon-base assumptions. No combined re-export of the Chi branch yet. No 3.10 attempted (reserved for W12). No changes to upstream files.

**Single next step:** finish 3.5(a) by coupling MuChi's private `walkIT` with MuLambda's `readZero` and `mu_upper_theta` on the restricted walk below α⁺. The obstacle is propagating the restriction and termination to the parameter, especially when the walk hits α rather than a strict parameter. Then re-export MuLambda from Mu. For 3.9, the missing independent ingredient is a commuting IT/BT square with moving base parameters, not just equality of upper ladders.
