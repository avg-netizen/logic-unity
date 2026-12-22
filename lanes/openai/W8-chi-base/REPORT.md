# W8 — base commutation and υ-segments

Created `lean/LogicUnity/CrossRepo/Wilken2021ChiBase.lean`, `lean/LogicUnity/CrossRepo/Wilken2021UpsilonInf.lean`, `lanes/openai/W8-chi-base/REPORT.md`.

[paper] Wilken 2021 §§3.1–3.2, Lemmas 3.4 and 3.13, Definition 3.23 and its following identity. The concurrent-lane ban on reading prior source files took precedence over the conflicting reading list; used compiled interfaces via the required imports.

[Lean] All public statements below are in `LogicUnity.CrossRepo.Wilken2021`. Notation for this inventory: `B x y := ∃ m, BT Ω Ω' m x y`, `t := BT Ω Ω' n x x'`, `S := TSub Ω (Ω' 0) x`, `π := baseT Ω Ω'`, `P := IsPrincipal (· + ·)`. Ladders `L : Ladder Ω`, `L' : Ladder Ω'` throughout ChiBase. Ordinals are universe 0.

## ChiBase [Lean]

- `BT.tEnd_comm`: t → B (tEnd x) (tEnd x').
- `BT.thArg_comm`: t → P x → Ω 0 ≤ x → (thArg Ω x).1 = (thArg Ω' x').1 ∧ (thArg Ω x).2 < thetaLimSup Ω ((thArg Ω x).1 + 1) ∧ B (thArg Ω x).2 (thArg Ω' x').2.
- `BT.splitAt_comm`: ∀ i, t → B (lvl Ω i x) (lvl Ω' i x') ∧ B (x % Ω (i+1)) (x' % Ω' (i+1)).
- `BT.isSupPtAt_comm`: 1 < Ω i → 1 < Ω' i → BT Ω Ω' j D D' → t → Ω (i+1) ∣ D → Ω' (i+1) ∣ D' → x < Ω (i+1) → D+x < thetaLimSup Ω (i+1) → (IsSupPtAt Ω i D x ↔ IsSupPtAt Ω' i D' x').

Remaining ChiBase statements assume `ω ^ Ω 0 = Ω 0`, `ω ^ Ω' 0 = Ω' 0`; no base ordering.

- `BT.chiDown_comm`: t → x < thetaLimSup Ω (i+1) → (ChiDown Ω i x ↔ ChiDown Ω' i x').
- `BT.chiStep_comm`: t → B (chiStep Ω x) (chiStep Ω' x').
- `BT.chi_eq`: t → chi Ω' x' = chi Ω x.
- `lemma_3_4`: S → chi Ω' (π x) = chi Ω x.
- `lemma_3_4_dual`: S → chiDual Ω' (π x) = chiDual Ω x.
- `BT.rhoOp_comm`: t → x < Ω 1 → B (rhoOp Ω x) (rhoOp Ω' x').
- `lemma_3_13_mem`: S → x < oneInf Ω → TSub Ω (Ω' 0) (rhoOp Ω x).
- `lemma_3_13_eq`: S → x < oneInf Ω → π (rhoOp Ω x) = rhoOp Ω' (π x).

[Lean] The level-zero logarithm theorem alone does not cover higher walks. The proof transports the zero test via the last summand, characterizes nonzero supremum points via θ and argument comparison, and synchronizes all finite iterates. For ρ it splits off equal finite tails and uses Lemma 2.51 on nonfixed exponents, logarithm commutation on fixed ones.

## UpsilonInf [Lean]

- `oneInf_eq_of_base_eq`: Ladder Ω → Ladder Ω' → Ω 0 = Ω' 0 → oneInf Ω = oneInf Ω'.
- `infOp_eq_oneInf`: Ladder Ω → IsE1 (Ω 0) → infOp (Ω 0) = oneInf Ω.
- `infOp_mono_le`: IsE1 σ → IsE1 τ → σ ≤ τ → infOp σ ≤ infOp τ.
- `infOp_le_of_lt_infOp`: IsE1 σ → IsE1 τ → σ ≤ τ → τ < infOp σ → infOp τ ≤ infOp σ.
- `infOp_eq_of_mem_Ico`: IsE1 σ → IsE1 τ → σ ≤ τ → τ < infOp σ → infOp τ = infOp σ.
- `infOp_eq_upsilon_succ`: IsE1 τ → upsilon ξ ≤ τ → τ < upsilon (ξ+1) → infOp τ = upsilon (ξ+1).
- `infOp_mem_range_upsilon`: IsE1 τ → infOp τ ∈ Set.range upsilon.
- `no_upsilon_between_infOp`: IsE1 τ → ∀ ζ, ¬ (τ < upsilon ζ ∧ upsilon ζ < infOp τ).

`upsilonSeg : Ordinal → Ordinal × ℕ`; write `s α := upsilonSeg α`, `I α := (s α).1 + (s α).2`, `M a := a = 0 ∨ Order.IsSuccLimit a`.

- `upsilonSeg_spec`: ∀ α, M (s α).1 ∧ upsilon (I α) ≤ α ∧ α < upsilon (I α + 1).
- `upsilonSeg_unique`: M a → upsilon (a+m) ≤ α → α < upsilon (a+m+1) → s α = (a,m), m : ℕ.
- `upsilonSeg_mono`: α ≤ β → toLex (s α) ≤ toLex (s β).
- `upsilonSeg_eq_zero_iff`: s α = (0,0) ↔ α < upsilon 1.
- `infOp_eq_upsilonSeg`: IsE1 τ → infOp τ = upsilon (I τ + 1).

[Lean] The main obstacle was that changing the base changes the self-collapse. After synchronizing higher levels, at stage m+1 use D = bigTheta Ω (m+1) 1 1. Its collapse is thetaSup Ω m 0, eventually above the enlarged base. The shifted comparison θ'₀(a) ≤ θ₀(D+a) gives finite-stage inclusion; no unshifted monotonicity assumption is required.

[Lean] Final `check_lean` with `build_olean: true` passed both modules, zero warnings/errors, empty integrity hits. For every name above (12 + 13 theorems), `#print axioms` output was `'LogicUnity.CrossRepo.Wilken2021.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`. Intermediate elaboration errors and deprecation warnings resolved.

[open] No remaining W8 proof targets. Next step: integrator rebuild both modules in the combined tree.
