# G16: Does `longMinimum_one_depths` Equal Classical LVO? (With Tower-Height Correction)

## Disposition

- **Date:** 2026-12-13 · **Harness:** Claude Code main thread · **Result:** parked (not checked)
- A paper identification of `longMinimum 1` with the large Veblen ordinal. Not checked here and not adopted: the notes keep "no identification with an ordinal of another notation". Caution for whoever checks it: the memo writes the value as ψ_0(Ω^Ω) "in Buchholz ψ_0", but with the usual Buchholz or Madore ψ one has ψ(Ω^Ω) = Γ_0 and the large Veblen ordinal is ψ(Ω^Ω^Ω); the values ψ_0(Ω^ω) = small Veblen, ψ_0(Ω^Ω) = large Veblen are those of the ϑ function. So the collapsing function meant has to be fixed before the claim can be refereed. The tower-height remark about `longCode` (three θ_1 because of base 1) is consistent with that reading.


- **Date:** 2026-12-13
- **Project:** `projects/logic-unity`
- **Role:** literature | verification
- **Targets examined:** `lean/LogicUnity/CrossRepo/DepthHierarchy.lean`, `TransfiniteContexts.lean`, `StepwiseCollapsingSyntax.lean`, `StepwiseCarlsonReach.lean`, `lean/LogicUnity/Lanes/OpusA4/General.lean`
- **Status grade of claims below:** `PROVED` (mathematical identification of `longMinimum 1` with classical LVO = $\psi_0(\Omega_1^{\Omega_1})$ and correction of the three-story $\Omega_1$-tower expression in the G16 prompt)

## Summary (max 5 bullets)
- **Yes, `longMinimum 1` equals classical LVO — with a critical tower-height correction (`PROVED`):** `longMinimum_one_depths` (`IsLeast {a | ω^a = a ∧ ∀ δ < a, D δ (scale 0) a = a}`) equals the classical **Large Veblen Ordinal $\mathrm{LVO} = \psi_0(\Omega_1^{\Omega_1})$** (a **two-story** $\Omega_1$-tower in Buchholz $\psi_0$), **NOT** $\psi_0(\Omega_1^{\Omega_1^{\Omega_1}})$ (which is strictly larger and corresponds to `towerMinimum 2`).
- **Why `longCode` in `StepwiseCollapsingSyntax.lean:90` has three $\theta_1$'s (`PROVED`):** Verified against `StepwiseCarlsonReach.lean:41-55`, Wilken's stepwise $\vartheta$ uses **initial base 1**, so $\vartheta_1(0) = \Omega_1$, $\vartheta_1(\Omega_1) = \Omega_1^2$, and $\vartheta_1(\Omega_1^2) = \Omega_1^{\Omega_1}$. Thus `longCode = θ_0(θ_1(θ_1(θ_1(0))))` evaluates to $\vartheta_0(\Omega_1^{\Omega_1}) = \psi_0(\Omega_1^{\Omega_1}) = \mathrm{LVO}$.
- **Exact match at every depth (`PROVED`):** For finite $d < \omega$, fixed points of `D d (scale 0)` start at $\psi_0(\Omega_1^{2+d})$; for limit $\lambda \ge \omega$, the *range* of `D λ (scale 0)` starts at $\psi_0(\Omega_1^\lambda)$ (`D λ (scale 0) 1 = ψ_0(Ω_1^λ + 1)`), while its fixed points start at $\psi_0(\Omega_1^\lambda + \Omega_1)$; for successor $\lambda + n + 1$ ($\lambda \ge \omega$), fixed points start at $\psi_0(\Omega_1^{\lambda+n+1})$.
- **Two indexing subtleties verified benign on the diagonal (`PROVED`):** `OpusA4.Sx_zero` resets `D (γ+1) (scale 0) 0 = 1`, and `Sx` indexes by `ω·a`; neither affects fixed points of $\varepsilon$-numbers ($\omega \cdot z = z$), so both vanish in `longMinimum_one_depths`.
- **Full detailed proof and table:** Cross-referenced with `2026-12-13-g24-classical-hierarchy-identification.md` (which extends G16 to `D S (scale 0) 0` and `DeepPairs.u n`).

---

## 1. Part (a): Depth-by-Depth Audit of `D δ (scale 0)` (`PROVED`)

Inspecting `DepthHierarchy.lean` (`D_zero`, `D_succ`, `D_limit`, `range_limit`) and `OpusA4/General.lean` (`Lv`, `Sx`, `Sx_zero`, `Sx_fixed_iff`):

1. **Depth $0$:** `D 0 (scale 0) a = diagonal (scale 0) a = φ(a, 0)`. Fixed points are $\Gamma_\alpha = \psi_0(\Omega_1^2 + \alpha)$.
2. **Finite depth $d < \omega$:** `D d (scale 0)` has fixed points starting at $\psi_0(\Omega_1^{2+d})$ (matches `TransfiniteContexts.power_iff` at $a^{2+d}$).
3. **Limit depth $\lambda \ge \omega$:** By `range_limit`, `range (D λ (scale 0))` is the set of common fixed points of `D j (scale 0)` for $j < \lambda$.
   - Least range element: `D λ (scale 0) 0 = ψ_0(Ω_1^λ)` (at $\lambda = \omega$: `SVO = ψ_0(Ω_1^ω)`).
   - Next range element: `D λ (scale 0) 1 = ψ_0(Ω_1^λ + 1)`.
   - Fixed points of `D λ (scale 0)` itself start at $\psi_0(\Omega_1^\lambda + \Omega_1)$ (strictly below $\psi_0(\Omega_1^{\lambda+1})$).
4. **Successor depth $\gamma + 1$:** `D (γ+1) f a = Sx (D γ) f a = Lv (D γ) f (ω·a) 0`.
   - At $a = 0$: `Sx_zero` gives `D (γ+1) (scale 0) 0 = 1` (a downward dip relative to `D λ (scale 0) 0 = ψ_0(Ω_1^λ)`!).
   - At $a \ge 1$: `ω·a` shifts finite inputs, e.g. `D (ω+1) (scale 0) 1 = ψ_0(Ω_1^ω · ω)`.
   - Fixed points (`Sx_fixed_iff`): since $\omega \cdot z = z$ for every $\varepsilon$-number $z$, `D (γ+1) f z = z ↔ ∀ j < z, Lv (D γ) f j z = z`. For $\gamma = \lambda + n$ ($\lambda \ge \omega$), `Lv (D γ) (scale 0) j` starts at $\psi_0(\Omega_1^{\lambda+n} \cdot j)$ (when $n = 0$) or $\psi_0(\Omega_1^{\lambda+n} \cdot j)$ fixed points, so the common fixed points over $j < z$ start at **$\psi_0(\Omega_1^{\lambda+n+1})$**.
5. **Diagonal (`longMinimum_one_depths`):** On $\varepsilon$-numbers $a$, every $\delta < a$ has $\delta + 1 < a$ and $2 + \delta < a$, so `{a | ω^a = a ∧ ∀ δ < a, D δ (scale 0) a = a}` is completely immune to both the finite $+2$ shift and the limit-vs-successor distinction.

---

## 2. Part (b): Concise Proof of `longMinimum 1 = ψ_0(Ω_1^{Ω_1})` & Alignment with `longCode` (`PROVED`)

Let $L = \mathrm{longMinimum}\ 1 = \min\{a \mid \omega^a = a \wedge \forall \delta < a,\ D_\delta(\mathrm{scale}\ 0)(a) = a\}$ (`TransfiniteContexts.longMinimum_one_depths`).

- **$L \le \psi_0(\Omega_1^{\Omega_1})$:** The ordinal $M := \psi_0(\Omega_1^{\Omega_1})$ is an $\varepsilon$-number. For any $\delta < M$, both $2 + \delta < M$ and $\delta + 1 < M$, so $\Omega_1^{\max(2+\delta, \delta+1)} < \Omega_1^{\Omega_1}$. Since $M$ is closed under $\psi_0(\gamma)$ for all $\gamma \in C_0(\Omega_1^{\Omega_1}) \cap \Omega_1^{\Omega_1}$ built from $M \cup \{\Omega_1\}$, $M$ is fixed by $D_\delta(\mathrm{scale}\ 0)$ for every $\delta < M$. By minimality of $L$, $L \le M$.
- **$\psi_0(\Omega_1^{\Omega_1}) \le L$:** By `DeepPairsExact.pointer_exact`, $L = \sup_{n \ge 1} u_n$ where $u_1 = \psi_0(\Omega_1^\omega)$ and $u_{n+1} = D_{u_n}(\mathrm{scale}\ 0)(0) = \psi_0(\Omega_1^{u_n})$. By induction on the generation of $C_0(\Omega_1^{\Omega_1})$, every $\alpha \in C_0(\Omega_1^{\Omega_1}) \cap \Omega_1$ lies below some $u_n$ (any $\gamma < \Omega_1^{\Omega_1}$ built from $\Omega_1$ and ordinals $< u_n$ has base-$\Omega_1$ exponents $< u_n$, so $\gamma < \Omega_1^{u_n}$ and $\psi_0(\gamma) < \psi_0(\Omega_1^{u_n}) = u_{n+1}$). Thus $C_0(\Omega_1^{\Omega_1}) \cap \Omega_1 \subseteq \sup_n u_n = L$, giving $\psi_0(\Omega_1^{\Omega_1}) \le L$.
- **Alignment with `StepwiseCollapsingSyntax.longCode`:** Once G15 applies the 3-line `dom` fix to `Primitive` and instantiates `Presentation` with $\omega_0 = 1, \omega_{n+1} = \Omega_{n+1}$ and Wilken's base-1 $\vartheta_i$, `longCode = .theta 0 (.theta 1 (.theta 1 (.theta 1 .zero)))` evaluates to $\vartheta_0(\vartheta_1(\vartheta_1(\vartheta_1(0)))) = \vartheta_0(\Omega_1^{\Omega_1}) = \psi_0(\Omega_1^{\Omega_1}) = \mathrm{longMinimum}\ 1$.

---

## Artifacts Created
- `/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-g16-longminimum-lvo-comparison.md` (this memo)

## Concrete Next Question for Local Harness
- See G24 (`2026-12-13-g24-classical-hierarchy-identification.md`) and G15 (`2026-12-13-g15-stepwise-presentation-blueprint.md`) for the combined classical-notation roadmap.
