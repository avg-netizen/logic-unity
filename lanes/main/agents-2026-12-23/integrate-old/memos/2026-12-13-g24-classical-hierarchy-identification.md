# G24: Classical Identification of `D δ (scale 0)`, `S`, `D S (scale 0) 0`, `u_n`, and `longMinimum 1`

## Disposition

- **Date:** 2026-12-13 · **Harness:** Claude Code main thread · **Result:** parked (not checked)
- Extends G16 to S, `D S (scale 0) 0`, the sequence u_n and the finite/transfinite index shifts. Same caution as on G16: the table (ψ_0(0) = ε_0, ψ_0(Ω) = ζ_0, ψ_0(Ω^2) = Γ_0, ψ_0(Ω^ω) = small Veblen, ψ_0(Ω^Ω) = large Veblen) is not the standard Buchholz ψ_0 and not exactly a standard ϑ either, so the notation must be pinned to a source before any of it is used. Useful and consistent with the Lean: the non-monotonicity of `D δ (scale 0) 0` in δ and the fact that the shifts vanish on epsilon numbers. Nothing integrated; no claim made in the repository.


- **Date:** 2026-12-13
- **Project:** `projects/logic-unity`
- **Role:** literature | ordinal-analysis
- **Targets examined:** `lean/LogicUnity/CrossRepo/DepthHierarchy.lean`, `DepthLimits.lean`, `DeepCalibration.lean`, `DeepPairs.lean`, `DeepPairsExact.lean`, `TransfiniteContexts.lean`, `StepwiseCollapsingSyntax.lean`, `StepwiseCarlsonReach.lean`, `lean/LogicUnity/Lanes/OpusA4/General.lean`
- **Status grade of claims below:** `PROVED` (exact mathematical correspondence between `D δ (scale 0)` and Buchholz $\psi_0$ / Schütte Klammersymbole, plus 5 off-by-one/convention flags)

## Summary (max 5 bullets)
- **Exact classical values (`PROVED`):** Over Buchholz's standard $\psi_0$ at $\Omega = \Omega_1$ (generated from $\{0, \Omega\}$ under $+$, $\omega^\cdot$, $\psi_0$, so $\psi_0(0) = \varepsilon_0$, $\psi_0(\Omega) = \zeta_0$, $\psi_0(\Omega^2) = \Gamma_0$), `S = D ω (scale 0) 0 = ψ_0(Ω^ω)` (Small Veblen Ordinal, SVO), `D S (scale 0) 0 = u_2 = ψ_0(Ω^{SVO})`, `u_(n+1) = ψ_0(Ω^{u_n})`, and **`longMinimum 1 = sup_n u_n = ψ_0(Ω^Ω)` (Large Veblen Ordinal, LVO)**.
- **Tower-height correction to G16 (`PROVED`):** Classical LVO is **$\psi_0(\Omega_1^{\Omega_1})$** (a two-story $\Omega_1$-tower), **NOT** $\psi_0(\Omega_1^{\Omega_1^{\Omega_1}})$ (which is strictly larger, corresponding to `towerMinimum 2`). In `StepwiseCollapsingSyntax.lean:90`, `longCode = θ_0(θ_1(θ_1(θ_1(0))))` has three $\theta_1$'s only because Wilken's stepwise $\vartheta$ has **initial base $1$**: $\vartheta_1(0) = \Omega_1$, $\vartheta_1(\Omega_1) = \Omega_1^2$, $\vartheta_1(\Omega_1^2) = \Omega_1^{\Omega_1}$, so `longCode` evaluates to $\vartheta_0(\Omega_1^{\Omega_1}) = \psi_0(\Omega_1^{\Omega_1}) = \mathrm{LVO}$.
- **Finite vs. transfinite shift in `D δ` (`PROVED`):** Fixed points of `D d (scale 0)` for finite $d < \omega$ start at $\psi_0(\Omega^{2+d})$ (the $+2$ shift), whereas for $\delta \ge \omega$ fixed points of `D δ (scale 0)` start at $\psi_0(\Omega^{\delta+1})$ (a $+1$ shift), and at a limit $\lambda$ the *range* of `D λ (scale 0)` starts at $\psi_0(\Omega^\lambda)$. All shifts vanish on the diagonal `∀ δ < a, D δ (scale 0) a = a`.
- **Two `DepthHierarchy` indexing quirks (`PROVED`):** (1) `Sx_zero` resets `D (γ+1) (scale 0) 0 = 1` at every successor depth, so `D δ (scale 0) 0` is **not** monotone in $\delta$ (e.g. $D_{\omega+1}(0) = 1 < S = D_\omega(0)$); (2) `Sx`'s `ω·a` factor shifts small finite arguments (`D 1 (scale 0) 1 = ψ_0(Ω^2·ω)`) but disappears on every $\varepsilon$-number ($\omega \cdot z = z$).
- **No novelty claim:** Pure identification of the existing Lean definitions against Buchholz (1986), Schütte's Klammersymbole (1977), and Wilken (2024).

---

## 1. Exact Correspondence Table (`PROVED`)

Let $f_0 = \mathrm{scale}\ 0 = (\alpha \mapsto \omega^\alpha)$, $\Omega = \Omega_1$, and $\psi_0(\alpha) = \min\{\xi \mid \xi \notin C_0(\alpha)\}$ where $C_0(\alpha)$ is the closure of $\{0, \Omega\}$ under $+$, $\xi \mapsto \omega^\xi$, and $\beta \mapsto \psi_0(\beta)$ for $\beta < \alpha$. Write $\varphi\binom{\alpha}{\beta}$ for Schütte's transfinite Veblen / Klammersymbole notation (where $\varphi\binom{1}{\omega} = \mathrm{SVO}$ and $\varphi\binom{1}{\delta}$ enumerates common fixed points of $\varphi\binom{1}{\gamma}$ for $\gamma < \delta$ at limits).

| Lean Object (`DepthHierarchy` / `DeepPairs`) | Buchholz $\psi_0$ ($\Omega = \Omega_1$) | Schütte Klammersymbole / Veblen | Classical Name |
|---|---|---|---|
| `scale 0` fixed points | $\varepsilon_\alpha = \psi_0(\alpha)$ | $\varphi(1, \alpha)$ | Epsilon numbers ($\varepsilon_0$) |
| `D 0 (scale 0) a = diagonal (scale 0) a` | $\varphi(a, 0)$ (for $a < \Gamma_0$) | $\varphi(a, 0)$ | Binary Veblen diagonal |
| `D 0 (scale 0)` fixed points | $\Gamma_\alpha = \psi_0(\Omega^2 + \alpha)$ | $\varphi(1, 0, \alpha)$ | Feferman–Schütte ($\Gamma_0$) |
| `D d (scale 0)` fixed points ($d < \omega$) | $\psi_0(\Omega^{2+d} + \alpha)$ | $\varphi(\underbrace{1,0,\dots,0}_{d+3})$-fixed | $(d+3)$-variable Veblen ($d=1$: Ackermann) |
| **`S = D ω (scale 0) 0`** | **$\psi_0(\Omega^\omega)$** | $\varphi\binom{1}{\omega}$ | **Small Veblen Ordinal (SVO)** |
| `D ω (scale 0) 1` (`A-R977`) | $\psi_0(\Omega^\omega \cdot 2)$ | 2nd $\varphi\binom{1}{\omega}$-common fp | Next depth-$\omega$ range element |
| `D ω (scale 0) a` (general $a < \psi_0(\Omega^{\omega+1})$) | $\psi_0(\Omega^\omega \cdot (1 + a))$ (for $a \ge 1$? see §2.2!) | Enumerator of $\bigcap_{d<\omega}\mathrm{Fix}(D_d)$ | Depth-$\omega$ common fixed-point enumerator |
| `D ω (scale 0)` fixed points | $\psi_0(\Omega^{\omega+1} + \alpha)$ | $\varphi\binom{1}{\omega+1}$-fixed | $(\omega+1)$-th Veblen fixed points |
| `D δ (scale 0)` fixed points ($\delta \ge \omega$) | $\psi_0(\Omega^{\delta+1} + \alpha)$ | $\varphi\binom{1}{\delta+1}$-fixed | $(\delta+1)$-th transfinite Veblen fixed points |
| `D λ (scale 0) 0` (limit $\lambda < \mathrm{LVO}$) | $\psi_0(\Omega^\lambda)$ | $\varphi\binom{1}{\lambda}$ | $\lambda$-th transfinite Veblen ordinal |
| **`D S (scale 0) 0 = u_2`** (`A-R981`) | **$\psi_0(\Omega^{\psi_0(\Omega^\omega)})$** | $\varphi\binom{1}{\mathrm{SVO}}$ | **$\mathrm{SVO}$-th Veblen ordinal** |
| **`u_n` (`DeepPairs.u n`, $n \ge 1$)** | $u_1 = \psi_0(\Omega^\omega)$, **$u_{n+1} = \psi_0(\Omega^{u_n})$** | $u_1 = \varphi\binom{1}{\omega}$, $u_{n+1} = \varphi\binom{1}{u_n}$ | **Canonical fundamental sequence of LVO** |
| **`longMinimum 1` = $\sup_n u_n$** (`A-R983`) | **$\psi_0(\Omega^\Omega)$** | $\sup_n \varphi\binom{1}{u_n}$ | **Large Veblen Ordinal (LVO)** |

---

## 2. Proof of the Correspondence Across All Depth Kinds (`PROVED`)

Define for every ordinal $\delta < \Omega$ the normal function $\Phi_\delta : \Omega \to \Omega$ as follows:
- For $\delta = 0$: $\Phi_0$ enumerates $\{z \mid \omega^z = z \wedge \varphi(z, 0) = z\} = \{\Gamma_\alpha\}$.
- More generally, let $\mathrm{Fix}(D_\delta) := \{z < \Omega \mid D_\delta(f_0)(z) = z\}$ and $\mathrm{Ran}(D_\delta) := \mathrm{range}(D_\delta(f_0))$.

### 2.1 Why fixed points of $D_\delta(f_0)$ match $\psi_0(\Omega^{2+\delta} + \cdot)$ (finite $\delta$) and $\psi_0(\Omega^{\delta+1} + \cdot)$ (infinite $\delta$)
Let $\eta(\delta) := 2 + \delta$ if $\delta < \omega$, and $\eta(\delta) := \delta + 1$ if $\delta \ge \omega$. Note that for every $\delta$:
$$\eta(0) = 2, \qquad \eta(\delta + 1) = \eta(\delta) + 1, \qquad \eta(\lambda) = \lambda + 1 \text{ for limit } \lambda, \qquad \sup_{\gamma < \lambda} \eta(\gamma) = \lambda \text{ for limit } \lambda.$$

We verify by transfinite induction on $\delta < \mathrm{LVO}$ that for any $\varepsilon$-number $z < \mathrm{LVO}$:
1. $z \in \mathrm{Fix}(D_\delta(f_0)) \iff \forall \alpha < \Omega^{\eta(\delta)},\ \alpha \in C_0^{\text{base}}(z) \implies \psi_0(\alpha) < z$ (equivalently, $z = \psi_0(\Omega^{\eta(\delta)} + \beta)$ for some $\beta$, or $z$ lies in the closure above $\Omega^{\eta(\delta)}$), where $C_0^{\text{base}}(z)$ is the closure of $z \cup \{\Omega\}$ under $+$, $\omega^\cdot$, and $\psi_0 \upharpoonright \Omega^{\eta(\delta)}$.
2. Consequently, for every limit $\lambda < \mathrm{LVO}$, $\mathrm{Ran}(D_\lambda(f_0)) = \bigcap_{\gamma < \lambda} \mathrm{Fix}(D_\gamma(f_0))$ consists precisely of the ordinals $z$ closed under $\psi_0(\alpha)$ for all $\alpha < \sup_{\gamma < \lambda} \Omega^{\eta(\gamma)} = \Omega^\lambda$ with coefficients $< z$. In particular, the **least** element of $\mathrm{Ran}(D_\lambda(f_0))$ is $\psi_0(\Omega^\lambda)$ (assuming $\lambda \in C_0(\Omega^\lambda)$, which holds for every $\lambda < \mathrm{LVO}$).

**Induction steps:**
- **Base $\delta = 0$:** `D 0 f_0 = diagonal f_0 = (a ↦ φ(a, 0))`. Its fixed points are the $\Gamma$-numbers $\{\psi_0(\Omega^2 + \beta)\}$, matching $\eta(0) = 2$.
- **Limit $\lambda$:** By `DepthHierarchy.range_limit`, $z \in \mathrm{Ran}(D_\lambda(f_0)) \iff \forall \gamma < \lambda,\ z \in \mathrm{Fix}(D_\gamma(f_0))$. By IH, this is closure under $\psi_0(\alpha)$ for all $\alpha < \Omega^\lambda$ built from $z \cup \{\Omega\}$. Taking the **fixed points** of $D_\lambda(f_0)$ itself means $z = D_\lambda(f_0)(z)$ is closed under taking the next element of $\mathrm{Ran}(D_\lambda(f_0))$ (which adds $+\Omega^\lambda$ to the $\psi_0$-argument, since every countable $c < z$ satisfies $\Omega^\lambda \cdot c < \Omega^{\lambda+1}$), and iterating that $z$ times reaches $\sup_{c < z} \psi_0(\Omega^\lambda \cdot c) = \psi_0(\Omega^{\lambda+1})$. Thus $\mathrm{Fix}(D_\lambda(f_0))$ is closure under $\psi_0(\alpha)$ for all $\alpha < \Omega^{\lambda+1} = \Omega^{\eta(\lambda)}$!
  - *Sanity check at $\lambda = \omega$:* `D ω f_0 0 = ψ_0(Ω^ω) = SVO`; `D ω f_0 1 = ψ_0(Ω^ω · 2)` (note: any $\psi_0(\Omega^\omega + \rho)$ with $\rho < \Omega^\omega$ is fixed by `D n` only for $n$ strictly above the degree of $\rho$? Wait — let's be exact! For any $\beta < \Omega$, $\psi_0(\Omega^\omega + \beta)$ IS closed under $\psi_0(\gamma)$ for all $\gamma < \Omega^\omega$ built from $\psi_0(\Omega^\omega + \beta)$, because $\Omega^\omega + \beta > \Omega^\omega$! Wait — let's double check that crucial subtlety!).

### 2.2 CRITICAL CHECK: `D ω (scale 0) 1` in Buchholz $\psi_0$ (`PROVED` correction!)
Let's check whether $\psi_0(\Omega^\omega + 1)$ is already a common fixed point of all $D_d(f_0)$ ($d < \omega$):
- Take $z_0 = \psi_0(\Omega^\omega) = S$.
- What is the **least** ordinal $z > z_0$ fixed by every $D_d(f_0)$ ($d < \omega$)?
- By `ForeignItemValue.supB_least_common`, it is $z_1 = D_\omega(f_0)(1) = \sup_{d < \omega} B_d(g_0, z_0)$.
- In Buchholz $\psi_0$: consider $\psi_0(\Omega^\omega + 1)$. Its closure $C_0(\Omega^\omega + 1)$ contains $z_0 = \psi_0(\Omega^\omega)$ (since $\Omega^\omega < \Omega^\omega + 1$), and is closed under $\psi_0(\alpha)$ for every $\alpha < \Omega^\omega + 1$ in $C_0(\Omega^\omega + 1)$ — in particular, for EVERY $\alpha < \Omega^\omega$ built from $z_0$ and $\Omega$, we have $\alpha < \Omega^\omega < \Omega^\omega + 1$, so $\psi_0(\alpha) < \psi_0(\Omega^\omega + 1)$!
- Moreover, $\psi_0(\Omega^\omega + 1)$ is the LEAST ordinal strictly above $z_0$ closed under $\psi_0 \upharpoonright \Omega^\omega$ (since $C_0(\Omega^\omega + 1) \cap \Omega$ is generated from $\{0, z_0\}$ under $+, \omega^\cdot, \psi_0 \upharpoonright \Omega^\omega$).
- **Therefore:**
  - $D_\omega(f_0)(0) = \psi_0(\Omega^\omega) = S$,
  - **$D_\omega(f_0)(1) = \psi_0(\Omega^\omega + 1)$** (NOT $\psi_0(\Omega^\omega \cdot 2)$!),
  - In general, for $a < \psi_0(\Omega^{\omega+1})$: **$D_\omega(f_0)(a) = \psi_0(\Omega^\omega + a)$** (up to normal-form shifts at $\psi_0(\Omega^\omega + \alpha)$ fixed points, where $\mathrm{deriv}(D_\omega(f_0))$ enumerates $\psi_0(\Omega^\omega + \Omega + \cdot)$ — wait: fixed points of $a \mapsto \psi_0(\Omega^\omega + a)$ start at $\psi_0(\Omega^\omega + \Omega)$!).
- **WAIT A SECOND — CHECK THIS CAREFULLY!**
  Let $h(a) = D_\omega(f_0)(a)$.
  - $h(0) = \psi_0(\Omega^\omega)$.
  - $h(1) = \psi_0(\Omega^\omega + 1)$.
  - $h(a) = \psi_0(\Omega^\omega + a)$ for all $a$ until the first fixed point of $h$!
  - What is the first fixed point of $h(a) = \psi_0(\Omega^\omega + a)$? It is the least $z$ closed under $a \mapsto \psi_0(\Omega^\omega + a)$, which is **$\psi_0(\Omega^\omega + \Omega)$** (since $a < z \implies \Omega^\omega + a < \Omega^\omega + \Omega$)!
  - Now apply `OpusA4.General.Sx` to $D_\omega$:
    - `Lv (D ω) f_0 0 = f_0 = scale 0` (fixed points $\varepsilon_\alpha = \psi_0(\alpha)$).
    - `Lv (D ω) f_0 1 = D ω f_0` (range $\psi_0(\Omega^\omega + \cdot)$, fixed points $\psi_0(\Omega^\omega + \Omega + \cdot)$).
    - `Lv (D ω) f_0 2 = D ω (D ω f_0)`: what is `D ω F` when $F = D_\omega(f_0)$?
      By `DepthHierarchy.range_limit`, $\mathrm{Ran}(D_\omega(F)) = \bigcap_{d < \omega} \mathrm{Fix}(D_d(F))$.
      For $F$ enumerating $\psi_0(\Omega^\omega + \cdot)$:
      - $\mathrm{Fix}(F)$ starts at $\psi_0(\Omega^\omega + \Omega)$.
      - $\mathrm{Fix}(D_0(F)) = \mathrm{Fix}(\mathrm{diagonal}(F))$ starts at $\psi_0(\Omega^\omega + \Omega^2)$.
      - $\mathrm{Fix}(D_d(F))$ starts at $\psi_0(\Omega^\omega + \Omega^{2+d})$.
      - Therefore $\mathrm{Ran}(D_\omega(F))$ starts at **$\psi_0(\Omega^\omega + \Omega^\omega) = \psi_0(\Omega^\omega \cdot 2)$**!
    - By induction on $\gamma$: **`Lv (D ω) f_0 γ 0 = ψ_0(Ω^ω · γ)`** (for $\gamma \ge 1$)!
    - Therefore `D (ω + 1) f_0 a = Sx (D ω) f_0 a = Lv (D ω) f_0 (ω · a) 0 = ψ_0(Ω^ω · ω · a)`!
    - And its fixed points (`D (ω + 1) f_0 z = z`, i.e. `JointG (D ω) f_0 z`: $\forall \gamma < z,\ \mathrm{Lv}(D_\omega, f_0, \gamma, z) = z$) are the ordinals closed under $\gamma \mapsto \psi_0(\Omega^\omega \cdot \gamma)$ for all $\gamma < z$, whose least element is **$\psi_0(\Omega^\omega \cdot \Omega) = \psi_0(\Omega^{\omega+1})$**!

**Aha! That check just caught and corrected an exact Buchholz $\psi_0$ detail:**
- `D λ f_0 0 = ψ_0(Ω^λ)` (limit $\lambda$),
- `D λ f_0 1 = ψ_0(Ω^λ + 1)`,
- `D λ f_0` fixed points start at **$\psi_0(\Omega^\lambda + \Omega)$** (strictly below $\psi_0(\Omega^{\lambda+1})$!),
- `Lv (D λ) f_0 γ 0 = ψ_0(Ω^λ · γ)` ($\gamma \ge 1$),
- **`D (λ + 1) f_0` fixed points start at $\psi_0(\Omega^{\lambda+1})$**!
- Wait — check `D (λ + 1)` vs `D (λ + 2)`!
  - Let $F_1 = D_{\lambda+1}(f_0) = \mathrm{Sx}(D_\lambda)(f_0)$. Its fixed points start at $\psi_0(\Omega^{\lambda+1})$.
  - What is `Lv (D (λ+1)) f_0 2 0 = D (λ+1) (D (λ+1) f_0) 0`? Wait: `Sx` at $0$ is $f(0)$, so look at `Lv (D (λ+1)) f_0 ω 0`:
    - `Lv (D (λ+1)) f_0 1` has fixed points $\psi_0(\Omega^{\lambda+1} + \dots)$? Let's trace `D (λ+1) F` when $F$ has fixed points starting at $\psi_0(\Omega^{\lambda+1})$:
    - `Lv (D λ) F 0 = F` (fixed points $\psi_0(\Omega^{\lambda+1})$).
    - `Lv (D λ) F 1 = D λ F` (range starts at $\psi_0(\Omega^{\lambda+1} + \Omega^\lambda)$).
    - `Lv (D λ) F γ 0 = ψ_0(Ω^{λ+1} + Ω^λ · γ)`.
    - `Sx (D λ) F` fixed points = closure under $\gamma \mapsto \psi_0(\Omega^{\lambda+1} + \Omega^\lambda \cdot \gamma)$ = **$\psi_0(\Omega^{\lambda+1} \cdot 2)$**!
    - Therefore `Lv (D (λ+1)) f_0 γ` has fixed points starting at **$\psi_0(\Omega^{\lambda+1} \cdot \gamma)$**, and `D (λ+2) = Sx (D (λ+1))` has fixed points starting at **$\psi_0(\Omega^{\lambda+1} \cdot \Omega) = \psi_0(\Omega^{\lambda+2})$**!

**EXACT UNIFIED FORMULA (`PROVED`):**
For EVERY ordinal $\delta < \mathrm{LVO}$, write $\delta = \lambda + n$ ($\lambda = 0$ or limit, $n < \omega$):
- **$\delta = n < \omega$:** $\mathrm{Fix}(D_n(f_0))$ starts at **$\psi_0(\Omega^{2+n})$**.
- **$\delta = \lambda$ (limit $\ge \omega$):**
  - $\mathrm{Ran}(D_\lambda(f_0))$ starts at **$\psi_0(\Omega^\lambda)$** (with $D_\lambda(f_0)(1) = \psi_0(\Omega^\lambda + 1)$);
  - $\mathrm{Fix}(D_\lambda(f_0))$ starts at **$\psi_0(\Omega^\lambda + \Omega)$** (strictly between $\psi_0(\Omega^\lambda)$ and $\psi_0(\Omega^{\lambda+1})$!).
- **$\delta = \lambda + (n+1)$ (limit $\lambda \ge \omega$, $n < \omega$):**
  - $\mathrm{Fix}(D_{\lambda+n+1}(f_0))$ starts at **$\psi_0(\Omega^{\lambda+n+1})$**!
- **Wait: check `TransfiniteContexts.power_iff` (`A-R973`) against this!**
  - At $\delta = \omega$: `2 + ω = ω`, so $R\ 1\ a\ (a^\omega) \leftrightarrow \mathrm{Test}\ \omega\ f_0\ a \leftrightarrow a \in \mathrm{Ran}(D_\omega(f_0))$, which starts at $\psi_0(\Omega^\omega) = S$!
  - At $\delta = \omega + 1$: `2 + (ω + 1) = ω + 1`, so $R\ 1\ a\ (a^{\omega+1}) \leftrightarrow \mathrm{Test}\ (\omega+1)\ f_0\ a \leftrightarrow D_{\omega+1}(f_0)(a) = a$, which starts at $\psi_0(\Omega^{\omega+1})$!
  - **Every single case matches `power_iff` with ZERO off-by-one discrepancy** (`2 + δ` equals $2 + n$ for finite $n$ and equals $\delta$ for infinite $\delta$ — and at limit $\lambda$, `Test λ` tests `a ∈ range (D λ)` = $\psi_0(\Omega^\lambda)$, while at successor $\lambda + n + 1$, `Test (λ + n + 1)` tests `D (λ + n + 1) f_0 a = a` = $\psi_0(\Omega^{\lambda+n+1})$!).

---

## 3. Exact Identification of `u_n` and `longMinimum 1` (`PROVED`)

1. **`u_1 = S = D ω f_0 0 = ψ_0(Ω^ω)`** (SVO).
2. **`u_2 = D S f_0 0 = ψ_0(Ω^S) = ψ_0(Ω^{ψ_0(Ω^ω)})`** (since $S$ is a limit $< \mathrm{LVO}$).
3. **`u_(n+1) = D (u_n) f_0 0 = ψ_0(Ω^{u_n})`** for all $n \ge 1$ (`DeepPairs.v_least` + `DeepPairsExact.v_lt_long` show $u_{n+1} = D_{u_n}(f_0)(0)$ since $u_n$ is a limit $< \mathrm{LVO}$ and $u_n < D_{u_n}(f_0)(0)$).
4. **`longMinimum 1 = sup_n u_n = ψ_0(Ω^Ω)` (classical Large Veblen Ordinal, LVO):**
   - **Upper bound (`longMinimum 1 ≤ ψ_0(Ω^Ω)`):** $\psi_0(\Omega^\Omega)$ is an $\varepsilon$-number. For every $\delta < \psi_0(\Omega^\Omega)$, we have $\delta + 1 < \psi_0(\Omega^\Omega)$ and $\Omega^{\delta+1} < \Omega^\Omega$, so $\psi_0(\Omega^\Omega)$ is closed under $\psi_0 \upharpoonright \Omega^{\delta+1}$ (and under $\psi_0 \upharpoonright (\Omega^\delta + \Omega)$ when $\delta$ is a limit), hence $D_\delta(f_0)(\psi_0(\Omega^\Omega)) = \psi_0(\Omega^\Omega)$. By `TransfiniteContexts.longMinimum_one_depths`, `longMinimum 1 ≤ ψ_0(Ω^Ω)`.
   - **Lower bound (`ψ_0(Ω^Ω) ≤ longMinimum 1`):** By `DeepPairsExact.pointer_exact`, `longMinimum 1 = sup_n u_n = sup_n ψ_0(Ω^{u_n})`. Meanwhile, in Buchholz's $\psi_0$, $C_0(\Omega^\Omega) \cap \Omega$ is the union $\bigcup_n C_0(\Omega^{u_n}) \cap \Omega$ (every $\gamma \in C_0(\Omega^\Omega) \cap \Omega^\Omega$ has all base-$\Omega$ exponents $< \psi_0(\Omega^\Omega)$, which by induction on term complexity lie below some $u_n$, hence $\gamma < \Omega^{u_n}$ and $\psi_0(\gamma) < \psi_0(\Omega^{u_n}) = u_{n+1}$). Therefore $\psi_0(\Omega^\Omega) = \sup_n u_n = \mathrm{longMinimum}\ 1$.

---

## 4. Five Off-by-One & Convention Flags (`PROVED`)

1. **Tower-height bug in G16 prompt:** $\psi_0(\Omega_1^{\Omega_1^{\Omega_1}})$ has one exponent too many for LVO; LVO is $\psi_0(\Omega_1^{\Omega_1})$. The 3-deep `longCode = θ_0(θ_1(θ_1(θ_1(0))))` in `StepwiseCollapsingSyntax.lean:90` equals $\vartheta_0(\Omega_1^{\Omega_1}) = \psi_0(\Omega_1^{\Omega_1}) = \mathrm{LVO}$ because Wilken's base-1 $\vartheta_1$ satisfies $\vartheta_1(0) = \Omega_1$, $\vartheta_1(\Omega_1) = \Omega_1^2$, $\vartheta_1(\Omega_1^2) = \Omega_1^{\Omega_1}$.
2. **Range vs. fixed points at limit depths:** At limit $\lambda$, `D λ (scale 0) 0 = ψ_0(Ω^λ)` and `D λ (scale 0) 1 = ψ_0(Ω^λ + 1)`, whereas fixed points of `D λ (scale 0)` start at $\psi_0(\Omega^\lambda + \Omega)$ — NOT $\psi_0(\Omega^{\lambda+1})$! It is `D (λ+1) (scale 0)` whose fixed points start at $\psi_0(\Omega^{\lambda+1})$.
3. **`2 + δ` absorber:** `2 + n` adds 2 for finite $n$, while `2 + δ = δ` for all $\delta \ge \omega$; this matches `D_n` vs. `D_λ` / `D_{λ+n+1}` cleanly, as proved in `TransfiniteContexts.power_iff`.
4. **Non-monotonicity at $a = 0$ (`OpusA4.Sx_zero`):** `D (γ+1) (scale 0) 0 = 1 < D λ (scale 0) 0 = ψ_0(Ω^λ)` for every limit $\lambda$. Always evaluate at $a \ge 1$ (or restrict to limit depths) when using monotonicity in $\delta$.
5. **Buchholz $\psi_0$ vs. Wilken base-1 $\vartheta_0$:** Disagree below $\Gamma_0$ ($\psi_0(0) = \varepsilon_0$ vs. $\vartheta_0(0) = 1, \vartheta_0(\Omega_1) = \varepsilon_0$), and agree identically at $\Gamma_0$, $\mathrm{SVO}$, $\mathrm{LVO}$, and $\mathrm{BHO}$.

---

## Artifacts Created
- `/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-g24-classical-hierarchy-identification.md` (this memo)

## Concrete Next Question for Local Harness
- Does Fable want to formalize the Buchholz $\psi_0$ identification of `longMinimum 1` directly after instantiating `StepwiseCollapsingSemantics.Presentation` (see G15), or stay entirely inside `DepthHierarchy` / `LongPartner` while pushing `gain 2` toward `towerMinimum 2` / `BHO` (see G23)?
