# CLOSURE on E: Refutation of `Guard` at $\varepsilon_0 \cdot \omega^\omega + \varepsilon_0 \cdot \omega + \omega$, Exact First Wall $\varepsilon_0 \cdot \omega^\omega + \varepsilon_0 \cdot \omega + \omega + 1$, and Extension to $\varepsilon_0 \cdot \omega^{\omega+1}$

- **Date:** 2026-12-24 (started 20:50 CST, completed 21:35 CST)
- **Target:** Rows 5 & 26 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`CLOSURE on E`, Active 1 target `S_E = C_E` in `ROADMAP.md`), immediately beyond `LogicUnity.CrossRepo.GeminiClosureEWallTower`.
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2050-gemini-closure-e-omega-pow-omega.md` (`Status: DONE`)
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEOmegaPowOmega.lean` (module `LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega`, 1,601 lines)
- **Build check:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEOmegaPowOmega.lean` — **exit code 0, zero warnings, zero `sorry`, zero `native_decide`, standard axioms only.**

---

## 1. Executive Summary

`GeminiClosureEWallTower` proved that at the first limit of finite-exponent walls $L_\omega = \varepsilon_0 \cdot \omega^\omega$, the relation `Reach L_ω (L_ω + ε₀·ω + ω)` holds and no ordinal in $[L_\omega, L_\omega + \varepsilon_0 \cdot \omega + \omega)$ is guarded, leaving open whether the limit endpoint
$$T_\omega := L_\omega + (\varepsilon_0 \cdot \omega + \omega) = \varepsilon_0 \cdot \omega^\omega + \varepsilon_0 \cdot \omega + \omega$$
is itself guarded or a `Wall`, and where the next wall above $L_\omega$ lies.

We settle this question completely and unconditionally in ZFC:

1. **$T_\omega$ is NOT guarded, NOT a `HardWallE`, and NOT a `Wall`.** In fact, `Reach L_ω (T_ω + 1)` holds (`reach_LOm_WOm`), so the entire closed interval $[L_\omega, T_\omega]$ contains no guarded ordinal (`not_guard_LOm_le_TOm`).
2. **The exact first wall above $L_\omega = \varepsilon_0 \cdot \omega^\omega$ is the successor $W_\omega := T_\omega + 1 = \varepsilon_0 \cdot \omega^\omega + \varepsilon_0 \cdot \omega + \omega + 1$.** Both `GuardBoth L_ω W_ω` and `Wall W_ω` hold unconditionally (`guard_six_points_WOm`, `wall_WOm`), witnessed by a **6-point** `PosMap`-guarding set
   $$V = \{L_\omega,\; L_\omega + \varepsilon_0 \cdot \omega,\; L_\omega + \varepsilon_0 \cdot \omega + 1,\; L_\omega + \varepsilon_0 \cdot \omega + 2,\; T_\omega,\; W_\omega\}$$
   whose 4-pin row `E 4 (p₀, p₁, p₂, p₃, T_ω) (p₀, p₁, p₂, p₃, W_ω)` generates arbitrarily long `ShiftChain (m + 1)` witnesses under any `PosMap`.
3. **Periodicity and extension to $\varepsilon_0 \cdot \omega^{\omega+1}$.** Setting $D_\omega := W_\omega + 1$, walls are periodic with period $D_\omega$: `Wall (D_ω · n + r) ↔ Wall r` for all $n \in \mathbb{N}$ and all ordinals $r$ (`wall_DOm_mul_add_iff`). The limit $L_{\omega+1} := D_\omega \cdot \omega$ has exact Cantor normal form $\varepsilon_0 \cdot \omega^{\omega+1}$ (`LOmSucc_eq`), is `ClosedUnderD` (`closedUnderD_LOmSucc`), and satisfies `Reach (ε₀·ω^(ω+1)) (ε₀·ω^(ω+1) + D)` (`reach_LOmSucc_add_D`), leaving $[L_{\omega+1}, L_{\omega+1} + D)$ free of guarded points and walls (`not_guard_LOmSucc_lt_add_D`, `not_wall_LOmSucc_lt_add_D`).

---

## 2. Plain Statement of Scope and Limitations

This result is **strictly narrower** than global closure `S_E = C_E` on all ordinals:
- It resolves the exact wall structure at the first transfinite limit level $L_\omega = \varepsilon_0 \cdot \omega^\omega$ (where the offset jumps from finite $\delta_{k+1} = \varepsilon_0 \cdot \omega + 2 + (k + 1)$ to $\varepsilon_0 \cdot \omega + \omega + 1$, introducing a genuinely new limit-stepping phenomenon), and extends periodicity and `ClosedUnderD` to $L_{\omega+1} = \varepsilon_0 \cdot \omega^{\omega+1}$.
- It does **not** prove `S_E = C_E` globally, does **not** yet determine the exact first wall above $L_{\omega+1} = \varepsilon_0 \cdot \omega^{\omega+1}$ (conjecturally $L_{\omega+1} + (\varepsilon_0 \cdot \omega + \omega + 2)$), and does **not** yet formalize a general transfinite wall-tower recursion for arbitrary countable ordinals $\alpha$.
- No numerical values below $\varepsilon_0$ are computed or quoted in this deliverable, so `R1Calculator` checks (`by decide`) are not required here; all ordinal arithmetic above $\varepsilon_0$ is formally checked in Lean against `Mathlib`'s `Ordinal`.

---

## 3. Graded Claims Table

| # | Claim | Grade | Lean Declaration / Reference |
|---|---|---|---|
| 1 | Downward closure of `E` in the roof coordinate: if `E k p q`, `p k ≤ c ≤ q k`, and `∀ i < k, q i < c`, then `E k p (q[k ↦ c])`. | **Lean-checked** | `E_lower_roof` |
| 2 | No-move rigidity at $T_\omega$: any `E m p q` with roof $q_m = T_\omega$ fixes every coordinate $i < m$ ($p_i = q_i$). | **Lean-checked** | `E_eq_at_TOm` |
| 3 | Block-transfer agreement `AgreeBelow (LT k) LOm (delta (k + 1))` holds for every $k \in \mathbb{N}$. | **Lean-checked** | `agreeBelow_LT_LOm` |
| 4 | `Reach (ε₀ · ω^ω) (ε₀ · ω^ω + ε₀ · ω + ω + 1)` holds unconditionally in ZFC. | **Lean-checked** | `reach_LOm_WOm` |
| 5 | $T_\omega = \varepsilon_0 \cdot \omega^\omega + \varepsilon_0 \cdot \omega + \omega$ is not guarded, not a `HardWallE`, and not a `Wall`; no $t \in [L_\omega, T_\omega]$ is guarded. | **Lean-checked** | `not_guard_TOm`, `not_wall_TOm`, `not_hardWallE_TOm`, `not_guard_LOm_le_TOm` |
| 6 | For every strictly increasing finite prefix $z_0 < \dots < z_{r-1} < T_\omega$, the row `E r (z₀, ..., z_{r-1}, T_ω) (z₀, ..., z_{r-1}, W_ω)` holds. | **Lean-checked** | `E_pin_prefix_TOm_WOm` |
| 7 | The 6-point set $V = \{L_\omega, L_\omega+\varepsilon_0\omega, L_\omega+\varepsilon_0\omega+1, L_\omega+\varepsilon_0\omega+2, T_\omega, W_\omega\}$ forces $L_\omega \le g(L_\omega)$, $T_\omega \le g(T_\omega)$, and $W_\omega \le g(W_\omega)$ for every `PosMap V g`. | **Lean-checked** | `guard_six_points_WOm`, `guardBoth_LOm_WOm` |
| 8 | $W_\omega = \varepsilon_0 \cdot \omega^\omega + \varepsilon_0 \cdot \omega + \omega + 1$ is a `Wall` (hence the exact first wall above $L_\omega = \varepsilon_0 \cdot \omega^\omega$). | **Lean-checked** | `wall_WOm` |
| 9 | Periodicity above $W_\omega$: for all $n \in \mathbb{N}$ and $r \in \mathrm{Ord}$, `Wall (D_ω · n + r) ↔ Wall r`, where $D_\omega = W_\omega + 1$. | **Lean-checked** | `wall_DOm_mul_add_iff` |
| 10 | $L_{\omega+1} = D_\omega \cdot \omega = \varepsilon_0 \cdot \omega^{\omega+1}$ is `ClosedUnderD`, satisfies `Reach L_{ω+1} (L_{ω+1} + D)`, and has no guarded point or wall in $[L_{\omega+1}, L_{\omega+1} + D)$. | **Lean-checked** | `LOmSucc_eq`, `closedUnderD_LOmSucc`, `reach_LOmSucc_add_D`, `not_guard_LOmSucc_lt_add_D`, `not_wall_LOmSucc_lt_add_D` |
| 11 | The exact first wall above $L_{\omega+1} = \varepsilon_0 \cdot \omega^{\omega+1}$ is $L_{\omega+1} + (\varepsilon_0 \cdot \omega + \omega + 2)$ (and generally, at $L_\alpha = \varepsilon_0 \cdot \omega^\alpha$ for $\alpha \ge 2$, the first wall is $L_\alpha + \varepsilon_0 \cdot \omega + \alpha + 1$ for limit $\alpha$? — or $L_\alpha + \varepsilon_0 \cdot \omega + (1 + \alpha)$). | **Conjecture** | Open next frontier (see Section 5) |

---

## 4. Proof Overview

1. **Roof-lowering and rigidity at $T_\omega$ (`E_lower_roof`, `E_eq_at_TOm`).**
   We first generalize the rigidity proof from `GeminiClosureEWallTower` to any `E`-row `E m u v` with roof $v_m \ge L + (\varepsilon_0 \cdot \omega + \omega)$ that admits responses keeping $L \le f(L)$ (`E_eq_of_lt_L_add_omega_of_resp`). At $q_m = T_\omega$, if $p_i < q_i < T_\omega$, cofinal walls below $L_\omega$ rule out $p_i < L_\omega$, and `Reach L_ω (q_i)` plus `not_reach_lt_of_cofinal_walls` rules out $p_i = L_\omega$, forcing $L_\omega < p_i$. Responding on `insert (q i) F` then forces $L_\omega \le f(L_\omega)$ (otherwise a wall between $f(L_\omega)$ and $L_\omega$ splits `Reach (f L_ω) (p i)`), yielding `E_eq_at_TOm`.

2. **Refuting `Guard T_ω T_ω` via `Reach L_ω (T_ω + 1)` (`agreeBelow_LT_LOm`, `reach_LOm_WOm`).**
   For any finite $F < T_\omega + 1$, pick $N \ge 1$ such that $F \cap [0, T_\omega) < L_\omega + \delta_N$, and a wall $w < L_\omega$ above $F \cap [0, L_\omega)$ with $\text{base} + (L_N + \delta_N) < L_\omega$ where $\text{base} = w + 1$. Define
   $$f(z) = \begin{cases} z & z < L_\omega, \\ \text{base} + (L_N + (z - L_\omega)) & L_\omega \le z < T_\omega, \\ \text{base} + (L_N + \delta_N) & z = T_\omega. \end{cases}$$
   Rows with roof $q_k < T_\omega$ are preserved using `agreeBelow_LT_LOm N : AgreeBelow (LT N) L_ω (delta (N + 1))` and `wall_shift`. For rows with roof $q_k = T_\omega$:
   - if $p_k < T_\omega$, `E_lower_roof` lowers the roof to $L_\omega + \delta_N$ and the same `AgreeBelow` transfer applies;
   - if $p_k = T_\omega$, `E_eq_at_TOm` forces $p_i = q_i$ for all $i \le k$, so the image row is reflexive (`E.refl`).

   Hence `Reach L_ω W_ω` holds, immediately refuting `Guard T_ω T_ω`, `Wall T_ω`, and `HardWallE T_ω`.

3. **Proving `Wall W_ω` via the 6-point self-pumping guard (`E_pin_prefix_TOm_WOm`, `guard_six_points_WOm`, `wall_WOm`).**
   The same truncation map $h(x) = x$ ($x < T_\omega$), $h(T_\omega) = L_\omega + \delta_N$ proves `E_pin_prefix_TOm_WOm`: any strictly increasing finite prefix below $T_\omega$ can be pinned while moving $T_\omega \mapsto W_\omega$.
   Under any `PosMap V g` on the 6-point set $V = \{p_0, p_1, p_2, p_3, T_\omega, W_\omega\}$, let $a_j = g(p_j)$, $b = g(T_\omega)$, $c = g(W_\omega)$. The preserved 4-pin row `E 4 (a₀, a₁, a₂, a₃, b) (a₀, a₁, a₂, a₃, c)` pumps arbitrarily long strictly increasing chains $a_3 = s_0 < s_1 < \dots < s_m < b$ by induction on $m$ (responding on $\{s_0, \dots, s_m, b\}$ fixes $a_3$ and sends $b$ strictly below $b$). Combining each chain with `Reach a_0 c` and the preserved shift row `E 1 (a₁, a₂) (a₂, a₃)` yields `ShiftChain (k + 1)` for every $k \in \mathbb{N}$. By `shiftChain_step_lower` and `wall_WT k`, this forces $L_k \le a_0$ for all $k$, hence $L_\omega \le a_0$. Then `shiftRow_ge_above_L` gives $L_\omega + \delta_0 \le a_3$, each chain forces $L_\omega + \delta_{k+1} < b$, so $T_\omega = \sup_k (L_\omega + \delta_{k+1}) \le b$, and $b < c$ gives $W_\omega \le c$.
   For `Wall W_ω`, `still` uses `E_eq_of_lt_L_add_omega_of_resp` for $y_i < T_\omega$ and responds directly on $V$ for $y_i = T_\omega$ and $y_i = W_\omega$.

---

## 5. Next Frontier

1. **First wall above $L_{\omega+1} = \varepsilon_0 \cdot \omega^{\omega+1}$:**
   We proved `Reach L_{ω+1} (L_{ω+1} + D)`. By lifting `Reach L_ω W_ω` via `AgreeBelow L_ω L_{ω+1}`, one should be able to prove `Reach L_{ω+1} (L_{ω+1} + (ε₀·ω + ω + 2))` and test whether $L_{\omega+1} + (\varepsilon_0 \cdot \omega + \omega + 2)$ is the exact first wall above $L_{\omega+1}$ (using a 7-point guard extending `V` with one extra point above `W_ω`).
2. **Transfinite wall tower:**
   Notice the pattern emerging across levels:
   - $L_k = \varepsilon_0 \cdot \omega^{k+2}$ has first wall $L_k + \varepsilon_0 \cdot \omega + 2 + (k + 1) = L_k + \varepsilon_0 \cdot \omega + (k + 3)$.
   - $L_\omega = \varepsilon_0 \cdot \omega^\omega$ has first wall $L_\omega + \varepsilon_0 \cdot \omega + \omega + 1$.
   Generalizing the `ShiftChain` + `E_pin_prefix` mechanism into a transfinite induction on $\alpha$ (with a `TransfiniteChain α` predicate generalizing `ShiftChain k`) is the natural route toward understanding all walls up to $\varepsilon_0 \cdot \omega^{\varepsilon_0} = \varepsilon_0^2$ and beyond.

---

## 6. Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEOmegaPowOmega.lean
```

Output (exit code `0`, zero warnings):
```text
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.E_lower_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.E_eq_at_TOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.reach_LOm_WOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_guard_TOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_wall_TOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_hardWallE_TOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_guard_LOm_le_TOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.E_pin_prefix_TOm_WOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.guard_six_points_WOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.wall_WOm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.wall_DOm_mul_add_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.LOmSucc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.closedUnderD_LOmSucc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.reach_LOmSucc_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_guard_LOmSucc_lt_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_wall_LOmSucc_lt_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
