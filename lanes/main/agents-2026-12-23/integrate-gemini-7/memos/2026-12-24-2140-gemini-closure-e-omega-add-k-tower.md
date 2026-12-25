# Memo: CLOSURE on E — Exact Wall Tower at $\varepsilon_0 \cdot \omega^{\omega + k}$ ($k \in \mathbb{N}$) and Resolution of $\varepsilon_0 \cdot \omega^{\omega \cdot 2}$

- **Date:** 2026-12-24 22:12 CST
- **Target:** Rows 5 & 26 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`CLOSURE on E: S_E = C_E`, Active 1 / Parked Open in `ROADMAP.md`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2140-gemini-closure-e-omega-add-k-tower.md` (`Status: DONE`)
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEOmegaAddKTower.lean` (module `LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower`, 3,821 lines)
- **Verification:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEOmegaAddKTower.lean` — `EXIT_CODE=0`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`; all 23 `#print axioms` checks use only `[propext, Classical.choice, Quot.sound]`.

---

## 1. Executive Summary

This memo extends the formalized `CLOSURE on E` wall-tower analysis directly against the repository's `LogicUnity.CrossRepo.GeminiClosureEWallTower` from the first limit-of-limits wall at $\varepsilon_0 \cdot \omega^\omega$ all the way through:

1. **The full $\omega + k$ successor tower** at $L_{\omega+k} = \varepsilon_0 \cdot \omega^{\omega + k}$ for every $k : \mathbb{N}$:
   - Exact Cantor normal form $L_{\omega+k} = \varepsilon_0 \cdot \omega^{\omega + k}$ (`LOmK_eq`) and first wall $W_{\omega+k} = \varepsilon_0 \cdot \omega^{\omega + k} + (\varepsilon_0 \cdot \omega + \omega) + 1 + k$ (`WOmK_eq`).
   - `ClosedUnderD (LOmK k)`, unguarded reachability `Reach (LOmK k) (WOmK k)`, strict minimality (`¬ Guard α α` and `¬ Wall α` for all $L_{\omega+k} \le \alpha < W_{\omega+k}$), `Wall (WOmK k)`, and full periodicity `Wall (D_{\omega+k} \cdot n + r) \leftrightarrow Wall r` for all $n : \mathbb{N}$ and $r : \mathrm{Ordinal}$.
2. **Complete resolution of the next limit-of-limits** $L_{\omega \cdot 2} = \sup_{k < \omega} L_{\omega+k} = \varepsilon_0 \cdot \omega^{\omega \cdot 2}$:
   - Exact Cantor normal form `LOm2_eq` and `ClosedUnderD LOm2`.
   - Unguarded reachability up to every finite step $L_{\omega \cdot 2} + \delta_\omega(k)$ (`reach_LOm2_add_deltaOm`), up to the limit roof $T_{\omega \cdot 2} = L_{\omega \cdot 2} + (\varepsilon_0 \cdot \omega + \omega \cdot 2)$ (`reach_LOm2_TOm2`), and up to $W_{\omega \cdot 2} = T_{\omega \cdot 2} + 1$ (`reach_LOm2_WOm2`).
   - Rigidity of `E`-rows with roof $T_{\omega \cdot 2}$ (`E_eq_at_TOm2`: every coordinate below the top index is fixed).
   - Refutation of `Guard`, `Wall`, and `HardWallE` at $T_{\omega \cdot 2}$ (`not_guard_TOm2`, `not_wall_TOm2`, `not_hardWallE_TOm2`), and non-existence of guards throughout $[L_{\omega \cdot 2}, T_{\omega \cdot 2}]$ (`not_guard_LOm2_le_TOm2`).
   - Exact first wall at $W_{\omega \cdot 2} = T_{\omega \cdot 2} + 1$ via an explicit **8-point self-pumping guard** `VWOm2` (`guard_eight_points_WOm2`, `wall_WOm2`), together with full periodicity `Wall (D_{\omega \cdot 2} \cdot n + r) \leftrightarrow Wall r` (`wall_DOm2_mul_add_iff`).
   - Entry into the next successor tier: $L_{\omega \cdot 2 + 1} = D_{\omega \cdot 2} \cdot \omega = \varepsilon_0 \cdot \omega^{\omega \cdot 2 + 1}$ (`LOm2Succ_eq`), `ClosedUnderD LOm2Succ`, and `Reach LOm2Succ (LOm2Succ + D)` (`reach_LOm2Succ_add_D`).

---

## 2. Plain Scope & Limitations

This result is **strictly weaker than global `CLOSURE on E` ($S_E = C_E$)**:

- It proves the exact wall structure and periodicity up to $L_{\omega \cdot 2 + 1} = \varepsilon_0 \cdot \omega^{\omega \cdot 2 + 1}$ (and for every $L_{\omega+k}$, $k : \mathbb{N}$), establishing that the same pumping mechanism repeats at the second limit of limits $\varepsilon_0 \cdot \omega^{\omega \cdot 2}$ with a concrete 8-point guard (up from the 6-point guard at $\varepsilon_0 \cdot \omega^\omega$).
- It does **not** prove global `S_E = C_E` across all ordinals, nor does it yet uniformize the limit-of-limits wall construction across arbitrary limit ordinals $\lambda$ (such as $\omega \cdot m$, $\omega^2$, or $\varepsilon_0$).
- Note that all ordinals treated here are $\ge \varepsilon_0 \cdot \omega^\omega$, so no sub-$\varepsilon_0$ numerical values were evaluated (R1Calculator `endpoint`/`intervalCheck` does not apply above $\varepsilon_0$), and no Wilken printed values were used.

---

## 3. Graded Claims Table

| # | Claim / Result | Lean Symbol | Grade |
|---|---|---|---|
| 1 | $L_{\omega+k} = \varepsilon_0 \cdot \omega^{\omega + k}$ for all $k : \mathbb{N}$ | `LOmK_eq` | **Lean-checked** |
| 2 | $W_{\omega+k} = \varepsilon_0 \cdot \omega^{\omega + k} + (\varepsilon_0 \cdot \omega + \omega) + 1 + k$ for all $k : \mathbb{N}$ | `WOmK_eq` | **Lean-checked** |
| 3 | `ClosedUnderD (LOmK k)` for all $k : \mathbb{N}$ | `closedUnderD_LOmK` | **Lean-checked** |
| 4 | `Reach (LOmK k) (WOmK k)` for all $k : \mathbb{N}$ | `reach_LOmK_WOmK` | **Lean-checked** |
| 5 | `Wall (WOmK k)` for all $k : \mathbb{N}$ | `wall_WOmK` | **Lean-checked** |
| 6 | Periodicity `Wall (DOmK k * n + r) ↔ Wall r` for all $k, n : \mathbb{N}$ and $r$ | `wall_DOmK_mul_add_iff` | **Lean-checked** |
| 7 | No guards or walls in $[L_{\omega+k}, W_{\omega+k})$ for all $k : \mathbb{N}$ | `not_guard_LOmK_lt_WOmK`, `not_wall_LOmK_lt_WOmK` | **Lean-checked** |
| 8 | $L_{\omega \cdot 2} = \varepsilon_0 \cdot \omega^{\omega \cdot 2}$ | `LOm2_eq` | **Lean-checked** |
| 9 | `ClosedUnderD LOm2` | `closedUnderD_LOm2` | **Lean-checked** |
| 10 | `Reach LOm2 (LOm2 + deltaOm k)` for all $k : \mathbb{N}$ | `reach_LOm2_add_deltaOm` | **Lean-checked** |
| 11 | `Reach LOm2 TOm2` where $T_{\omega \cdot 2} = L_{\omega \cdot 2} + (\varepsilon_0 \cdot \omega + \omega \cdot 2)$ | `reach_LOm2_TOm2` | **Lean-checked** |
| 12 | Every `E`-row with roof $q(m) = T_{\omega \cdot 2}$ fixes all $i < m$ | `E_eq_at_TOm2` | **Lean-checked** |
| 13 | `Reach LOm2 WOm2` where $W_{\omega \cdot 2} = T_{\omega \cdot 2} + 1$ | `reach_LOm2_WOm2` | **Lean-checked** |
| 14 | `¬ Guard TOm2 TOm2`, `¬ Wall TOm2`, `¬ HardWallE TOm2`, and `¬ Guard α α` on $[L_{\omega \cdot 2}, T_{\omega \cdot 2}]$ | `not_guard_TOm2`, `not_wall_TOm2`, `not_hardWallE_TOm2`, `not_guard_LOm2_le_TOm2` | **Lean-checked** |
| 15 | 8-point self-pumping guard at $W_{\omega \cdot 2}$ (`VWOm2`) | `guard_eight_points_WOm2` | **Lean-checked** |
| 16 | `Wall WOm2` and periodicity `Wall (DOm2 * n + r) ↔ Wall r` | `wall_WOm2`, `wall_DOm2_mul_add_iff` | **Lean-checked** |
| 17 | $L_{\omega \cdot 2 + 1} = D_{\omega \cdot 2} \cdot \omega = \varepsilon_0 \cdot \omega^{\omega \cdot 2 + 1}$, `ClosedUnderD LOm2Succ`, and `Reach LOm2Succ (LOm2Succ + D)` | `LOm2Succ_eq`, `closedUnderD_LOm2Succ`, `reach_LOm2Succ_add_D` | **Lean-checked** |
| 18 | For every finite $m \ge 1$, the first wall above $\varepsilon_0 \cdot \omega^{\omega \cdot m}$ occurs at $\varepsilon_0 \cdot \omega^{\omega \cdot m} + (\varepsilon_0 \cdot \omega + \omega \cdot m) + 1$ via a $(4 + 2m)$-point guard | — | **Conjecture** |

---

## 4. Proof Architecture

`GeminiClosureEOmegaAddKTower.lean` is self-contained on top of `LogicUnity.CrossRepo.GeminiClosureEWallTower` (without importing any inbox-only files):

1. **Section 1 (`LOm` / `TOm` / `WOm` base at $\varepsilon_0 \cdot \omega^\omega$):** Re-establishes `E_eq_at_TOm`, `reach_LOm_WOm`, `not_guard_TOm`, `E_pin_prefix_TOm_WOm`, `guard_six_points_WOm`, and `wall_WOm` directly from `GeminiClosureEWallTower` so the file compiles standalone against the repo.
2. **Section 2 (General agreement & abstract pumping):**
   - `agreeBelow_iSup`, `agreeBelow_omega_of_reach`, `reach_of_above_LOm_delta`, and `reach_of_above_LOm_omega` lift `AgreeBelow` and `Reach` across any two `ClosedUnderD` ordinals with unbounded wall-blocks below them.
   - `PumpTuple` packages a 6-tuple $(a_0, a_1, a_2, a_3, b, c)$ carrying the shift row `E 1 (a1, a2) (a2, a3)`, `Reach a0 c`, and the 4-pin row `E 4 (a0, a1, a2, a3, b) (a0, a1, a2, a3, c)`.
   - `PumpChain k` extends a `PumpTuple` by $k$ consecutive successor pins at the top, providing a clean inductive witness that prevents any `PosMap` from dropping $a_0$ into a level below $L_{\omega+k}$ while keeping the top pin below the next wall.
3. **Section 3 (The $\omega + k$ tower `TowerOmInv k`):**
   - Defines `LOmK 0 = LOm`, `LOmK (k + 1) = DOmK k * ω`, `WOmK k = LOmK k + deltaOm k`, `DOmK k = WOmK k + 1` where `deltaOm k = (eps0 * ω + ω) + 1 + k`.
   - Proves `TowerOmInv k` by induction on `k`, bundling `ClosedUnderD (LOmK k)`, `Reach (LOmK k) (WOmK k)`, `Wall (WOmK k)`, `PumpChain k` at `LOmK k`, and the exact $(6 + k)$-point guard at `WOmK k`.
4. **Section 4 (The $\omega \cdot 2$ limit $L_{\omega \cdot 2}$):**
   - Proves `reach_LOm2_add_deltaOm k` by induction on `k` using `agreeBelow_LOmK_LOm2_of_reach` and `E_lower_roof`, then takes the supremum to obtain `reach_LOm2_TOm2`.
   - Proves `E_eq_at_TOm2` by ruling out $q(i) < L_{\omega \cdot 2}$ (wall below $L_{\omega \cdot 2}$), $p(i) < L_{\omega \cdot 2}$ (`PumpChain (k + 1)` contradiction), $p(i) = L_{\omega \cdot 2}$ (`Reach LOm2 TOm2` + shift contradiction), and $L_{\omega \cdot 2} < p(i) < q(i) < T_{\omega \cdot 2}$ (`AgreeBelow` transfer to a lower `LOmK k`).
   - Deduces `reach_LOm2_WOm2`, `not_guard_TOm2`, `not_wall_TOm2`, `not_hardWallE_TOm2`, and `not_guard_LOm2_le_TOm2`.
   - Constructs the **8-point guard** `VWOm2` consisting of $\{L_{\omega \cdot 2},\; L_{\omega \cdot 2} + 1,\; L_{\omega \cdot 2} + 2,\; L_{\omega \cdot 2} + 3,\; L_{\omega \cdot 2} + (\varepsilon_0 \cdot \omega + \omega),\; L_{\omega \cdot 2} + (\varepsilon_0 \cdot \omega + \omega) + 1,\; T_{\omega \cdot 2},\; W_{\omega \cdot 2}\}$: the first 6 points pin $L_{\omega \cdot 2}$ through $L_{\omega \cdot 2} + (\varepsilon_0 \cdot \omega + \omega) + 1$ using the $\omega$-layer shift and 4-pin rows, while the final 2 points $(T_{\omega \cdot 2}, W_{\omega \cdot 2})$ self-pump the $\omega \cdot 2$ roof via `E_pin_prefix_TOm2_WOm2` to force $g(W_{\omega \cdot 2}) = W_{\omega \cdot 2}$.
5. **Section 5 (Periodicity and entry into $L_{\omega \cdot 2 + 1}$):**
   - Proves `wall_DOm2_mul_add_iff`, `LOm2Succ_eq`, `closedUnderD_LOm2Succ`, and `reach_LOm2Succ_add_D`.

---

## 5. Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEOmegaAddKTower.lean
```

Exact output (`EXIT_CODE=0`):
```text
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.LOmK_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.WOmK_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.closedUnderD_LOmK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.reach_LOmK_WOmK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.wall_WOmK' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.wall_DOmK_mul_add_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.not_guard_LOmK_lt_WOmK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.not_wall_LOmK_lt_WOmK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.LOm2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.closedUnderD_LOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.reach_LOm2_add_deltaOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.reach_LOm2_TOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.E_eq_at_TOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.reach_LOm2_WOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.not_guard_TOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.not_wall_TOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.not_hardWallE_TOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.not_guard_LOm2_le_TOm2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.wall_WOm2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.wall_DOm2_mul_add_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.LOm2Succ_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.closedUnderD_LOm2Succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower.reach_LOm2Succ_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 6. Next Frontier

To push Rows 5 & 26 toward global `S_E = C_E`, the cleanest next step revealed by the 6-point ($\omega$) $\to$ 8-point ($\omega \cdot 2$) guard pattern is:

1. **Abstract the `LimitTower` step:** Factor the transition from a `ClosedUnderD` limit $L_\lambda$ with a finite guard of size $g(\lambda)$ to the successor tower $L_{\lambda + k}$ (guard size $g(\lambda) + k$) and thence to $L_{\lambda + \omega}$ (guard size $g(\lambda) + 2$, adding $(T_{\lambda+\omega}, W_{\lambda+\omega})$ on top of the $\lambda$-guard).
2. **Test the first limit of limit-of-limits ($\varepsilon_0 \cdot \omega^{\omega^2}$):** Because each $\omega \cdot m \to \omega \cdot (m + 1)$ step adds 2 guard points, at $\omega^2 = \sup_m (\omega \cdot m)$ the naive union of finite guards becomes infinite — so resolving $\varepsilon_0 \cdot \omega^{\omega^2}$ is the true structural bottleneck for understanding whether a finite guard still exists there (or whether a compression lemma collapses the $\omega \cdot m$ spine back to a bounded-size guard).
