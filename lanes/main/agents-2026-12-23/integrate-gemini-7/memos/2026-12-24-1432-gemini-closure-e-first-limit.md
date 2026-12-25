# Memo: Resolution of Row 26 (`closure-e-first-limit`, CLOSURE on E)

- **Date**: 2026-12-24
- **Target**: Row 26 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`closure-e-first-limit`, part of Row 5 / CLOSURE on E)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1432-gemini-closure-e-first-limit.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEFirstLimit.lean` (`LogicUnity.CrossRepo.GeminiClosureEFirstLimit`)

## Summary of Answers

Let $D := \varepsilon_0 \cdot \omega + 3$ and $l := D \cdot \omega = (\varepsilon_0 \cdot \omega + 3) \cdot \omega = \varepsilon_0 \cdot \omega^2$, the first limit of walls not passed by `RoadClosureEWalls`. All three questions of Row 26 are completely resolved unconditionally in ZFC:

1. **Is $l$ guarded (and hence a wall)?** **No.** (**Lean-checked**: `not_guard_l`, `not_hardWallE_l`, `not_wall_l`.)
   - More generally, for *every* positive ordinal $l$ with walls cofinal below $l$, every $E$-row with roof $l$ is reflexive (`row_eq_at_limit_of_walls`), no $c < l$ reaches $l$ (`not_reach_lt_of_cofinal_walls`), and $\mathrm{Reach}(l, l + 1)$ holds (`reach_succ_of_limit_of_walls`).
2. **Which is the next guarded point $t \ge l$?** **$l + D = (\varepsilon_0 \cdot \omega + 3) \cdot (\omega + 1) = \varepsilon_0 \cdot \omega^2 + \varepsilon_0 \cdot \omega + 3$.** (**Lean-checked**: `next_guarded_eq_l_add_D`.)
   - $\mathrm{Reach}(l, l + D)$ holds (`reach_l_add_D`), so no $t \in [l, l + D)$ is guarded, a `HardWallE`, or a `Wall` (`not_guard_between`, `not_hardWallE_between`, `not_wall_between`).
   - $l + D$ is guarded by the 5-point set $V = \{l,\; l + \varepsilon_0 \cdot \omega,\; l + \varepsilon_0 \cdot \omega + 1,\; l + \varepsilon_0 \cdot \omega + 2,\; l + D\}$, which simultaneously guards both $l + D$ and $l$ (`guard_l_add_D_both`, `guard_l_add_D`, `guard_l_add_D_l`).
3. **Does a row with a higher roof move an entry between $l$ and the next guarded point (or is $l + D$ a wall)?** **No; $l + D$ is a `Wall` unconditionally in ZFC.** (**Lean-checked**: `wall_l_add_D`, `no_moved_between_l_and_l_add_D`.)
   - Every $E$-row with roof $y_n > l + D$ fixes every interior entry $y_i \le l + D$ (`no_moved_between_l_and_l_add_D`).
   - Consequently, $l + D$ is a `HardWallE` (`hardWallE_l_add_D`), $\mathrm{lh}_E(l) = l + D$ (`lh_l`), the next wall $\ge l$ is $l + D$ (`next_wall_eq_l_add_D`), and the wall pattern restarts identically after $l + D$: $\mathrm{Wall}(l + D + 1 + q) \iff \mathrm{Wall}(q)$ (`wall_l_add_D_add`, via `RoadClosureEWalls.wall_add`).

## Claim-by-Claim Grading

| Claim | Grade | Lean Theorem |
|---|---|---|
| $l = (\varepsilon_0 \cdot \omega + 3) \cdot \omega = \varepsilon_0 \cdot \omega^2$ | Lean-checked | `l_eq_eps0_mul_omega_sq` |
| Walls are cofinal below $l$ | Lean-checked | `walls_cofinal_l` |
| At any limit of walls, every row with roof $l$ is reflexive; no $c < l$ reaches $l$; $\mathrm{Reach}(l, l+1)$ holds | Lean-checked | `row_eq_at_limit_of_walls`, `not_reach_lt_of_cofinal_walls`, `reach_succ_of_limit_of_walls` |
| $l$ is not guarded, not a `HardWallE`, and not a `Wall` | Lean-checked | `not_guard_l`, `not_hardWallE_l`, `not_wall_l` |
| Exact transfer $E_m(l + a, l + b) \iff E_m(\varepsilon_0 + a, \varepsilon_0 + b)$ for $0 < b_m \le \varepsilon_0 \cdot \omega + 2$ | Lean-checked | `E_l_iff_eps0` |
| Pin-dropping for rows with roof in $(l, l + \varepsilon_0 \cdot \omega + 2]$ and pins $< l$ | Lean-checked | `E_l_drop_pin` |
| $\mathrm{Reach}(l, l + D)$ and shifted shift-row at $l + \varepsilon_0 \cdot \omega$ | Lean-checked | `reach_l_add_D`, `shiftRow_l` |
| No $t \in [l, l + D)$ is guarded, a `HardWallE`, or a `Wall` | Lean-checked | `not_guard_between`, `not_hardWallE_between`, `not_wall_between` |
| $\{l, l + \varepsilon_0 \cdot \omega, l + \varepsilon_0 \cdot \omega + 1, l + \varepsilon_0 \cdot \omega + 2, l + D\}$ guards both $l + D$ and $l$ | Lean-checked | `guard_l_add_D_both`, `guard_l_add_D`, `guard_l_add_D_l` |
| Next guarded point $\ge l$ is $l + D$ | Lean-checked | `next_guarded_eq_l_add_D` |
| Interior no-move on $(l, l + \varepsilon_0 \cdot \omega]$ for rows with $l < u_0 \lor l + D < v_m$ | Lean-checked | `E_eq_of_l_lt_y_le_l_add_eps0_mul_omega` |
| `Wall (l + D)` and no entry $\le l + D$ moved by any row with roof $> l + D$ | Lean-checked | `wall_l_add_D`, `no_moved_between_l_and_l_add_D` |
| `HardWallE (l + D)`, $\mathrm{lh}_E(l) = l + D$, next wall $\ge l$ is $l + D$, and `Wall (l + D + 1 + q) ↔ Wall q` | Lean-checked | `hardWallE_l_add_D`, `lh_l`, `next_wall_eq_l_add_D`, `wall_l_add_D_add` |

## Proof Architecture

1. **Section 0–1 (Limit-of-Walls Behavior)**: Using the cofinal sequence of walls $W_n = D \cdot n + (\varepsilon_0 \cdot \omega + 2)$ (`wall_mul`), `Wall.split` forces every $E$-row with roof $l$ to be reflexive. This immediately yields `Reach l (l + 1)` via the identity on $< l$ (sending $l$ to any $W_N + 1$ above the finite challenge set $F \cap l$), refuting `Guard l l`, `HardWallE l`, and `Wall l`.
2. **Section 2 (Simultaneous Transfer on $[l, l + \varepsilon_0 \cdot \omega + 2]$)**: By well-founded induction on $0 < c \le \varepsilon_0 \cdot \omega + 2$, we prove jointly:
   - **(A)** $E_m(l + a, l + b) \iff E_m(\varepsilon_0 + a, \varepsilon_0 + b)$ for $b_m = c$, and
   - **(B)** pin-dropping for $E_n(u, v)$ with $v_n = l + c$ and a `< l` fixed prefix.
   In the reverse direction of (A), $\mathrm{Reach}(l, l + c)$ is built by $f_N(z) = z$ for $z < l$ and $f_N(z) = (W_N + 1) + (\varepsilon_0 + (z - l))$ for $z \ge l$, using `wall_shift (wall_mul N)` together with IH (A) and IH (B).
3. **Section 3 (`Reach l (l + D)` and Next Guarded Point)**: The same $f_N$ construction using the completed `E_l_iff_eps0` and `E_l_drop_pin` gives `Reach l (l + D)`, ruling out any guarded point in $[l, l + D)$. Conversely, any `PosMap` $g$ on $V = \{l, l + \varepsilon_0 \cdot \omega, l + \varepsilon_0 \cdot \omega + 1, l + \varepsilon_0 \cdot \omega + 2, l + D\}$ preserves both `reach_l_add_D` and `shiftRow_l`:
   - If $g(l + D) < l + D$, then $g(l + \varepsilon_0 \cdot \omega + 2) \le l + \varepsilon_0 \cdot \omega + 1$.
   - If $g(l + \varepsilon_0 \cdot \omega + 2) < l$, locating it in a block $[D \cdot k, D \cdot (k+1))$ and applying `wall_shift (wall_mul (k-1))` + `eps0_mul_omega_lt_y_of_proper_move` pins $g(l + \varepsilon_0 \cdot \omega + 2)$ to the exact wall $W_k$, contradicting `hardWall_of_wall` on `Reach (g l) (g (l + D))`.
   - If $l \le g(l + \varepsilon_0 \cdot \omega + 2) \le l + \varepsilon_0 \cdot \omega + 1$, `E_l_iff_eps0` + `eps0_mul_omega_lt_y_of_proper_move` gives $\varepsilon_0 \cdot \omega + 2 \le \varepsilon_0 \cdot \omega + 1$, contradiction.
   - Finally $l \le g(l)$ follows from `hardWall_of_wall` at a cofinal wall below $l$.
4. **Section 4 (`Wall (l + D)`)**: Mirroring `JointPinsEps0ShiftPinning.E_eq_of_y_le_eps0_mul_omega` via `E_l_iff_eps0` (with $l \le f(l)$ supplied either by `rf.fix` when $l < u_0$ or by `guard_l_add_D_l` when $l + D < v_m$) gives interior no-move on $(l, l + \varepsilon_0 \cdot \omega]$. The remaining three points $l + \varepsilon_0 \cdot \omega + 1$, $l + \varepsilon_0 \cdot \omega + 2$, and $l + D$ are then ruled out by responding on $\{l, l + \varepsilon_0 \cdot \omega, l + \varepsilon_0 \cdot \omega + 1, l + \varepsilon_0 \cdot \omega + 2\}$ (using `shiftRow_l`) and `guard_l_add_D`.

## Scope & What Remains Open for Row 5 (CLOSURE on E)

- **Strength / scope**: This resolves Row 26 completely for the first limit of walls $l = D \cdot \omega$, and shows that the wall pattern is *not* broken at $l$: instead of $l$ being a wall, $l$ acts as a fresh "$\varepsilon_0$-like" unguarded base of width $D$, with `Wall (l + D)` holding and `wall_add` restarting the pattern at $l + D + 1$.
- **What remains open**: Extending this argument to *arbitrary* limits of walls (e.g., $D \cdot (\omega \cdot 2)$, $D \cdot \omega^2$, or a general limit of walls $\lambda$) to close Row 5 in full. Note that Section 1 (`row_eq_at_limit_of_walls`, `not_reach_lt_of_cofinal_walls`, `reach_succ_of_limit_of_walls`) is already proved for arbitrary limits of walls, while Sections 2–4 specialize to $l = D \cdot \omega$ (in particular, using the explicit cofinal wall family $W_n = D \cdot n + (\varepsilon_0 \cdot \omega + 2)$ and its block decomposition below $l$).

## Lean Compilation & `#print axioms` Verification

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEFirstLimit.lean
```
Exit code: `0` (zero errors, zero warnings, no `sorry`, no `native_decide`).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.not_guard_l' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.not_wall_l' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.reach_l_add_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.next_guarded_eq_l_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.wall_l_add_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.no_moved_between_l_and_l_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.lh_l' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.next_wall_eq_l_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEFirstLimit.wall_l_add_D_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
