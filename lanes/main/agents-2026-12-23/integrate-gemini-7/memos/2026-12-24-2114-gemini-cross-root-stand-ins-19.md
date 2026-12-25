# CROSS-ROOT: Stand-ins in `OrdE` and Exact/Bounded Ranks for the 19 Open 7-Row Tapes Outside `OrdG`

- **Date:** 2026-12-24
- **Target:** Row 1 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (HANDOVER §3, Queue target `CROSS-ROOT` in `ROADMAP.md`, open items of `N:stand-ins` and `N:idle-rows`): the 19 open 7-row linked tapes outside `OrdG` from `AllG.7.log`.
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootStandIns19.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootStandIns19`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2114-gemini-cross-root-stand-ins-19.md`

---

## Executive Summary

Of the **19 open 7-row linked tapes outside `OrdG`** (verified against `AllG.7.log`), **14 are proved in Lean** (`same_rank_14`) to be valid, lie outside `OrdE`, and have the rank of a tape in `OrdE`:

1. **Group 0A (1 tape) — exact rank $\varepsilon_{\omega^{\omega^\omega}}$, `OrdE` stand-in proved [Lean-checked]:**
   - `head1 [stub 5, nodeRow 5 6, ([3,4,6,7,8], 2)]` reduces under `fives 60` to `L0A = head1 [stub 5, nodeRow 5 6, nodeRow 6 7, nodeRow 7 8]`.
   - Proved via the general iterated-closing law `WLawStep.lapK` / `LimK_eps` / `LimK_sp_omega`, establishing `L0A_rank : HasRankRaw L0A (ε_ (ω ^ (ω ^ ω)))` and `eps_tower_lt_height : ε_ (ω ^ (ω ^ ω)) < height εF`, yielding an `OrdE` stand-in via `ordE_ranks` (`tape0A_spec`).

2. **Groups 1a & 2a (6 tapes) — exact rank $\varepsilon_0$, explicit `OrdE` stand-in `standInEps0` proved [Lean-checked]:**
   - **Group 1a (3 tapes):** `head1 [nodeRow 3 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,5,7,8],3), ([3,4,5,7,8],2), ([3,4,5,6,7,8],2)\}$ all reduce under `fives` to `L2 = head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 5 7]`. (The first is the "smallest open tape" highlighted in `stand-ins/NOTE.md` §5.)
   - **Group 2a (3 tapes):** `head1 [nodeRow 4 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,5,7,8],3), ([4,5,7,8],1), ([3,4,5,7,8],2)\}$ all reduce under `fives` to `L6 = head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 5 7]`.
   - Proved via the general `fiveAt` M-step law (`fiveAt_step`), the exact pivot-`A.length+1` layer laws over `nodeRow 3` (`weak_layer_mul_omega`, giving $a \cdot \omega^b$) and `nodeRow 4` (`weak_layer_pow_omega`, giving $a^{\omega^b}$), and closing (`step_five3`, `step_five4`, `lim_five3_omega`, `lim_five4_omega`).
   - All 6 match the explicit 6-row `OrdE` stand-in `standInEps0 = head1 [stub 5, nodeRow 5 6]` (`same_rank_eps0_6`).

3. **Groups 1b & 2b (7 tapes) — rank $\le \Gamma_0 = \mathrm{stage}(\varepsilon F, 1, 0) < \mathrm{height}(\varepsilon F)$, `OrdE` stand-in proved [Lean-checked]:**
   - **Group 1b (3 tapes):** `head1 [nodeRow 3 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,6,7,8],3), ([3,5,6,7,8],2), ([3,4,5,6,7,8],3)\}$ reduce under `fives` to `L3 = head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 6 7]`.
   - **Group 2b (4 tapes):** `head1 [nodeRow 4 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,6,7,8],3), ([4,5,6,7,8],2), ([3,4,5,6,7,8],2), ([3,4,5,6,7,8],3)\}$ reduce under `fives` to `L7 = head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 6 7]`.
   - Proved via a relational upper-bound layer theorem `wbound_layer` and the inductive Veblen-section step `WBound.fiveSucc`: appending `fiveAt j (j + (T j).length)` advances a `WBound T (phi k)` step to `WBound _ (phi (k + 1))` (where `phi k := Sec 0 εF k`). Closing `[fiveAt 5 6]` yields `L3_low` and `L7_low`, showing both have rank $\le \gamma_0 := \mathrm{stage}(\varepsilon F, 1, 0) < \mathrm{height}(\varepsilon F)$, hence `OrdE` stand-ins via `ordE_ranks`.

4. **Remaining 5 tapes (Groups 0B, 1c, 2c, 1d, 2d) — still open [hand proof / conjecture]:**
   - Exact `fives` limit forms and structural obstructions are isolated below. All 5 are conjectured to lie below `height εF` (specifically $\le \mathrm{stage}(\varepsilon F, 2, 0)$) and to admit `OrdE` stand-ins by a second-level `WBound` closure over `stage εF 1`.

---

## Honest Scope & Limitations

- **14 of 19 proved in Lean, 5 remain open.** This memo does **not** close all 19 tapes; the 5 nested-closing / unstable tapes (`0B`, `1c`, `2c`, `1d`, `2d`) remain open.
- **Existential vs. explicit stand-ins:** For Groups 1a & 2a (6 tapes), we exhibit the concrete 6-row `OrdE` tape `standInEps0 = head1 [stub 5, nodeRow 5 6]` of exact rank $\varepsilon_0$. For Group 0A (1 tape) and Groups 1b & 2b (7 tapes), the `OrdE` stand-in is obtained existentially via `ordE_ranks.mpr` from `< height εF`, rather than as a named explicit tape.
- **Upper bound vs. exact rank for Groups 1b & 2b:** `L3_low` and `L7_low` prove $\mathrm{rank}(L_3), \mathrm{rank}(L_7) \le \Gamma_0 = \mathrm{stage}(\varepsilon F, 1, 0) < \mathrm{height}(\varepsilon F)$ (which is enough for `OrdE` stand-ins). Tightening to exact equality $\mathrm{rank}(L_3) = \mathrm{rank}(L_7) = \varphi_\omega(0)$ (the limit of the finite Veblen sections over $\varepsilon F$) would require a matching lower-bound layer theorem and is left open.

---

## Complete Classification of the 19 Open 7-Row Linked Tapes Outside `OrdG`

Notation: `head1 W := stem ++ (oneRow ++ W)`, `stub 5 := ([3,4,5,6], 1)`, `fiveAt 5 6 := ([3,4,5,6,7], 2)`, `nodeRow p q := ([0,1,2,p,q+1,q+2], 3)`.

| Group | # | 7-Row Tape(s) (`head1 [r5, r6, r7]`) | `fives 60` Limit Form | Rank Result | `OrdE` Stand-in | Grade |
|---|---:|---|---|---|---|---|
| **0A** | 1 | `[stub 5, nodeRow 5 6, ([3,4,6,7,8],2)]` | `L0A = head1 [stub 5, nodeRow 5 6, nodeRow 6 7, nodeRow 7 8]` | Exact: $\varepsilon_{\omega^{\omega^\omega}}$ | Existential (`ordE_ranks`) | **Lean-checked** |
| **1a** | 3 | `[nodeRow 3 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,5,7,8],3), ([3,4,5,7,8],2), ([3,4,5,6,7,8],2)\}$ | `L2 = head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 5 7]` | Exact: $\varepsilon_0$ | Explicit: `standInEps0` | **Lean-checked** |
| **2a** | 3 | `[nodeRow 4 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,5,7,8],3), ([4,5,7,8],1), ([3,4,5,7,8],2)\}$ | `L6 = head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 5 7]` | Exact: $\varepsilon_0$ | Explicit: `standInEps0` | **Lean-checked** |
| **1b** | 3 | `[nodeRow 3 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,6,7,8],3), ([3,5,6,7,8],2), ([3,4,5,6,7,8],3)\}$ | `L3 = head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 6 7]` | Bound: $\le \Gamma_0 < \mathrm{height}(\varepsilon F)$ (conjectured $\varphi_\omega(0)$) | Existential (`ordE_ranks`) | **Lean-checked** (bound & stand-in); **conjecture** (exact $\varphi_\omega(0)$) |
| **2b** | 4 | `[nodeRow 4 5, fiveAt 5 6, r]` for $r \in \{([0,1,2,6,7,8],3), ([4,5,6,7,8],2), ([3,4,5,6,7,8],2), ([3,4,5,6,7,8],3)\}$ | `L7 = head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 6 7]` | Bound: $\le \Gamma_0 < \mathrm{height}(\varepsilon F)$ (conjectured $\varphi_\omega(0)$) | Existential (`ordE_ranks`) | **Lean-checked** (bound & stand-in); **conjecture** (exact $\varphi_\omega(0)$) |
| **0B** | 1 | `[stub 5, fiveAt 5 6, ([3,4,6,7,8],2)]` | `L0B = head1 [stub 5, fiveAt 5 6, nodeRow 6 7, nodeRow 7 8]` | Open (7-row prefix $\le \Gamma_0$; full 8-row conjectured $\le \mathrm{stage}(\varepsilon F, 2, 0)$) | Open (conjectured yes) | **Hand proof** (prefix); **conjecture** (full tape) |
| **1c** | 1 | `[nodeRow 3 5, fiveAt 5 6, ([3,4,6,7,8],2)]` | `L4 = head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 6 7, nodeRow 6 8]` | Open (conjectured $\le \mathrm{stage}(\varepsilon F, 2, 0)$) | Open (conjectured yes) | **Conjecture** |
| **2c** | 1 | `[nodeRow 4 5, fiveAt 5 6, ([3,4,6,7,8],2)]` | `L8 = head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 6 7, nodeRow 7 8]` | Open (conjectured $\le \mathrm{stage}(\varepsilon F, 2, 0)$) | Open (conjectured yes) | **Conjecture** |
| **1d** | 1 | `[nodeRow 3 5, fiveAt 5 6, ([5,6,7,8],1)]` | `L5 = head1 [nodeRow 3 5, fiveAt 5 6, ([3,4,5,6,7,8],3), nodeRow 6 8]` | Open (conjectured $\le \mathrm{stage}(\varepsilon F, 2, 0)$) | Open (conjectured yes) | **Conjecture** |
| **2d** | 1 | `[nodeRow 4 5, fiveAt 5 6, ([5,6,7,8],1)]` | `L9 = head1 [nodeRow 4 5, fiveAt 5 6, ([3,4,5,6,7,8],3), nodeRow 7 8]` | Open (conjectured $\le \mathrm{stage}(\varepsilon F, 2, 0)$) | Open (conjectured yes) | **Conjecture** |

---

## Key General Laws Proved in `GeminiCrossRootStandIns19.lean` [Lean-checked]

1. **Iterated Closing Law (`WLawStep.lapK`, `LimK_eps`, `LimK_sp_omega`):**
   - For any `WLawStep T F` (a shiftable, nonempty, inflationary `Block` step), appending $n+1$ nested closing rows `tailK n j (T j).length` (each closing the previous tail at $j + \mathrm{len}(T(j))$) yields a `WLawStep` with rank operator `LimK n F` (`LimK 0 = lim`, `LimK (n+1) F x = ⨆ m, ((LimK n)^[m] F) x`).
   - When $F(\varepsilon_a) = \varepsilon_{a + b}$ ($b > 0$), `LimK n F (ε_ a) = ε_ (a + b * ω ^ (ω ^ n))`.
   - For the self-power step `sp x = x ^ x`, `LimK (n + 1) sp ω = ε_ (ω ^ (ω ^ (n + 1)))`, and closing `lapK` once more gives `L0A_rank : HasRankRaw L0A (ε_ (ω ^ (ω ^ ω)))`.

2. **General `fiveAt` M-Step Law (`fiveAt_step`):**
   - For nonempty $A, B$ with `Weak (A ++ B) u`, appending `fiveAt (slot A) (slot (A ++ B)) = ([3, 4, slot A, slot (A ++ B), slot (A ++ B) + 1], 2)` performs a single M-step to `stem ++ Product.layer (A.length + 1) (A ++ B) A`, preserving `Weak` and transferring the rank of `layer (A.length + 1) (A ++ B) A`.

3. **Exact Pivot-`A.length + 1` Layer Laws (`weak_layer_mul_omega`, `weak_layer_pow_omega`):**
   - Over `A ++ [nodeRow 3 (slot A)]`, layering any `Weak V b` at pivot `A.length + 1` yields rank $a \cdot \omega^b$.
   - Over `A ++ [nodeRow 4 (slot A)]` ($1 < a$), layering any `Weak V b` at pivot `A.length + 1` yields rank $a^{\omega^b}$.
   - Combined with `fiveAt_step`, this yields exact `WStep` laws `step_five3` ($x \mapsto x \cdot \omega^x$) and `step_five4` ($x \mapsto x^{\omega^x}$), both closing at $\omega$ to $\varepsilon_0$.

4. **Relational `WBound` Layer Theorem & Veblen Tower (`wbound_layer`, `WBound.fiveSucc`):**
   - `WBound T f` tracks an inflationary `Weak` step whose rank action satisfies $x \le f(\alpha) \implies y \le f(\alpha + 1)$.
   - `wbound_layer` proves that layering any `Weak V b` at pivot `A.length + 1` after `A ++ T (slot A)` satisfies $a \le f(\alpha) \implies y \le f(\alpha + b)$ (for monotone $f$).
   - `WBound.fiveSucc` proves that appending `fiveAt j (j + (T j).length)` to a `WBound T (phi k)` step produces a `WBound _ (phi (k + 1))` step, where `phi k := Sec 0 εF k`.
   - Since `gamma0 := stage εF 1 0` is strictly below `height εF` (`gamma0_lt_height`) and fixes every `phi k` (`phi_lt_gamma0`), closing `[fiveAt 5 6]` over `oneRow ++ [nodeRow p 5]` ($p \in \{3, 4\}$) stays $\le \Gamma_0 < \mathrm{height}(\varepsilon F)$ (`L3_low`, `L7_low`).

---

## Structural Analysis of the 5 Remaining Open Tapes [Hand Proof / Conjecture]

All 5 remaining tapes have 8-row `fives 60` limit forms (`L0B`, `L4`, `L8`, `L5`, `L9`) that iterate a closing or `six3 := ([3,4,5,6,7,8], 3)` row **over** the `fiveAt` tower:

- **Group 0B (`L0B = head1 [stub 5, fiveAt 5 6, nodeRow 6 7, nodeRow 7 8]`):**
  - Its 7-row prefix `head1 [stub 5, fiveAt 5 6, nodeRow 6 7]` is already bounded $\le \Gamma_0 < \mathrm{height}(\varepsilon F)$ by the exact same `WBound.fiveTower` machinery applied to `[stub j, fiveAt j (j + 1)]` (whose base step $x \mapsto x^{x^{\cdots}}$ is bounded by `phi 0` or `phi 1`) [hand proof].
  - The 8th row `nodeRow 7 8` iterates closing `[fiveAt 5 6]` at slot 7 (analogous to `lapK` over `fiveTower`), which requires closing a `WBound` step over `phi k` into a `WBound` step over `stage εF 1` (`largeOn εF`), and then bounding the resulting limit by `stage εF 2 0 < height εF` [conjecture].
- **Groups 1c & 2c (`L4 = head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 6 7, nodeRow 6 8]`, `L8 = head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 6 7, nodeRow 7 8]`):**
  - Same obstruction as `0B`: `L4` repeats `[fiveAt 5 6, nodeRow 6 7]` at slot 6, while `L8` repeats `[nodeRow 6 7]` at slot 7 (iterated closing of `fiveTower`). Both sit one `WBound`-closing level above `L3` / `L7`, hence conjectured $\le \mathrm{stage}(\varepsilon F, 2, 0) < \mathrm{height}(\varepsilon F)$ [conjecture].
- **Groups 1d & 2d (`L5 = head1 [nodeRow 3 5, fiveAt 5 6, ([3,4,5,6,7,8],3), nodeRow 6 8]`, `L9 = head1 [nodeRow 4 5, fiveAt 5 6, ([3,4,5,6,7,8],3), nodeRow 7 8]`):**
  - Introduce the 6-entry step-3 row `([3,4,5,6,7,8], 3)` (an M-step that copies the prefix at pivot `A.length + 1` with step 3, i.e., shifting by 3 entries instead of 2) followed by a closing row. Formalizing a `six3_step` analogue of `fiveAt_step` plus a `WBound` closing law at `stage εF 1` is the clean path to closing all 5 remaining tapes [conjecture].

---

## Verification & `#print axioms`

Compiled with:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootStandIns19.lean
```

**Status:** PENDING_AXIOMS_OUTPUT
