## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Stage 3, One Measure (`movers-sums`): New Movers in Closure Along Orders Longer Than $\omega$

- **Date:** 2026-12-24 02:21 CST
- **Target:** Open item #4 of `lanes/main/agents-2026-12-23/movers-sums/NOTE.md` (sub-item of Row 21 of `lanes/main/BLOCKED-OPUS56.md`, `ROADMAP.md` Stage 3 / ONE MEASURE): *"Along orders longer than $\omega$ the closure adds new movers, not only new points. Whether this can be avoided is not examined."*
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0205-gemini-stage3-movers-sums-new-movers.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasBothNewMovers.lean` (module `LogicUnity.CrossRepo.GeminiMeasBothNewMovers`, compiles cleanly against the repo as-is via `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`).

## Summary of Findings

The question has a **sharp ordinal threshold at $\alpha = \omega \cdot 2$**—not at $\omega$—and a **uniform constant upper bound of $+3$ new movers** for all index orders $\alpha$:

1. **Mover-count exponent ceiling (`Lean-checked`):**
   - `closed_zero_movers_exp_zero`: Every closed seed pattern `Q` (`Gaps Q e`) with `0` movers has all gap exponents equal to `0` (hence all least-copy places below $\omega$).
   - `closed_one_mover_exp_le_one` & `closed_one_mover_pl_lt_omega_sq`: Every closed seed pattern `Q` with at most `1` mover has all gap exponents $\le 1$ (since a single mover cannot both map some $b \le t$ to $i > t$ and fix $t + 1$, `gaps_mover_no_fix_between`), so every least-copy place satisfies $\mathrm{pl}(e, i) < \omega^2$.
   - `two_movers_unbounded_exp`: Two movers already suffice to reach arbitrarily large finite gap exponents $k \in \mathbb{N}$ via the explicit closed family `twoPat k` (`2k + 2` seeds, `2` movers, padded exponent list `[0, 0, 1, 0, 2, ..., 0, k]`, maximum exponent `k`).

2. **Exact sharp threshold $\alpha = \omega \cdot 2$ for avoiding new movers (`Lean-checked`):**
   - **Below $\omega \cdot 2$, new movers are always avoidable (`fill_no_new_movers_lt_omega_mul_two`, `gen_in_no_new_movers_lt_omega_mul_two`):** For every index order $\alpha < \omega \cdot 2$, every copy $\rho$ of a seed pattern $D$ along $\alpha$ lies in a copy of a closed pattern $Q$ containing $D$ with **zero new movers** (`Q.2.length = D.2.length`). The same holds at the `JPat` level (`(gen r h D v N).movs.length = P.movs.length`).
     - *Proof idea:* If all $\rho_i < \omega$, the all-zero grid $0, 1, \dots, M$ needs no new movers. If $\omega < \alpha < \omega \cdot 2$, write $\alpha = \omega + N$ ($N \in \mathbb{N}$). Every strictly increasing $\sigma : \mathrm{Iio}(\omega + N) \to \mathrm{Iio}(\omega + N)$ maps finite ordinals to finite ordinals (`strictMono_lt_omega`) and fixes every ordinal $\ge \omega$ (`strictMono_fix_ge_omega`). If no mover strictly moves any seed, $D$ itself is already closed with all-zero exponents. Otherwise some existing mover $l_0 \in D.2$ has $\sigma_0$ strictly increasing above some $n_0 < \omega$; choosing $M_0 \ge \max(n_0, \text{finite }\rho_i)$, $M = \sigma_0(M_0) > M_0$, and $K = \max\{k \mid \omega + k \in \mathrm{ran}(\rho)\}$, we form the grid $0, \dots, M, \omega, \dots, \omega + K$ (`e = replicate M 0 ++ [1] ++ replicate K 0`) and simply append `[(M₀, M), (M + 1, M + 1)]` to the **existing** mover $l_0$.
   - **At and above $\omega \cdot 2$, new movers are unavoidable (`new_movers_unavoidable_ge_omega_mul_two`, `jpat_new_movers_unavoidable_ge_omega_mul_two`):** For every $\alpha \ge \omega \cdot 2$, the explicit 5-seed, 1-mover pattern
     $$D = (5,\; [[(0, 2), (3, 4)]])$$
     has a valid copy $\rho = (0, 1, 2, \omega, \omega + 1)$ along $\alpha$ (`counterRho_strictMono`, `counterRho_ext`, witnessed by $\sigma(n) = n + 2$ for $n < \omega$ and $\sigma(\gamma) = \gamma + 1$ for $\gamma \ge \omega$, which stays below $\omega \cdot 2 \le \alpha$). Yet **every** closed pattern $Q$ containing $D$ with a copy $X$ extending $\rho$ must have `2 ≤ Q.2.length` (strictly more than `D.2.length = 1`).
     - *Proof idea:* Let $l' \in Q.2$ extend $[(0,2),(3,4)]$, so $(P(0), P(2)) \in l'$ and $(P(3), P(4)) \in l'$. Since $P(0) < P(2) < P(3) < P(4)$ and $P(2) - P(0) \ge 2$ while $\rho(3) = \omega$, if all exponents before $P(3)$ were $0$ then `Gaps` would force $P(2) + (P(3) - P(0)) \le P(4)$, which contradicts $X(P(4)) = \omega + 1$ unless $P(4) - P(3) \ge 2$—wait: in fact, even simpler, `X(P(3)) = ω` and `X(P(4)) = ω + 1` force `P(4) = P(3) + 1`, so `P(2) + (P(3) - P(0)) ≤ P(3) + 1` contradicts `P(0) + 2 ≤ P(2)`! Hence some exponent $e[j] \ge 1$ occurs before $P(3)$; the maximal $j < P(3)$ with $e[j] \ge 1$ must be $j = P(3) - 1$ (since $X(P(3)) = \omega$ leaves no room for a non-zero gap followed by $P(3) - 1 - j > 0$ steps before $\omega$? Actually we use `X(P(3)) = ω` and `gap_ge` directly: any `e[j] ≥ 1` gives `X(j) + ω ≤ X(j+1) ≤ ω`, forcing `j + 1 = P(3)`!). Thus `e[P(3) - 1] ≥ 1`, so `Gaps Q e` requires some mover $m \in Q.2$ fixing $P(3)$, i.e. $(P(3), P(3)) \in m$. Since $l'$ moves $P(3)$ to $P(4) > P(3)$, `Gaps` forbids $m = l'$, forcing $Q.2$ to contain at least two distinct movers $l' \ne m$.
     - The same obstruction lifts verbatim to the 5-point, 1-mover `JPat` `counterJPat := ⟨[], [[(0, 2, true), (3, 4, true)]]⟩` with copy `counterJCopy r h hα i = seed (counterRho hα i)`: every closed `gen r h Q v N` containing `counterJPat` with a copy extending `counterJCopy` satisfies `2 ≤ (gen r h Q v N).movs.length`.

3. **Uniform $+3$ new-mover closure for arbitrary $\alpha$ (`Lean-checked`):**
   - `fill_three_new_movers` & `gen_in_three_new_movers`: In `RoadCrossRootMainMeasBothFill.lean`, `wit e` adds one new mover per non-zero stair entry of `e` (unboundedly many new movers as the pattern grows). By partitioning the non-zero stair indices $t < e.\mathrm{length}$ into 3 congruence classes modulo $3$ (`witMod e 0`, `witMod e 1`, `witMod e 2`) and using `[(t - 1, t), (t + 1, t + 1)]` at each such $t$, distinct indices $t_1 < t_2$ in the same class satisfy $t_1 + 1 < t_2 - 1$, so their pairs never interfere and every cross-pair inequality follows from ordinal subtraction antitonicity (`ord_sub_antitone`) and the stair absorption lemma `Stair.place`.
   - This yields `Closed Q` with `Q.2.length ≤ D.2.length + 3` for **every** ordinal $\alpha$ and every seed pattern $D$, and `(gen r h D v N).movs.length ≤ P.movs.length + 3` for every `JPat` $P$.

## Claim Grading & Honest Scope Notes

| Claim | Grade | Lean Theorem(s) |
|---|---|---|
| `0` movers $\implies$ all exponents `0` | **Lean-checked** | `closed_zero_movers_exp_zero` |
| $\le 1$ mover $\implies$ all exponents $\le 1$ and $\mathrm{pl}(e, i) < \omega^2$ | **Lean-checked** | `closed_one_mover_exp_le_one`, `closed_one_mover_pl_lt_omega_sq` |
| `2` movers reach arbitrarily large finite exponents | **Lean-checked** | `two_movers_unbounded_exp` |
| Below $\omega \cdot 2$, closure never needs new movers (`fill` and `gen_in`) | **Lean-checked** | `fill_no_new_movers_lt_omega_mul_two`, `gen_in_no_new_movers_lt_omega_mul_two` |
| At every $\alpha \ge \omega \cdot 2$, new movers are unavoidable (`fill` and `gen_in`) | **Lean-checked** | `new_movers_unavoidable_ge_omega_mul_two`, `jpat_new_movers_unavoidable_ge_omega_mul_two` |
| Along every $\alpha$, at most $+3$ new movers suffice (`fill` and `gen_in`) | **Lean-checked** | `fill_three_new_movers`, `gen_in_three_new_movers` |
| Worst-case minimum new movers over all $\alpha$ lies in $\{1, 2, 3\}$ | **Lean-checked** (lower bound $+1$ from `new_movers_unavoidable_ge_omega_mul_two`, upper bound $+3$ from `fill_three_new_movers`; exact constant in $\{1, 2, 3\}$ open) | `new_movers_unavoidable_ge_omega_mul_two`, `fill_three_new_movers` |

**Plainly stated caveats / what is weaker than it looks:**
1. **Exact worst-case additive constant in $\{1, 2, 3\}$ is not pinned down:** Our counterexample `counterD` proves a lower bound of $+1$ new mover at every $\alpha \ge \omega \cdot 2$, and `fill_three_new_movers` proves a uniform upper bound of $+3$ new movers for all $\alpha$. Whether $+1$ or $+2$ new movers already suffice in general (note that a 0-mover pattern $D = (2, [])$ with copy $(0, \omega^2)$ is already closed with $e = [0]$, so `closed_one_mover_pl_lt_omega_sq` does not by itself force $+2$ new movers on a $0$-mover pattern) remains open.
2. **`JPat` impossibility scope:** `jpat_new_movers_unavoidable_ge_omega_mul_two` rules out avoiding new movers among closed patterns of the canonical generated form `gen r h Q v N` with `Closed Q` (the exact output class of `gen_in`). It does not quantify over arbitrary `JPat`s not generated by `gen`.
3. **No numerical values below $\varepsilon_0$ requiring `R1Calculator`:** All ordinal bounds in this memo ($\omega$, $\omega \cdot 2$, $\omega^2$) are symbolic/structural and directly checked in Lean's `Ordinal` library.

## Verbatim `#print axioms` Output

Command run via Desktop Commander:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasBothNewMovers.lean && echo "EXIT_OK"
```

Verbatim stdout/stderr:
```text
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.closed_zero_movers_exp_zero' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.closed_one_mover_exp_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.closed_one_mover_pl_lt_omega_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.two_movers_unbounded_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.new_movers_unavoidable_ge_omega_mul_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.fill_no_new_movers_lt_omega_mul_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.fill_three_new_movers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.gen_in_no_new_movers_lt_omega_mul_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.gen_in_three_new_movers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothNewMovers.jpat_new_movers_unavoidable_ge_omega_mul_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT_OK
```
