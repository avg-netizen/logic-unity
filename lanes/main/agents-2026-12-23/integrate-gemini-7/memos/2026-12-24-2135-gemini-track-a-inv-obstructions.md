# Track A `Limit.Exact (root H)`: General `Inv` Obstructions and Refutation of the `W 66` Bridge

- **Date:** 2026-12-24
- **Target:** Row 20 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`Track A: Limit.Exact (root H)`), advancing beyond `LogicUnity.CrossRepo.GeminiTrackAInvAndI2`
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2135-gemini-track-a-inv-obstructions.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvObstructions.lean` (`LogicUnity.CrossRepo.GeminiTrackAInvObstructions`)
- **Compilation:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvObstructions.lean` exited with `0` (zero warnings, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

---

## Executive Summary & Honest Limitations

This note resolves the explicit open question left in `GeminiTrackAInvAndI2` (Claim 7: whether `term (initial H) (root H) (W 66) ∈ Inv (root H) 0`) **in the negative**, and establishes two general algebraic obstructions to membership in `Inv (root H) i` for all `i : ℕ`.

**Plain statement of scope and limitations:**
- **Row 20 (`Limit.Exact (root H)`) remains open**, as do the first open pairs `(0, 7)` and `(0, 11)` at `i = 0`.
- All Lean results are **conditional on `H : Leveled`** (totality of Laver's function $F$, i.e. the standing hypothesis of `AppDyadicCritical` / `GeminiTrackALimitExact2` / `GeminiTrackAInvAndI2`).
- Refuting `W 66 ∈ Inv (root H) 0` (along with every other numeral `W r` in `1..128` mapping `3 ↦ 7`) closes the `W 66` transfer route to `(0, 7)` and proves that agreement in every finite Laver table $A_N$ for $N \le \kappa_4$ does **not** imply membership in `Inv (root H) 0`. It does **not** decide whether `Care (root H) 7 0` holds or whether `Inv (root H) 0 = RangeU (root H) 0`.

---

## Graded Claims

| # | Claim | Grade | Lean Theorem(s) |
|---|-------|-------|-----------------|
| 1 | **Critical-point `sig` obstruction**: For every `i : ℕ` and `a : LTerm`, if `term H a ∈ Inv (root H) i`, then `¬ Care (root H) (sig H a) i`. | **Lean-checked** | `not_care_sig_of_mem_inv` |
| 2 | **General product-with-`Inv` obstruction & period-$2^{k+1}$ lift**: If `term H w ∈ Inv (root H) i`, `sig H f = k`, `Care (root H) k i`, `action H w p = k` for some `p < k`, and `evalL (k + 1) a = evalL (k + 1) (.dot f w)`, then `term H a ∉ Inv (root H) i`. | **Lean-checked** | `not_mem_inv_of_eval_eq_app_crit`, `not_mem_inv_of_eval_eq_dyadic_app` |
| 3 | **Refutation of Claim 7 (`W 66` bridge)**: Every `a : LTerm` with `evalL 7 a = 66` satisfies `term H a ∉ Inv (root H) 0`. In particular, `term H (W 66) ∉ Inv (root H) 0`. | **Lean-checked** | `not_mem_inv_0_of_eval7_eq_66`, `W66_not_mem_inv_0` |
| 4 | **Elimination of all four `3 ↦ 7` numerals in `1..128` for `i = 0`**: Every `a` with `evalL 6 a = 44` lies outside `Inv (root H) 0` (killing `W 44` and `W 108`); `W 60` and `W 92` are killed by `Care`-preservation at `m = 2`; `W 32, W 64, W 96` are killed by the `sig` obstruction. | **Lean-checked** | `not_mem_inv_0_of_eval6_eq_44`, `W44_not_mem_inv_0`, `W108_not_mem_inv_0`, `W60_not_mem_inv_0`, `W92_not_mem_inv_0`, `W32_not_mem_inv_0`, `W64_not_mem_inv_0`, `W96_not_mem_inv_0` |
| 5 | **Reverse-obstruction for `W 114, W 126, W 128`**: If any of `W 114`, `W 126`, or `W 128` lies in `Inv (root H) 0`, then `¬ Care (root H) 7 0` and `¬ ExactAt (root H) 0 7` (refuting `Limit.Exact (root H)`). | **Lean-checked** | `not_care_7_0_of_W114_mem_inv`, `not_exactAt_0_7_of_W114_mem_inv`, `not_care_7_0_of_W126_mem_inv`, `not_exactAt_0_7_of_W126_mem_inv`, `not_care_7_0_of_W128_mem_inv`, `not_exactAt_0_7_of_W128_mem_inv` |
| 6 | **Concrete mod-$2^{k+1}$ product obstructions for `i = 1` and `i = 2`**: For `i = 1`, `evalL 6 a ∈ {35, 44, 47} → term H a ∉ Inv (root H) 1`. For `i = 2`, `evalL 7 a = 79` or `evalL 8 a = 143 → term H a ∉ Inv (root H) 2`. | **Lean-checked** | `not_mem_inv_1_of_eval6_eq_35`, `not_mem_inv_1_of_eval6_eq_44`, `not_mem_inv_1_of_eval6_eq_47`, `not_mem_inv_2_of_eval7_eq_79`, `not_mem_inv_2_of_eval8_eq_143` |
| 7 | **Census of mod-16-passing numerals `W r` (`1 ≤ r ≤ 128`) for `i = 0`**: Of the 32 numerals with `r mod 16 ∈ {2, 12, 14, 16}`, 18 are killed in $A_8$ by `sig`, `Care`-preservation, or the mod-64/128 product obstructions (`44`, `66`), 3 more (`34, 112, 124`) are killed in $A_9$ by mapping a `Care 0` point (`3` or `5`) to `8 ∉ Care 0`, 3 (`114, 126, 128`) are reverse-obstructions implying `¬ExactAt 0 7`, 3 (`2, 12, 14`) lie in `RangeU (root H) 0`, and 5 (`46, 76, 78, 98, 110`) survive $A_{10}$ tests. | **Hand proof** (Python-checked in $A_8, A_{10}$; the $A_8$ eliminations for `32, 44, 60, 64, 66, 92, 96, 108` and reverse-obstructions for `114, 126, 128` are Lean-checked above) | — |

---

## Proof Overview

### 1. Critical-Point `sig` Obstruction (`not_care_sig_of_mem_inv`)
If `term H a ∈ Inv (root H) i`, then `term H (.dot (uL i) a) = term H (.dot (uL (i + 1)) a)`, so both terms induce the same `action H` and hence the same critical point `sig H`. By `AppDyadicCritical.sig_app`,
$$\operatorname{step}_i(\operatorname{sig} a) = \operatorname{sig}(u_i \cdot a) = \operatorname{sig}(u_{i+1} \cdot a) = \operatorname{step}_{i+1}(\operatorname{sig} a),$$
contradicting `Care (root H) (sig H a) i`.

### 2. Product-with-`Inv` Obstruction & Period-$2^{k+1}$ Lift (`not_mem_inv_of_eval_eq_app_crit`)
Suppose `w ∈ Inv (root H) i`, `sig H f = k`, `Care (root H) k i` (so $s_0 := \operatorname{step}_i(k) \neq \operatorname{step}_{i+1}(k) =: s_1$), and `action H w p = k` for some $p < k$. Set $M := \min(s_0, s_1)$ and $N := M + 1$.

1. **Period-$2^{k+1}$ lift at level $N$**: Since $k \le s_0, s_1$, we have $k + 1 \le N$. Strict monotonicity of `step` gives $\operatorname{action}(u_i, k + 1) \ge s_0 + 1 \ge N$ and $\operatorname{action}(u_{i+1}, k + 1) \ge s_1 + 1 \ge N$. Therefore, in $A_N$, both `uL i` and `uL (i + 1)` have period dividing $2^{k+1}$ (`evalN_dot_eq_of_eval_eq`). Hence for **every** `a : LTerm` with `evalL (k + 1) a = evalL (k + 1) (.dot f w)`:
   $$\operatorname{evalL}_N(u_i \cdot a) = \operatorname{evalL}_N(u_i \cdot (f \cdot w)) \quad \text{and} \quad \operatorname{evalL}_N(u_{i+1} \cdot a) = \operatorname{evalL}_N(u_{i+1} \cdot (f \cdot w)).$$
   If `term H a ∈ Inv (root H) i`, then $\operatorname{actN}_N(u_i \cdot (f \cdot w), m) = \operatorname{actN}_N(u_{i+1} \cdot (f \cdot w), m)$ for all $m$.

2. **Exact separation at $m = \operatorname{step}_j(p)$** (where $j \in \{i, i+1\}$ achieves $M = \operatorname{step}_j(k) < \operatorname{step}_r(k)$ for the other index $r$):
   - On the $j$-side: since $p < k = \operatorname{sig} f$, $f$ fixes $p$, so $(f \cdot w)(p) = f(w(p)) = f(k) \ge k + 1$ by `action_fix` and `action_moves`. Applying `act_app` for $u_j$ gives
     $$\operatorname{action}(u_j \cdot (f \cdot w), \operatorname{step}_j(p)) = \operatorname{step}_j((f \cdot w)(p)) \ge \operatorname{step}_j(k + 1) \ge M + 1 = N.$$
   - On the $r$-side: by left-distributivity and $w \in \operatorname{Inv}_i$, $u_r \cdot (f \cdot w) = (u_r \cdot f) \cdot (u_j \cdot w)$. Since $\operatorname{sig}(u_r \cdot f) = \operatorname{step}_r(k) > M > \operatorname{step}_j(p) = m$, the embedding $u_r \cdot f$ fixes both $m$ and $M$. Applying `act_app` twice yields
     $$\operatorname{action}(u_r \cdot (f \cdot w), m) = (u_r \cdot f)((u_j \cdot w)(m)) = (u_r \cdot f)(\operatorname{step}_j(w(p))) = (u_r \cdot f)(M) = M < N.$$
   - Taking $\min(N, -)$ on both sides gives $N = M$, contradicting $N = M + 1$.

Note that for `W 66` ($i = 0, k = 6, w = u_1, p = 3$), this separation occurs at level $N = \min(\operatorname{step}_0(6), \operatorname{step}_1(6)) + 1 > \kappa_4$, which explains why `W 66` could agree in every finite table $A_N$ for $N \le \kappa_4$ (`evalN_u0_eq_u1_W66_of_le_kappa4`) while still failing to lie in `Inv (root H) 0`.

---

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_sig_of_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_of_eval_eq_app_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_of_eval_eq_dyadic_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_0_of_eval7_eq_66' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W66_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_0_of_eval6_eq_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W44_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W108_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W60_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W92_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W32_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W64_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W96_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_7_0_of_W114_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_exactAt_0_7_of_W114_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_7_0_of_W126_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_exactAt_0_7_of_W126_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_7_0_of_W128_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_exactAt_0_7_of_W128_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_1_of_eval6_eq_35' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_1_of_eval6_eq_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_1_of_eval6_eq_47' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_2_of_eval7_eq_79' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_2_of_eval8_eq_143' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
