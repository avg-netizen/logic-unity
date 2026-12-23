# Track A (Item #20): Structural Equivalences and Finite-Table Barrier for `Limit.Exact (root H)`

- **Date:** 2026-12-23
- **Target:** `BLOCKED-OPUS56.md` item #20 — Track A: `Limit.Exact (D := initial H) (root H)` (every critical name over `ℕ` is a critical point; equivalently `∀ i n, step (root H) i n = step (root H) (i + 1) n → ∃ m ≤ n, step (root H) i m = n`).
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1452-gemini-track-a-limit-exact.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiTrackALimitExact.lean` (`LogicUnity.CrossRepo.GeminiTrackALimitExact`)
- **Status:** Partial resolution — **`Limit.Exact (root H)` itself remains open** (neither proved nor refuted). We deliver Lean-checked smaller equivalent statements, algebraic closure laws, concrete verification for `n ≤ 6` and `step 0 3`, and a Lean-checked **finite-table barrier** proving that no finite Laver table below level $\kappa_4$ can witness a counterexample.

---

## Plain-Language Scope & Honesty Note

This memo does **not** decide `Limit.Exact (root H)`. Its contribution is narrower:
1. It reduces `Limit.Exact z` (for any `EmbeddingAlgebra ℕ`) to a strictly smaller condition on **`step`-primitive** indices only (`exact_iff_primitive_care`, `exact_iff_primitive_full_supp`), and under $I3$ reduces `Limit.Exact (root L)` to **one-step** preimage closure of `Set.range γ` under `U i` (`exact_iff_one_step_preimage`).
2. It proves from `Leveled` alone that every finite-table counterexample search below level $\kappa_4$ is mathematically doomed (`exactAt_root_of_step_lt_kappa_4`): any counterexample `(i, n)` must satisfy $\kappa_4 \le \mathrm{step}\; i\; n$, $n \ge 7$, and $n \neq \mathrm{step}\; 0\; 3$. Because $\kappa_4$ is already beyond Dougherty's $A_9$-level threshold, direct finite-table enumeration cannot refute `Limit.Exact (root H)`.
3. For the first open index `n = 7`, `Care (root H) 7 1` holds via `care_uWord_app` combined with the $A_8$ computation `act (u_1 · (u_1 · j)) 3 = 7` (the lower bound `7 ≤ act (u_1 · (u_1 · j)) 3` and `Care (act (u_1 · (u_1 · j)) 3) 1` are Lean-checked from $A_7$; the upper bound `≤ 7` from $A_8$ and `step 0 3 = 8` from $A_9$ are hand/Python checks, not Lean-checked, because `decide +kernel` on `rows256` exceeded available RAM). The first genuinely open test pairs are `(i, n) = (0, 7)` and `(2, 7)`.

---

## Graded Summary of Claims

### 1. General Algebraic Criteria & Closure Laws (any `D : EmbeddingAlgebra ℕ`, `z : D.A`)

Let:
- `ExactAt z i n := ¬Care z n i → n ∈ Set.range (step z i)`
- `Good z n := ∀ i, ExactAt z i n`
- `Primitive z n := ∀ j m, m < n → step z j m ≠ n`

1. **`step_gt_of_kappa_le` / `preimage_lt_of_kappa_le` / `preimage_band`** — **Lean-checked**.
   If $\kappa_i \le n$, then $n < \mathrm{step}\; i\; n$; hence any preimage $m$ with $\mathrm{step}\; i\; m = n$ satisfies $m < n$. Moreover, if $i \le k$ and $\kappa_{k+1} \le n < \kappa_{k+2}$, then $\kappa_k \le m < \kappa_{k+1}$.
2. **`exactAt_of_lt_kappa_succ` / `good_of_lt_kappa_one`** — **Lean-checked**.
   `ExactAt z i n` holds unconditionally whenever $n < \kappa_{i+1}$.
3. **`good_step` and `good_kappa`** — **Lean-checked**.
   `Good z` contains every $\kappa_k$ and is closed under every `step z j` (proved via `care_skip` and `diamond` across $i < j$, $i = j$, $i > j$).
4. **Primitive Care Criterion (`exact_iff_primitive_care`)** — **Lean-checked**.
   $$\mathrm{Exact}\; z \iff \forall n,\; \mathrm{Primitive}\; z\; n \to \forall i,\; \kappa_i \le n \to \mathrm{Care}\; z\; n\; i.$$
5. **Full-Support Criterion (`exact_iff_primitive_full_supp`)** — **Lean-checked**.
   $$\mathrm{Exact}\; z \iff \forall k\, n,\; \kappa_k \le n < \kappa_{k+1} \to \mathrm{Primitive}\; z\; n \to \mathrm{supp}(\mathrm{anchor}\; z\; n) = \mathrm{Finset.range}(k + 1).$$
   In words: `Limit.Exact` holds iff every `step`-primitive $n$ in band $[\kappa_k, \kappa_{k+1})$ has full anchor support $\{0, 1, \dots, k\}$.
6. **Left-Application Invariance (`care_uWord_app`, `exactAt_uWord_app`)** — **Lean-checked**.
   For every $i \in \mathbb{N}$, $c \in D.A$, and $m \in \mathbb{N}$:
   $$\mathrm{Care}\; z\; (D.\mathrm{act}\; (u_i \cdot c)\; m)\; i \iff \mathrm{Care}\; z\; m\; i.$$
   Proof: by `D.act_app`, `D.ld`, and `Products.Abstract.jj z le_rfl`,
   $$\mathrm{step}\; i\; ((u_i \cdot c)(m)) = (u_{i+1} \cdot (u_i \cdot c))(\mathrm{step}\; i\; m), \qquad \mathrm{step}\; (i+1)\; ((u_i \cdot c)(m)) = (u_{i+1} \cdot (u_i \cdot c))(\mathrm{step}\; (i+1)\; m),$$
   and `D.act_strictMono` is injective. Consequently `ExactAt z i m → ExactAt z i ((u_i · c)(m))`.

### 2. Concrete Verification & Finite-Table Barrier for `root H` (from `Leveled` alone)

Using `Proofs.III25.PrefixChecker` on the kernel-checked table `rows128` ($A_7$, $N = 128$) and `AppDyadicCritical.eval_dvd`:

7. **Exact small values** — **Lean-checked**:
   - `kappa_root_0` through `kappa_root_3`: $\kappa_0 = 0,\; \kappa_1 = 1,\; \kappa_2 = 2,\; \kappa_3 = 4$, and `kappa_root_4_gt_7`: $7 < \kappa_4$.
   - `step_root_0_0 = 1`, `step_root_0_1 = 2`, `step_root_0_2 = 4`, `step_root_2_3 = 5`, `step_root_1_3 = 6`, `step_root_0_3_ge_7`: $7 \le \mathrm{step}\; 0\; 3$.
   - `care_root_3_0`, `care_root_3_1`: $3$ cares about coordinates $0$ and $1$.
   - `good_root_0` through `good_root_6` and `good_root_step_0_3`: `Good (root H)` holds for $0, 1, 2, 3, 4, 5, 6$ and $\mathrm{step}\; 0\; 3$.
   - `act_u1_u1j_3_ge_7` and `care_root_u1_u1j_3_1`: $7 \le (u_1 \cdot (u_1 \cdot j))(3)$ and $\mathrm{Care}\; ((u_1 \cdot (u_1 \cdot j))(3))\; 1$.
8. **Finite-Table Barrier (`exactAt_root_of_step_lt_kappa_4`)** — **Lean-checked**.
   $$\forall i\, n,\quad \mathrm{step}\; (\mathrm{root}\; H)\; i\; n < \kappa_4 \implies \mathrm{ExactAt}\; (\mathrm{root}\; H)\; i\; n.$$
   Proof: if $n < 4$, then $n \in \{0, 1, 2, 3\}$ is `Good`; if $n \ge 4 = \kappa_3$ and $i \le 3$, then $\mathrm{step}\; i\; n \ge \mathrm{step}\; i\; \kappa_3 = \kappa_4$, contradicting the hypothesis; if $n \ge 4$ and $i \ge 4$, then $n \le \mathrm{step}\; i\; n < \kappa_4 \le \kappa_{i+1}$, so `exactAt_of_lt_kappa_succ` applies.
9. **Counterexample Lower Bound (`counterexample_lower_bound`)** — **Lean-checked**.
   Any failure `¬ExactAt (root H) i n` satisfies:
   $$\kappa_4 \le \mathrm{step}\; (\mathrm{root}\; H)\; i\; n \;\wedge\; 7 \le n \;\wedge\; n \neq \mathrm{step}\; (\mathrm{root}\; H)\; 0\; 3 \;\wedge\; (n = 7 \to i < 3).$$
10. **Exact values at $A_8$ and $A_9$** — **hand proof / Python check (not Lean-checked)**:
    - In $A_8$ ($N = 256$): $u_1 \cdot (u_1 \cdot j) = 15$ and $15 \star 8 = 128 \neq 256$, so $(u_1 \cdot (u_1 \cdot j))(3) = 7$. Together with `care_root_u1_u1j_3_1`, this gives `Care (root H) 7 1` and eliminates `(i, n) = (1, 7)`.
    - In $A_8$ and $A_9$ ($N = 512$): $1 \star 8 = 256$ in both $A_8$ and $A_9$, so $\mathrm{step}\; 0\; 3 = 8$ (hence `Good (root H) 8`).
    - Thus the first two open test pairs for `Limit.Exact (root H)` are `(0, 7)` and `(2, 7)` — i.e., whether $\mathrm{step}\; 0\; 7 \neq \mathrm{step}\; 1\; 7$ and $\mathrm{step}\; 2\; 7 \neq \mathrm{step}\; 3\; 7$.

### 3. One-Step $I3$ Equivalence

11. **`exact_iff_one_step_preimage`** — **Lean-checked**.
    Under `z : (universeAlgebra ho).A` and `L : Leveled`, using `Pieces.exact_iff` and `Demands.saturated_least`:
    $$\mathrm{Limit.Exact}\; (\mathrm{root}\; L) \iff \forall (i : \mathbb{N})\; (a : \mathrm{Set.Iio}\; o),\; U_i(a) \in \mathrm{Set.range}\; \gamma \to a \in \mathrm{Set.range}\; \gamma.$$
    This strips the word-quantifier `w : List ℕ` from `Saturated z a` down to a single elementary-embedding step $U_i$.

---

## Open Questions & Suggested Next Attacks

- **Conjecture / Open Question:** Does `Limit.Exact (root H)` hold, or is there a `step`-primitive $n \ge 7$ (starting with $n = 7$, $i \in \{0, 2\}$) with $\mathrm{step}\; i\; n = \mathrm{step}\; (i+1)\; n$?
- **Why `care_uWord_app` does not immediately settle `(0, 7)` or `(2, 7)`:** `7 = (u_1 · (u_1 · j))(3)` has outer left factor `u_1`, which matches `i = 1` in `care_uWord_app` but not `i = 0` or `i = 2`. To apply `care_uWord_app` at `i = 0` or `i = 2`, one would need either a representation of `7` with outer factor `u_0 · c` (respectively `u_2 · c`) acting on a `Care · 0` (respectively `Care · 2`) witness, or an independent Laver-table / $I3$ reflection argument showing that for every $a < o$ with $U_i(a) = \gamma_k$, $a$ itself must be a critical point of some term in the elementary embedding algebra generated by $j$.

---

## Verification & `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiTrackALimitExact.lean
```
Exit code: `0` (zero errors, zero warnings, zero `sorry`, zero `native_decide`).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiTrackALimitExact.step_gt_of_kappa_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.good_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.good_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.exact_iff_primitive_care' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.exact_iff_primitive_full_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.care_uWord_app' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.exactAt_uWord_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.care_root_u1_u1j_3_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.exactAt_root_of_step_lt_kappa_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.counterexample_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackALimitExact.exact_iff_one_step_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
