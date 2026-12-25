# Track A (`Limit.Exact (root H)`): Finite-Table Separation Above $\kappa_4$, `dyadic`-`Care` Obstructions, Sharp `(0, 7)` Dichotomy, and `RangeU 3` Exhaustion

- **Date**: 2026-12-24 21:55 CST
- **Target**: Sub-item of Row 20 (`Limit.Exact (root H)`, `lanes/main/BLOCKED-OPUS56.md`)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2136-gemini-track-a-inv-obstructions.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvSeparation.lean` (`LogicUnity.CrossRepo.GeminiTrackAInvSeparation`)
- **Build check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvSeparation.lean` → **EXIT 0**, zero warnings, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`.

> **Honest Scope & Conditional Nature**: Every theorem in this memo and Lean module is **conditional on `H : Leveled`** (total $F$, i.e. the standing Track A assumption). This work **does not** settle the open pair `(0, 7)` or full `Limit.Exact (root H)`. Instead, it refutes the converse of the finite-table period-16 `Inv` collapse from `GeminiTrackAInvAndI2`, proves strict finite-table separation above $\kappa_4$ for explicit elements across all three levels $i \in \{0, 1, 2\}$, establishes the general `dyadic`-`Care` obstruction and the sharp `(0, 7)` mutual-exclusion dichotomy, and completes the `[0, \kappa_4)` exhaustion of `RangeU (root H) i` through $i = 3$.

---

## 1. Summary of Results & Epistemic Grades

| Result | Grade | Module / Theorem |
| :--- | :--- | :--- |
| `Observes (u_i · a) (u_{i+1} · a) → term H a ∈ Inv (root H) i` | **Lean-checked** | `term_mem_inv_of_observes` |
| Finite-table agreement on $N \le \kappa_4$ + `a ∉ Inv i` $\implies \exists N > \kappa_4$, `evalL N (u_i · a) ≠ evalL N (u_{i+1} · a)` | **Lean-checked** | `exists_gt_kappa4_evalL_ne_of_not_mem_inv` |
| General `dyadic`-`Care` obstruction: `∀ i k, Care (root H) k i → term H (dyadic k) ∉ Inv (root H) i` | **Lean-checked** | `not_mem_inv_dyadic_of_care` |
| Entire band `4 ≤ k < κ₄` excluded from `Inv (root H) 3` for `dyadic k`, plus 13 concrete `dyadic k ∉ Inv i` ($i \in \{0,1,2\}$) | **Lean-checked** | `dyadic_not_mem_inv_3_of_band`, `dyadic_*_not_mem_inv_*` |
| **`dyadic 4 ∉ Inv (root H) i` for ALL $i \in \{0, 1, 2\}$**, even though `¬ Care 4 i` and `u_i · dyadic 4 = u_{i+1} · dyadic 4` in every $A_N$ ($N \le \kappa_4$) | **Lean-checked** | `dyadic_4_not_mem_inv_{0,1,2}` |
| **`dyadic 4` separates $u_i$ from $u_{i+1}$ strictly above $\kappa_4$** for all $i \in \{0, 1, 2\}$ | **Lean-checked** | `dyadic_4_separates_above_kappa4` |
| Refutation of converse of period-16 collapse in **every** non-zero residue class of `RangeU_4(i)` for $i \in \{0, 1, 2\}$ (`W 18, W 28, W 30`; `W 19, W 28, W 31`; `W 61, W 62, W 31`) + strict separation above $\kappa_4$ | **Lean-checked** | `W*_not_mem_inv_*`, `W{18,19,31}_separates_above_kappa4` |
| Positive `(0, 7)` bridge #2: `W 108 ∈ Inv 0 → Care 7 0 ∧ ExactAt 0 7` | **Lean-checked** | `care_7_0_of_W108_mem_inv`, `exactAt_0_7_of_W108_mem_inv` |
| Negative `(0, 7)` bridges: `W 126 ∈ Inv 0 → ¬ Care 7 0 ∧ ¬ ExactAt 0 7 ∧ ¬ Limit.Exact (root H)`, and same for `dyadic 7` | **Lean-checked** | `not_{care_7_0,exactAt_0_7,exact}_of_{W126,dyadic7}_mem_inv` |
| Unconditional mutual exclusion: `¬ (W 66 ∈ Inv 0 ∧ W 126 ∈ Inv 0)`, and all 3 other positive/negative pairs | **Lean-checked** | `not_both_{W66,W108}_{W126,dyadic7}_mem_inv_0` |
| Exhaustion of `RangeU (root H) 3` on $[0, \kappa_4)$: no $f \in \mathrm{RangeU}(\mathrm{root}\ H, 3)$ has a non-trivial image in $(3, \kappa_4)$ | **Lean-checked** | `rangeU_3_boundedBelow_3`, `no_rangeU_3_transfer_above_3` |
| Full $A_8$ Care + right-application census of mod-16 candidates ($r \in [1, 255]$): $23/63$ eliminated for $i=0$, $31/63$ for $i=1$, $35/63$ for $i=2$; in $A_9$, `W 124` maps $3 \mapsto 8$ and `W 114 · u_1 ≡ 124 (mod 512)`, eliminating `W 114` and `W 124` from `Inv 0` | **Hand / computational check** (Python over $A_8, A_9$) | Not formalized in `GeminiTrackAInvSeparation.lean` (kept lightweight without `A_9` kernel table) |

---

## 2. Key Mathematical Mechanisms

### 2.1 Why Finite-Table Period-16 Collapse Does Not Imply `Inv` Membership
`GeminiTrackAInvAndI2` showed that for $i \in \{0, 1, 2\}$, membership `term H a ∈ Inv (root H) i` implies `evalL 4 a ∈ RangeU_4(i)`, which in turn forces
$$\forall N \le \kappa_4,\quad \mathrm{evalL}\ N\ (u_i \cdot a) = \mathrm{evalL}\ N\ (u_{i+1} \cdot a).$$
Using `Care`-preservation (`care_of_mem_inv`) and closure of `Inv i` under application (`app_mem_inv`), we refute the converse in every residue class of `RangeU_4(i)`:
- **Direct `Care`-mismatch witnesses** in $A_8$:
  - $i = 0$: `W 18` ($\equiv 2 \pmod{16}$, $2 \mapsto 5$), `W 28` ($\equiv 12$, $2 \mapsto 5$), `W 30` ($\equiv 14$, $1 \mapsto 5$).
  - $i = 1$: `W 19` ($\equiv 3 \pmod{16}$, $2 \mapsto 5$), `W 28` ($\equiv 12$, $2 \mapsto 5$), `W 31` ($\equiv 15$, $0 \mapsto 5$).
  - $i = 2$: `W 61` ($\equiv 13 \pmod{16}$, $1 \mapsto 6$), `W 62` ($\equiv 14$, $1 \mapsto 6$), `W 31` ($\equiv 15$, $1 \mapsto 6$).
- **Right-application obstruction for `dyadic 4`** (`evalL 4 = 16`, where `¬ Care 4 i` holds for all $i \in \{0, 1, 2\}$):
  - $i = 0$: `dyadic 4 · u_1` has `evalL 8 = 18` ($2 \mapsto 5$).
  - $i = 1$: `dyadic 4 · (u_1 · j)` has `evalL 8 = 19` ($2 \mapsto 5$).
  - $i = 2$: `dyadic 4 · (u_2 · W 3)` has `evalL 8 = 31` ($1 \mapsto 6$).
- **Strict separation above $\kappa_4$**: Since `termSetoid` is defined by `Observes` (agreement in all $A_N$), any `a` satisfying `∀ N ≤ κ₄, evalL N (u_i · a) = evalL N (u_{i+1} · a)` with `term H a ∉ Inv (root H) i` **must** satisfy `evalL N (u_i · a) ≠ evalL N (u_{i+1} · a)` for some $N > \kappa_4$.

### 2.2 General `dyadic`-`Care` Obstruction
If `term H (dyadic k) ∈ Inv (root H) i`, then `term H (u_i · dyadic k) = term H (u_{i+1} · dyadic k)`. Since `action_fix` and `action_moves` characterize `sig H t` as the unique critical point of `action H t`, equal realizations have equal `sig` (`sig_eq_of_term_eq`). Thus `step i k = sig (u_i · dyadic k) = sig (u_{i+1} · dyadic k) = step (i + 1) k`, contradicting `Care k i`.

### 2.3 Sharp `(0, 7)` Dichotomy
In $A_8$, `W 66` and `W 108` both map $3 \mapsto 7$ (`Care 3 0`), so membership of either in `Inv (root H) 0` implies `Care 7 0 ∧ ExactAt 0 7`. Conversely, `W 126` maps $1 \mapsto 7$ (`¬ Care 1 0`) and `dyadic 7` has `sig = 7`, so membership of either in `Inv (root H) 0` implies `¬ Care 7 0`, `¬ ExactAt 0 7`, and **`¬ Limit.Exact (root H)`**. Hence no positive bridge and negative bridge can coexist in `Inv (root H) 0`, even though all four satisfy `evalL N (u_0 · a) = evalL N (u_1 · a)` for all $N \le \kappa_4$.

### 2.4 Conceptual Exhaustion of `RangeU (root H) 3` on $[0, \kappa_4)$
Unlike $i \in \{0, 1, 2\}$, the `i = 3` barrier needs no case split over $A_4$: for any `a : LTerm`, either `action H a 3 < 4` (which by strict monotonicity and `action_moves` forces `sig H a ≥ 4`, hence `sig H (u_3 · a) ≥ u_3(4) = κ₄`, so `u_3 · a` fixes all $m < \kappa_4$) or `action H a 3 ≥ 4` (which forces `act (u_3 · a) 3 = u_3(action H a 3) ≥ κ₄`, so any $m$ with `act (u_3 · a) m < κ₄` satisfies $m < 3$ and `act (u_3 · a) m = action H a m ≤ 3`). Lifting across Laver-list compositions gives `rangeU_3_boundedBelow_3`.

---

## 3. Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.term_mem_inv_of_observes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.exists_gt_kappa4_evalL_ne_of_not_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.sig_eq_of_term_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_mem_inv_dyadic_of_care' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_not_mem_inv_3_of_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_not_mem_inv_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_not_mem_inv_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_separates_above_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W18_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W28_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W30_not_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W19_not_mem_inv_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W28_not_mem_inv_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W31_not_mem_inv_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W61_not_mem_inv_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W62_not_mem_inv_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W31_not_mem_inv_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W18_separates_above_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W19_separates_above_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W31_separates_above_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.care_7_0_of_W108_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.exactAt_0_7_of_W108_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_care_7_0_of_W126_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exactAt_0_7_of_W126_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exact_of_W126_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_care_7_0_of_dyadic7_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exactAt_0_7_of_dyadic7_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exact_of_dyadic7_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W66_W126_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W66_dyadic7_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W108_W126_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W108_dyadic7_mem_inv_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.rangeU_3_boundedBelow_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvSeparation.no_rangeU_3_transfer_above_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
