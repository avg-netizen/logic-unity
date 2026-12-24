## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Resolution of Item #21 (`movers-sums`, Stage 3, One Measure): Occurrence and Minimal Copies of `MainMeasBoth.JPat` along ω

**Date:** 2026-12-23  
**Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1953-gemini-stage3-movers-sums.md`  
**Target:** Item #21 of `lanes/main/BLOCKED-OPUS56.md` — open question #1 of `lanes/main/agents-2026-12-23/movers-sums/NOTE.md`: for arbitrary patterns `MainMeasBoth.JPat` (order, sums, closed, `1`, indecomposable, `imul j`, and moving maps), determine whether occurrence along `ω` is decidable and whether a computable program lists the minimal copies along `ω`.  
**Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasBothOmega.lean` (`LogicUnity.CrossRepo.GeminiMeasBothOmega`), compiled cleanly against the repo with `/srv/vault/projects/gemini-mcp/bin/lean -j2`.

---

## 1. Headline Resolution (Graded Summary)

| Claim | Grade | Details |
|---|---|---|
| **Exact many-one reduction from positive-integer Diophantine systems (`DiophSys.HasPosSol`) to `JPat` occurrence along `ℕ`** | **Lean-checked** (`compile`, `compile_iff_nat`) | Explicit computable `compile : DiophSys → Σ n, JPat n` using only `<`, `+`, `Closed`, `1`, `Ind`, and positive mover facts (no `Fx.mul` and no negative mover facts: `compilePat_no_mul_no_neg_mov`). |
| **Same exact reduction along `Set.Iio α` for every infinite ordinal `α ≥ ω`** | **Lean-checked** (`jcop_nat_to_ord`, `compile_iff_ord`) | Any `JPat` occurring along `ℕ` lifts to every `Set.Iio α` (`ω ≤ α`); soundness holds over every `[LinearOrder I] [WellFoundedLT I]`. |
| **Finiteness of minimal copies along every well-founded linear order `I` (in particular `ω`)** | **Lean-checked** (`minimal_copies_finite`, `occurs_iff_exists_minimal`) | Every `JPat n` has finitely many minimal copies along `I`, and every copy lies above a minimal copy (Dickson's lemma via `WellFoundedLT ((plus r h).Iter I)`). |
| **Fixed-tuple decidability along `ω` ($\Sigma^0_1$ upper bound)** | **Lean-checked** (`exists_mover_iff_fin`, `jcopTupleDecidable`) | For any fixed tuple of names `v : Fin n → Tm ℕ`, `JCop r h P (pt ∘ v)` is decidable via a bounded-shift cap `σ' i = if σ i < B then σ i else B + i` on `Fin B → Fin (2 * B)`. |
| **Deciding `JPat` occurrence along `ω`, listing minimal copies along `ω`, or computably bounding a candidate search space all decide `DiophSys.HasPosSol`** | **Lean-checked** (`decidable_occ_implies_h10`, `min_list_implies_h10`, `candidate_space_implies_h10`) | Direct consequences of `compile_iff_nat`, `occurs_iff_exists_minimal`, and `jcopTupleDecidable`. |
| **Occurrence of arbitrary `JPat` along `ω` (and along any `α ≥ ω`) is undecidable ($\Sigma^0_1$-complete along `ω`); no computable program lists the minimal copies along `ω`, and no computable bound exists on minimal-copy size/height** | **Hand proof** (from Lean-checked reductions + external MRDP theorem) | Combines the Lean-checked reductions above with Matiyasevich's / MRDP theorem (undecidability of positive-integer Diophantine systems `v i = 1`, `v i + v j = v k`, `v i * v j = v k`). MRDP itself is a standard external theorem not formalized in this file. |

**Plain statement of scope / strength:** The Lean file proves *unconditionally* that `JPat` occurrence along `ω` (and minimal-copy listing, and any computable candidate-space bound) is at least as hard as Hilbert's 10th Problem over $\mathbb{N}^+$, and that fixed-tuple checking is decidable (so occurrence along `ω` is recursively enumerable / $\Sigma^0_1$). The final step "therefore undecidable" invokes the external MRDP theorem. Notice also that the reduction uses **no `imul j` (`Fx.mul`) facts and no negative mover facts**, so undecidability already holds for the minimal common extension of `MainMeasPat` (order + sums + `Closed` + `1` + `Ind`) with positive moving maps.

---

## 2. Construction and Proof Sketch

### 2.1 Why `MainMeasExp` Thinning Breaks with Movers
In `MainMeasExp` (without movers), `thin_head` / `lower_nat` bounds the lengths of Cantor normal forms in minimal copies as a computable function of `n` and `N`. With moving maps `ext hσ`, a single orbit equation couples the *Cantor normal form length* of a point to the *iteration count* of a shift `σ` between two seeds:
$$b + x = \sigma(x) + a \quad (a < b,\; x < b,\; a,b \text{ seeds}).$$
Because `x < b`, prepending seed `b` to the normal form `L = nrm x` suffers no absorption: `nrm (b + x) = (some s_b, []) :: L` has length `|L| + 1`. Meanwhile `nrm (σ(x) + a)` has length `≤ |L| + 1`, with equality forcing zero absorption (`nrm_eq_self_of_length_eq`), hence the exact list identity
$$(\text{some } s_b, []) :: L \;=\; L.\text{map}(\text{ren }\sigma) \mathbin{+\!\!+} [(\text{some } s_a, [])].$$
By structural induction on `L` (`orbitList_eq_of_eq`) and well-foundedness of `I` (`s_a ≤ σ s_a`), this forces:
1. $k := |L| \ge 1$,
2. $L = \text{orbitList}(\sigma, s_a, k) = [(\text{some } \sigma^{k-1}(s_a), []), \dots, (\text{some } s_a, [])]$,
3. $s_b = \sigma^k(s_a)$, and
4. $s_a < \sigma(s_a)$, so $r \mapsto \sigma^r(s_a)$ is strictly increasing on $\mathbb{N}$.

Any fresh mover $\mu$ sending $x \mapsto x'$ preserves normal-form length (`ext_length_eq`), so movers can copy the integer $k = |L|$ across unrelated orbit gadgets!

### 2.2 Compiling `DiophSys` to `JPat` (`compile`)
Given `S : DiophSys` with `V = S.vars` variables and `E = S.eqs.length` atomic equations (`v i = 1`, `v i + v j = v k`, `v i * v j = v k`), `compilePat S` allocates `compSize S = 1 + 4 * V + 9 * E` points:
- **Seed recognizer `seedFacts p`**: `Closed p = true`, `Ind p = true`, `One p = false` $\iff p = \text{pt}[(\text{some } s, [])]$.
- **Variables**: one base seed `a0` ($s_0$), one shared base mover $\sigma$, and for each $i < V$ an orbit gadget $\text{Orbit}(\sigma, a_0, b_i, X_i)$ encoding $v(i) := |\text{nrm } X_i| \ge 1$ and $b_i = \sigma^{v(i)}(s_0)$.
- **`.one i`**: `Ind (X_i) = true` $\iff v(i) = 1$.
- **`.add i j k`**: $\text{Orbit}(\sigma, b_i, b_k, U)$ in the shared mover $\sigma$ plus a fresh mover $\mu$ with $(X_j, U, \text{true})$. Then $|U| = |X_j| = v(j)$ and $\sigma^{v(k)}(s_0) = s_{b_k} = \sigma^{v(j)}(\sigma^{v(i)}(s_0)) = \sigma^{v(i)+v(j)}(s_0)$, giving $v(i) + v(j) = v(k)$.
- **`.mul i j k`**:
  1. Fresh seed $d$, $\text{Orbit}(\sigma, b_k, d, X_e)$ in shared mover $\sigma$, and fresh mover $\mu$ with $(X_j, X_e, \text{true})$, so $X_e = \text{orbitList}(\sigma, \sigma^{v(k)}(s_0), v(j))$ and $\text{nrm}(X_e + X_k) = \text{orbitList}(\sigma, s_0, v(k) + v(j))$.
  2. Fresh mover $\tau$ with $(X_k, T_k, \text{true})$ and $(Z, Z', \text{true})$, plus $X_e + X_k = W_{\text{mul}} = T_k + X_j$. Length equality forces $\text{nrm } T_k \mathbin{+\!\!+} \text{nrm } X_j = \text{orbitList}(\sigma, \sigma^{v(j)}(s_0), v(k)) \mathbin{+\!\!+} \text{nrm } X_j$; right-cancellation forces $\tau(\sigma^q(s_0)) = \sigma^{q + v(j)}(s_0)$ for all $0 \le q < v(k)$.
  3. $\text{Orbit}(\tau, a_0, b_k, Z)$ plus fresh mover $\nu$ with $(X_i, Z, \text{true})$, so $|Z| = v(i)$ and $\tau^{v(i)}(s_0) = \sigma^{v(k)}(s_0)$. Inducting on $q \le v(i)$ gives $\tau^q(s_0) = \sigma^{q \cdot v(j)}(s_0)$ (and $q < v(i) \implies q \cdot v(j) < v(k)$ via strict monotonicity of $\tau^q(s_0)$), hence $v(i) \cdot v(j) = v(k)$.
- **Completeness along `ℕ` and lifting to `α ≥ ω`**: Over `ℕ`, instantiate $s_0 = 0$, $\sigma(n) = n + 1$, $\mu(n) = n + \text{offset}$, $\tau(n) = n + v(j)$, and $\nu(n) = n \cdot v(j)$ (`StrictMono` since $v(j) \ge 1$). For any ordinal $\alpha \ge \omega$, lift any `StrictMono σ : ℕ → ℕ` to `Set.Iio α` via `liftOrd hα σ` (acting as `σ` on `< ω` and as the identity on `≥ ω`).

### 2.3 Fixed-Tuple Decidability and Minimal Copies
- **Dickson finiteness (`minimal_copies_finite`)**: `RoadCrossRootMainMeasSumOrder` establishes `WellFoundedLT ((plus r h).Iter I)` for every well-founded linear order `I`, so `Fin n → (plus r h).Iter I` is a well-quasi-order under the product order. Hence every `JPat n` has finitely many minimal copies, and every copy lies above a minimal copy.
- **Fixed-tuple decidability (`jcopTupleDecidable`)**: For a fixed tuple `v : Fin n → Tm ℕ`, let `B = 1 + max(supp(nrm v))`. Any `StrictMono σ : ℕ → ℕ` satisfying mover list `l` can be replaced by `σ' i = if σ i < B then σ i else B + i`, which remains `StrictMono` on `ℕ`, maps `[0, B)` into `[0, 2B)`, and preserves all equalities and disequalities against terms with seeds `< B` (`ren_eq_cap`). Thus mover satisfaction reduces to a finite search over `Fin B → Fin (2 * B)` (`exists_mover_iff_fin`).

---

## 3. Implications for the Roadmap (`movers-sums`)

Open question #1 of `movers-sums/NOTE.md` is now settled in the negative for arbitrary `JPat`:
- There is **no** decidable occurrence test and **no** computable minimal-copy listing program for arbitrary `JPat` along `ω` (nor along any infinite ordinal `α ≥ ω`).
- This explains why `RoadCrossRootMainMeasBothPat.lean` could prove `gen_least` for closed generated patterns `gen D v N` (where the term structure over the seed pattern `D` is fixed up front), while no general lowering/thinning theorem exists for arbitrary `JPat`.
- Any future decidable fragment of `JPat` along `ω` must therefore restrict the interaction between addition and movers (for example: fixed-name / `gen D v N` patterns, patterns with bounded normal-form length, or patterns without mover-coupled sum equations).

---

## 4. Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasBothOmega.lean
```
Exit code: `0` (zero errors, zero warnings, zero `sorry`, zero `native_decide`).

```text
'LogicUnity.CrossRepo.GeminiMeasBothOmega.compilePat_no_mul_no_neg_mov' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.compile_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.compile_complete_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.jcop_nat_to_ord' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.compile_iff_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.compile_iff_ord' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.minimal_copies_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.occurs_iff_exists_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.exists_mover_iff_fin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.jcopTupleDecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.decidable_occ_implies_h10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.min_list_implies_h10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasBothOmega.candidate_space_implies_h10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
