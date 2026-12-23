# CROSS-ROOT: Two Different Cuts in One Word and Alternating Rows Between Two Cuts

- **Date:** 2026-12-23
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2351-gemini-cross-root-two-cuts.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootTwoCuts.lean`
- **Lean module:** `LogicUnity.CrossRepo.GeminiCrossRootTwoCuts`
- **Target:** Open queue item in `ROADMAP.md` (CROSS-ROOT: "two different cuts in one word / alternating between two cuts is open") and `lanes/main/agents-2026-12-22/cross-root-same/NOTE.md`.

---

## 1. Executive Summary & Claim Grading

| Claim | Grade | Lean Theorem / Basis |
|---|---|---|
| Exact `Moves` action for a nested two-cut word `fr (n + 2) L b.1.1` (outer cut `c₁` unclosed, `n + 1` closed enclosing starts) followed by any mixed/alternating row sequence `r` touching `c₂` or `c₁` (`0 ∈ r ∨ 1 ∈ r`, `∀ t ∈ r, t ≤ n + 2`) | **Lean-checked** | `Moves.twoCuts` |
| Closed-form computable exponent `twoCutE n r : NONote` (`(twoCutE n r).repr ≠ 0`) with 3-regime classification (post-`1` `0` depth jump vs. pre-`1` `0`s only vs. `1 ∉ r`) | **Lean-checked** | `twoCutE`, `twoCutE_ne`, `Moves.twoCuts` |
| Uniform depth-jump separation for all `n : ℕ`: any `r₂` with a `0` after its first `1` strictly beats every `r₁` without a post-`1` `0`, separated by `twr (n + 1) ω` | **Lean-checked** | `twoCutE_depth_jump`, `rowE_lt_twr`, `twr_le_rowE` |
| Exact `Block` rank lift `fnS k (offset (fnS k) D.rank + β * ω^(twoCutE n r).repr)` and decidable strict order equivalence `NONote.cmp (twoCutE n r₁) (twoCutE n r₂) = .lt` | **Lean-checked** | `twoCuts_rank`, `twoCuts_lt_iff` |
| Concrete phenomena below $\varepsilon_0$: degeneracies (`[0] = [1]`, `[0,0] = [0,1]`), non-commutativity (`[0,1] < [1,0]` at `n = 0, 1`), pre-`1` absorption (`[0,1,0] = [0,0,1,0] = [1,0]`), strict alternation growth (`[0,1,0] < [1,0,1,0]`), and 11-step (`n = 0`) / 10-step (`n = 1`) chains | **Lean-checked** (`decide +kernel`) | `twoCutE_eq_0_1`, `twoCutE_eq_00_01`, `twoCutE_noncomm_n0`, `twoCutE_noncomm_n1`, `twoCutE_absorb_010`, `twoCutE_absorb_0010`, `twoCutE_alt_strict`, `twoCutE_chain_n0`, `twoCutE_chain_n1` |
| Closed outer cut `c₁` (`none ∈ (L (n + 1)).2`) reduces to the already-proved single-cut `fr (n + 2)` theorem (`RoadCrossRootSameExp` / `RoadCrossRootSameRank`) | **Hand observation** | Direct match with `RoadCrossRootSameExp`'s `∀ i < n + 2, none ∈ (L i).2` hypothesis |

---

## 2. Setting & Exact Three-Regime Formula

### Frame Geometry

Consider a nested two-cut word `S = fr (n + 2) L b.1.1` where:
- `L 0, ..., L n` are `n + 1` **closed** enclosing starts (`∀ i < n + 1, none ∈ (L i).2`),
- `L (n + 1)` is the **unclosed outer cut `c₁`** (`none ∉ (L (n + 1)).2`), and
- `b : Mw` is the **inner cut `c₂`**.

The open-starts list `opens (n + 1) L j` has indices:
- `0` → inner cut `c₂`,
- `1` → outer cut `c₁`,
- `2, ..., n + 2` → the `n + 1` enclosing starts `L n, ..., L 0` (from innermost to outermost).

A sequence of row targets `r : List ℕ` (with `∀ t ∈ r, t ≤ n + 2` and `0 ∈ r ∨ 1 ∈ r`) is appended as `poR (opens (n + 1) L) (r.map .inl)`.

### Computable Exponent `twoCutE n r : NONote`

Let `splitFirst a l` split `l` at the first occurrence of `a` into `some (pre, post)` (with `a ∉ pre`), or `none` if `a ∉ l`. Define `shift0 t := if t = 0 then 0 else t - 1`. Then:

1. **Case A — Depth Jump (`1 ∈ r` and `0 ∈ post`, i.e., a `0` occurs after the first `1`):**
   $$\texttt{twoCutE}\; n\; r = \texttt{rowE}\; (n + 1)\; 0\; \text{tail}$$
   where `splitFirst 1 r = some (pre₁, post)` and `splitFirst 0 post = some (pre₂, tail)`.
   - **Why it jumps a tower level:** The first `1` closes the unclosed outer cut `c₁`, turning the state into a depth-`(n + 2)` frame with all `n + 2` enclosing starts closed. The first subsequent `0` then fires `c₂` at full depth `n + 2`, completely absorbing everything in `pre₁` and `pre₂`.

2. **Case B — Outer Cut Without Later Inner Cut (`1 ∈ r` and `0 ∉ post`):**
   $$\texttt{twoCutE}\; n\; r = \texttt{rowE}\; n\; (\text{pre}_1.\text{count}\; 0)\; (\text{post.map}\; (\cdot - 1))$$
   - **Why it stays at depth `n + 1`:** Any `0`s before the first `1` act additively on the unclosed `c₁` layer, bumping the initial `z` counter of `rowE n` by `pre₁.count 0`. After the first `1`, all remaining targets are `≥ 1`, so shifting them down by `1` reduces them to a standard depth-`(n + 1)` single-cut tail.

3. **Case C — Inner Cut Only (`1 ∉ r`, so `0 ∈ r`):**
   $$\texttt{twoCutE}\; n\; r = \texttt{rowE}\; n\; 0\; (\text{tail.map}\; \text{shift0})$$
   where `splitFirst 0 r = some (pre₀, tail)`.
   - **Why it stays at depth `n + 1`:** Since `c₁` is never closed (`none ∉ (L (n + 1)).2`) and never targeted (`1 ∉ r`), `c₁` merges cleanly into the enclosing level `L n` (formalized via `mergeL` and `foldItmNoNone`), collapsing the frame from `n + 2` to `n + 1` while preserving semantics.

### Core Proof Mechanism (`RA` and `LA` Additive-Action Bounds)

In `Sem (n + 2)`, when `none ∉ I (n + 1)` (the outer cut `c₁` is unclosed), the inner cut operator `F = zq I (n + 2) (upw (n + 2) b.1.2)` does **not** jump a tower level on its own — instead it acts **additively** on the right/left relational bounds:
- **Upper additive bound `RA h n F y`:** `∀ T x, 1 ≤ x → RU h n T x → RU h n (F T) (x + y)`.
- **Lower additive bound `LA h a n F y`:** `(∀ T x, 0 < x → RL h a n T x → RL h a n (F T) (x + y)) ∧ (∀ T, RW h a n T → RL h a n (F T) y)`.

Both are proved structurally across `base`, `star` (`0`-rows), `rowTo`, and `posts_no1` (sequences avoiding `1`), and then connected to the first `1`-row via `RA.to_RU_one_eval` / `RA.to_RU_one_lift` and `LA.to_RL_one_eval` / `LA.to_RP_one`. Once `1` hits, `c₁` closes and Case A/B dispatches cleanly to the depth-`(n + 2)` or depth-`(n + 1)` `rowE` machinery.

### Uniform Depth-Jump Separation

**Theorem `twoCutE_depth_jump` (Lean-checked, all `n : ℕ`):**
If `r₁` has no `0` after its first `1` and `r₂` has a `0` after its first `1`, then
$$(\texttt{twoCutE}\; n\; r_1).\text{repr} < \texttt{twr}\; (n + 1)\; \omega \le (\texttt{twoCutE}\; n\; r_2).\text{repr}.$$

---

## 3. Concrete Values & Verified Chains Below $\varepsilon_0$

All identities and strict inequalities below are verified in the Lean kernel (`by decide +kernel`) via `NONote` and `NONote.cmp`.

### Key Structural Phenomena (`n = 0`, one closed enclosing start at index `2`)

| Comparison / Identity | Meaning | Exponent Value(s) | Lean Theorem |
|---|---|---|---|
| `[0] = [1]` | Single hit to inner vs. outer cut is degenerate | $\omega = \omega$ | `twoCutE_eq_0_1` |
| `[0, 0] = [0, 1]` | Two inner hits equal inner-then-outer | $\omega^2 = \omega^2$ | `twoCutE_eq_00_01` |
| `[0, 1] < [1, 0]` | **Non-commutativity** (depth jump at `1` then `0`) | $\omega^2 < \omega^\omega$ | `twoCutE_noncomm_n0` |
| `[0, 1, 0] = [1, 0]` | **Pre-`1` absorption** on depth jump | $\omega^\omega = \omega^\omega$ | `twoCutE_absorb_010` |
| `[0, 0, 1, 0] = [1, 0]` | Arbitrary pre-`1` prefix absorbed on depth jump | $\omega^\omega = \omega^\omega$ | `twoCutE_absorb_0010` |
| `[0, 1, 0] < [1, 0, 1, 0]` | **Alternating growth** after the jump | $\omega^\omega < \omega^{\omega^2}$ | `twoCutE_alt_strict` |

### Strictly Increasing 11-Element Chain at `n = 0` (`twoCutE_chain_n0`, `by decide +kernel`)

| Step | Row Sequence `r` | Regime | `twoCutE 0 r` Value |
|---:|---|---|---|
| 1 | `[0]` | Case C (`1 ∉ r`) | $\omega$ |
| 2 | `[0, 2]` | Case C | $\omega + 1$ |
| 3 | `[0, 1]` | Case B (`1 ∈ r`, no post-`1` `0`) | $\omega^2$ |
| 4 | `[0, 1, 2]` | Case B | $\omega^2 + 1$ |
| 5 | `[0, 0, 1]` | Case B | $\omega^3$ |
| 6 | `[1, 0]` | **Case A (depth jump)** | $\omega^\omega$ |
| 7 | `[1, 0, 2]` | Case A | $\omega^\omega + 1$ |
| 8 | `[1, 0, 1]` | Case A | $\omega^{\omega + 1}$ |
| 9 | `[1, 0, 1, 0]` | Case A | $\omega^{\omega^2}$ |
| 10 | `[1, 0, 0, 1]` | Case A | $\omega^{\omega^2 + 1}$ |
| 11 | `[1, 0, 0, 0]` | Case A | $\omega^{\omega^3}$ |

### Strictly Increasing 10-Element Chain at `n = 1` (`twoCutE_chain_n1`, `by decide +kernel`)

`[0]` ($\omega^\omega$) `< [0, 3]` ($\omega^\omega + 1$) `< [0, 2]` ($\omega^{\omega + 1}$) `< [0, 1]` ($\omega^{\omega^2}$) `< [0, 0, 1]` ($\omega^{\omega^3}$) `< [1, 0]` ($\omega^{\omega^\omega}$) `< [1, 0, 3]` ($\omega^{\omega^\omega} + 1$) `< [1, 0, 2]` ($\omega^{\omega^\omega + 1}$) `< [1, 0, 1]` ($\omega^{\omega^{\omega + 1}}$) `< [1, 0, 1, 0]` ($\omega^{\omega^{\omega^2}}$).

---

## 4. Honest Scope Limits

To be completely explicit about what this result covers and what remains open:

1. **Nested unclosed outer cut only:** `Moves.twoCuts` requires the nested frame `fr (n + 2) L b.1.1` where `c₁` (index `1`) is **unclosed** (`none ∉ (L (n + 1)).2`) and all `n + 1` enclosing starts above `c₁` are closed (`∀ i < n + 1, none ∈ (L i).2`), with no trailing posts `l` attached to the base word before `r`. (When `c₁` is closed, i.e., `none ∈ (L (n + 1)).2`, the word is already a standard depth-`(n + 2)` single-cut frame covered by `RoadCrossRootSameExp`.) Two **sibling / disjoint** cuts in one word are not formalized here.
2. **Conditional `Pass` hypothesis in `twoCuts_rank`:** `twoCuts_rank` takes `hpass : Pass (fnS k) D.rank (fr (n + 2) L b.1.1) β` and `hβ : 0 < β` as hypotheses. A syntactic dual-mark extractor on `Wd` (analogous to `Wd.dS` / `Wd.inc → Pass` in `RoadCrossRootSameRank`) is not yet built.
3. **Cut-touching condition:** `Moves.twoCuts` requires `0 ∈ r ∨ 1 ∈ r`; row lists touching only enclosing starts `≥ 2` are outside its scope.

### What This Unlocks Next
- A syntactic dual-mark extractor on `Wd` discharging `Pass (fnS k) D.rank (fr (n + 2) L b.1.1) β` from a `Wd.inc` certificate (promoting `twoCuts_rank` to an unconditional tree-level theorem).
- Extending `Moves.twoCuts` to trailing posts `l` on the base word, and separately to two sibling/disjoint cuts.

---

## 5. Verification & Verbatim `#print axioms` Output

Compiled cleanly with zero errors, zero warnings, zero `sorry`, and zero `native_decide`:

```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootTwoCuts.lean
```

Exit code: `0`. Verbatim `#print axioms` output:

```text
'LogicUnity.CrossRepo.GeminiCrossRootTwoCuts.Moves.twoCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootTwoCuts.twoCutE_depth_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootTwoCuts.twoCuts_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootTwoCuts.twoCuts_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootTwoCuts.twoCutE_chain_n0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootTwoCuts.twoCutE_chain_n1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
