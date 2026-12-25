# Stage 3, One Measure: Unified Theorem for Finite-Function Calculi in $L_\delta[V]$

- **Date**: 2026-12-24
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1425-gemini-stage3-finite-fn-calculus.md`
- **Target**: Row 22 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` — *Stage 3, one measure: one theorem for all calculi with order, points, and a finite list $F$ of functions $\kappa^n \to \kappa$ in $L_\delta[V]$ (patterns with the graphs of $F$, least copies, comparison of terms, what the calculus sees of the measure).*
- **Lean file**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasFinFnCalculus.lean` (`LogicUnity.CrossRepo.GeminiMeasFinFnCalculus`)
- **Build status**:
  - **Lines 1–1215 (Sections 1–5a)**: Compiled cleanly against the repo via `/srv/vault/projects/gemini-mcp/bin/lean -j2` (exit 0, zero warnings, zero `sorry`, zero `native_decide`).
  - **Lines 1216–2094 (Section 5b.1)**: Written into `GeminiMeasFinFnCalculus.lean`, but final compilation did not complete before the session turn limit due to host `lean-slot` memory contention (`1 GB available`). Consequently `#print axioms` output was not yet captured for the full file.
  - **Sections 5b.2 & 6**: Delivered below as detailed **hand proofs**, ready for direct Lean formalization on top of Sections 1–5b.1.

---

## 0. Honest Scope Summary (Where Results Are Weaker Than They Look)

1. **Unrestricted graph patterns fail `Least` in general** (**Lean-checked**, `fnLevel_not_least_general`): Even for a single unary function $f \in L_\delta[V]$ with $f(0) = 3$, $f(1) = 2$, and $f(x) = 0$ for $x \ge 2$, the 2-node pattern $x < y \land f(y) = x$ fails to have a pointwise-least copy in **every** world $I$ (the copies $(2, 1)$ and $(3, 0)$ have incomparable coordinates, and no copy lies below both).
2. **Closed (term-generated) patterns are the exact right class for `Least` and `Passes`**: Restricting to *closed* patterns (`IsClosed ar p`, i.e., every node is either tagged as a point `some true` or iteratively generated from tagged points via graph equations of $F$) restores pointwise-least copies in every `Good` linear order (`closedPat_leastCopy`, **hand proof / Lean written, uncompiled**) and yields an exact characterization of `Passes` over `Good` linear orders (`closedFnLevel_good_passes_iff`, **hand proof**).
3. **`Good` linear orders vs. all linear orders**: Even for closed patterns, `Least w` holds **if and only if** `MainBench.Good w.I` (`closedFnLevel_least_iff_good`, **hand proof / Lean written, uncompiled**), because the $(j+1)$-point pattern already requires the existence of a least $(j+1)$-th element `Nth j` in `w.I`. Thus `Passes` is characterized on the level `closedFnLevelGood` whose worlds are `Good` linear orders (e.g., all well-orders, including $\omega$).
4. **Recovery on `TermHull` vs. full `KI`**: For general $F$, embeddings carry copies to copies and any carrying map agrees with `kmap hE H hσ` on all term-named elements (`fnLevel_carries_eq_kmap_on_terms`, **Lean-checked**). On the term hull `TermHull hE H F I`, recovery holds unconditionally for all $F$ and all linear orders `Ix` (`closedFnLevel_recover`, **hand proof / Lean written, uncompiled**). Outside `TermHull`, elements not named by terms of $F$ cannot be pinned down by graph patterns of $F$ alone.

---

## 1. Setup: Finite Function Lists in $L_\delta[V]$ and Term Evaluation

Let $A$ be a well-ordered type with `hE : Ample (typeLT A)` and `H : NormalAt V (place c) (typeLT A)`, giving the one-measure structure `inM hE H` on $\kappa = \mathrm{Iio}\, c$ and its linear-order iterates `KI hE H I`.

### 1.1 Order Isomorphism `knmEquiv` and Induced Operations `opF` (**Lean-checked**)
- `knmEquiv : (inM hE H).Iter I ≃o KI hE H I`: canonical order isomorphism identifying the general measured iterate `(inM hE H).Iter I` with `KI hE H I`, satisfying `knmEquiv_el`, `knmEquiv_seed`, `knmEquiv_ext`, `knmEquiv_symm_kmap`, and `knmEquiv_symm_kpt`.
- `FnList hE H ar`: a finite list of arities `ar : List ℕ` together with functions `fn (r : Fin ar.length) : (Fin (ar.get r) → Iio c) → Iio c` belonging to `(inM hE H).fn (ar.get r)`.
- `opF hE H F I r : (Fin (ar.get r) → KI hE H I) → KI hE H I`: transports `F.fn r` to `KI hE H I` via `knmEquiv` and `Measured.ext`.
- `kmap_opF`: every `kmap hE H hσ` commutes with `opF`.
- `opF_knm`: on elements `knm hE H hσ (g k)`, `opF` acts by pointwise composition with `F.fn r`.

### 1.2 Syntax and Semantics of Terms (**Lean-checked**)
- `FTerm ar α`: inductive terms over variables `α` and function symbols `r : Fin ar.length`.
- `evalF hE H F I : FTerm ar I → KI hE H I` and `evalOnKappa hE H F : FTerm ar (Fin n) → (Fin n → Iio c) → Iio c`.
- `evalOnKappa_mem`: `evalOnKappa hE H F t ∈ (inM hE H).fn n`.
- `evalF_eq_knm`: `evalF hE H F I (t.map σ) = knm hE H hσ (evalOnKappa hE H F t)`.
- `kmap_evalF`: `kmap hE H hσ (evalF hE H F I t) = evalF hE H F J (t.map σ)`.
- `TermLE hE H F t u`: canonical term order defined in `KI hE H (ULift ℕ)`.
- `termLE_iff_al`: `TermLE hE H F (t.map Fin.val) (u.map Fin.val) ↔ (inM hE H).Al n {s | evalOnKappa t s ≤ evalOnKappa u s}`.
- `evalF_le_iff_termLE`: term comparison is invariant across all linear orders $I$ and all strictly monotone $\sigma : \mathrm{Fin}\, n \to I$.
- `evalF_isPt_iff`: whether `evalF hE H F I (t.map σ)` is a point `kpt hE H j` is invariant across all $I, \sigma$, and reduces to `∃ k : Fin n, TermLE t (.var k) ∧ TermLE (.var k) t`.
- `TermHull hE H F I`: subtype of `KI hE H I` consisting of elements of the form `evalF hE H F I t`, with induced embeddings `tmap hE H F hσ`.

---

## 2. General Patterns (`fnLevel`), Recovery, and Failure of `Least`

### 2.1 General Pattern Level (**Lean-checked**)
- `FnPat := ℕ × List (Option Bool) × List (ℕ × List ℕ × ℕ)`: size $m$, optional point/non-point tags (`some true` = point, `some false` = non-point, `none` = unconstrained), and graph equations `(r, args, res)` asserting `opF r (d ∘ args) = d res`.
- `FnCopy hE H F p I d` and `fnLevel hE H F : Level`.
- `fnLevel_emb_carries`: every `kmap hE H hσ` carries copies to copies.
- `fnLevel_carries_eq_kmap_on_terms`: any map `g : KI I → KI J` carrying copies to copies induces a strictly monotone $\sigma : I \to J$ and agrees with `kmap hE H hσ` on every `evalF hE H F I t`.

### 2.2 Counterexample to `Least` for Unrestricted Graph Patterns (**Lean-checked**)
- `fnLevel_not_least_general`: Construct $f : \kappa \to \kappa$ in `(inM hE H).fn 1` by $f(0) = 3$, $f(1) = 2$, $f(x) = 0$ for $x \ge 2$ (using `fn_ite` and `ex_fn_succ`). In **every** world $w : \mathrm{Ix}$ (even $w = \emptyset$, since constants $0, 1, 2, 3$ live in `KI hE H I` for every $I$), the 2-node pattern $p = (2, [], [(0, [1], 0)])$ has copies $(2, 1)$ and $(3, 0)$ (since $f(1) = 2 > 1$? — ordered as $(1, 2)$ with $f(1) = 2$ and $(0, 3)$ with $f(0) = 3$: specifically $(0, 3)$ has $c_0 = 0, c_1 = 3$ and $(1, 2)$ has $c_0 = 1, c_1 = 2$, so any pointwise lower bound $c^*$ must satisfy $c^*_0 \le 0$ and $c^*_1 \le 2$, forcing $c^*_0 = 0$ and hence $c^*_1 = f(0) = 3 \not\le 2$, contradiction). Thus `¬ (fnLevel hE H F_cex).Least w` for all `w : Ix`.

---

## 3. Closed (Term-Generated) Patterns, Least Copies, and Recovery

### 3.1 DAG Encoding and Computable Pattern Resolution (**Lean-checked**)
- `DAGNode := ℕ ⊕ (ℕ × List ℕ)`, `DAGTerm := ℕ × List DAGNode`.
- `dagToFTerm ar nodes fuel idx : Option (FTerm ar ℕ)` decodes a DAG node into an `FTerm ar ℕ`, monotone in `fuel` (`dagToFTerm_mono`), with decidable validity check `validDAGFuel` (`validDAGFuel_eq_isSome`).
- `resolvePat ar p : Option (ℕ × List DAGNode)` checks well-formedness `wfPat ar p`, assigns `some true` nodes sequentially via `ptRank`, iterates `stepAssign` for `p.1` rounds to resolve equation results whose arguments are already resolved, and returns `some (r, nodes)` iff all `p.1` nodes resolve.
- `IsClosed ar p := (resolvePat ar p).isSome = true`.
- **Computability (Lean-checked)**: `wfPat_computable`, `ptRank_computable`, `initAssign_computable`, `stepAssign_computable`, `resolvePat_computable`.

### 3.2 Soundness, Least Copies, and Recovery on `closedFnLevel` (**Hand proof; Lean written in lines 1216–2094, awaiting compilation**)
- **`resolvePat_round_sound` & `resolvePat_spec`**: If `resolvePat ar p = some (r, nodes)`, then `nodes.length = p.1`, every `k : Fin p.1` decodes with fuel `p.1 + 1` to a term `tm k : FTerm ar ℕ` with all variables `< r`, and for every copy `d` of `p` in any linear order `I`, there is a strictly monotone `σ : Fin r → I` such that `d k = evalF hE H F I (((tm k).toFin _).map σ)` for all `k`.
- **`closedPat_leastCopy`**: If `MainBench.Good I`, `IsClosed ar p`, and `p` occurs in `I`, then `Has I r`, so there is a pointwise-least strictly increasing map `ι : Fin r → I` (given by `Nth`, `exists_least_strictMono`). Setting `cstar k := evalF hE H F I (((tm k).toFin _).map ι)` gives a copy of `p` (by `evalF_le_iff_termLE` and `evalF_isPt_iff`) that is pointwise `≤ d` for every copy `d` of `p` (by `kmap_evalF` and `kmap_shift`).
- **`closedFnLevel_least_iff_good`**: `(closedFnLevel hE H F).Least w ↔ MainBench.Good w.I`. The `→` direction uses the $(j+1)$-point closed pattern `(j+1, replicate (j+1) (some true), [])` to extract `Nth j` in `w.I`.
- **`closedFnLevel_recover`**: Unconditionally for every `F` and all `w, w' : Ix`, `(closedFnLevel hE H F).Recover` holds. Given a carrying map `g : TermHull I → TermHull J`, we extract `σ` from 1- and 2-point patterns and, for any term `t`, form the closed pattern on the sorted image of `subterms t` under `evalF` (tagging points `some true` and adding all `app` subterm equations; minimal-height unassigned subterms resolve at each step, so all nodes resolve in `S.card` rounds).
- **`term_is_leastCopy_value` (Hand proof)**: Conversely, for any term `t : FTerm ar (Fin r)` and any `Good I` with `Has I r`, let `ι : Fin r → I` be the least strictly monotone map. Building the same subterm-closure pattern `p` for `t.map ι` together with all points `kpt (ι v)` (`v : Fin r`) produces a closed pattern `p` whose least copy `c*` has `c* (idx t) = evalF hE H F I (t.map ι)`.

---

## 4. Exact Criterion for `Passes` on `Good` Linear Orders (**Hand proof**)

Define:
- `DAGTermLE hE H F (q : DAGTerm × DAGTerm) : Prop` iff both `q.1` and `q.2` decode (with fuel `nodes.length + 1`) to terms `t1, t2 : FTerm ar ℕ` with `TermLE hE H F t1 t2`.
- `GoodIx.{u}`: structure extending `Ix.{u}` with `good : MainBench.Good I`.
- `closedFnLevelGood hE H F`: same as `closedFnLevel hE H F` with `World := GoodIx.{u}`.

### Theorem (`closedFnLevel_good_passes_iff`, **Hand proof**)
$$( \mathrm{closedFnLevelGood}\ hE\ H\ F ).\mathrm{Passes} \iff \mathrm{ComputablePred}\ (\mathrm{DAGTermLE}\ hE\ H\ F).$$

**Proof**:
- **($\Leftarrow$)**: Assume `ComputablePred (DAGTermLE hE H F)`, witnessed by a computable `decLE : DAGTerm × DAGTerm → Bool`.
  1. `Least`: holds on every `w : GoodIx` by `closedFnLevel_least_iff_good`.
  2. `Recover`: holds by `closedFnLevel_recover`.
  3. `Agree`: for any `Good` $I, J$, if `Has I r` and `Has J r`, the least copies of closed patterns $p, q$ evaluate their terms at `ι_I` and `ι_J`, whose order is invariant by `evalF_le_iff_termLE`.
  4. `Occ w`: given `p : FnPat`, compute `resolvePat ar p`. If `none`, return `false`. If `some (r, nodes)`, check:
     - `has_num w.I r` (computable in $r$ for any fixed `w`, since `∃ n, ∀ r, Has w.I r ↔ r ≤ n` or `∀ r, Has w.I r`),
     - for every $k + 1 < p.1$: `decLE ((k, nodes), (k+1, nodes)) && !decLE ((k+1, nodes), (k, nodes))`,
     - for every $k < p.1$ with `p.2.1.getD k none == some false`: for all $v < r$, `!(decLE ((k, nodes), (0, [inl v])) && decLE ((0, [inl v]), (k, nodes)))`,
     - for every `(op, args, res) ∈ p.2.2`: with `lhs := (nodes.length, nodes ++ [inr (op, args)])` and `rhs := (res, nodes)`, `decLE (lhs, rhs) && decLE (rhs, lhs)`.
     By `resolvePat_spec`, `evalF_le_iff_termLE`, and `evalF_isPt_iff`, this decides occurrence of `p` in `w`.
  5. `Compare` / `Uniform`: given occurring closed patterns `p, q` and indices `i < p.1`, `j < q.1`, compute `resolvePat ar p = some (_, nodes_p)` and `resolvePat ar q = some (_, nodes_q)` and return `decLE ((i, nodes_p), (j, nodes_q))`. By `closedPat_leastCopy` and `evalF_le_iff_termLE`, this decides `c*_p i ≤ c*_q j` uniformly across all `w : GoodIx`.

- **($\Rightarrow$)**: Assume `(closedFnLevelGood hE H F).Passes`. In particular, `Occ wNat` is computable for `wNat := ⟨ULift ℕ, good_wo⟩`, witnessed by `occNat : FnPat → Bool`. To decide `DAGTermLE hE H F (d1, d2)`:
  1. Check `validDAGFuel ar d1.2 (d1.2.length + 1) d1.1 && validDAGFuel ar d2.2 (d2.2.length + 1) d2.1` (computable). If `false`, return `false`.
  2. Otherwise, both decode to valid terms `t1, t2`. Compute $r = 1 + \max(\text{vars in } d_1, d_2)$. Build a merged DAG `allNodes` of length $m = r + d_1.2.\mathrm{length} + d_2.2.\mathrm{length}$ whose first $r$ entries are `inl 0, ..., inl (r-1)`, followed by shifted copies of `d1.2` and `d2.2`, with root indices `i1, i2 < m`.
  3. Enumerate all functions $\pi : \mathrm{Fin}\, m \to \mathrm{Fin}\, m$ (encoded as lists of length $m$ with entries $< m$) such that:
     - $\pi(0) < \pi(1) < \dots < \pi(r-1)$,
     - $\mathrm{im}(\pi) = \{0, \dots, k-1\}$ for some $k \le m$,
     - for each valid node $u < m$ of `allNodes` with `allNodes[u] = inl v`, $\pi(u) = \pi(v)$.
     For each such $\pi$, form the pattern $p_\pi = (k, \mathrm{tags}_\pi, \mathrm{eqs}_\pi)$ where node $j < k$ is tagged `some true` iff $j \in \{\pi(0), \dots, \pi(r-1)\}$, and for each valid `allNodes[u] = inr (op, args)` we add `(op, args.map π, π u)` to `eqs_π`.
  4. By finite search over the list of all such $\pi$, find the first $\pi$ with `occNat p_π = true`. Such a $\pi^*$ is guaranteed to exist: take the true order-and-equality map of the values of the valid nodes of `allNodes` in `KI hE H (ULift ℕ)` (which makes $p_{\pi^*}$ closed and occurring in `wNat`). For ANY $\pi$ with `occNat p_π = true`, `p_π` is closed and occurs in `wNat`, so `π(i1) ≤ π(i2)` iff `TermLE hE H F t1 t2`!
  5. Return `decide (π[i1] ≤ π[i2])`. Since the search is bounded over finitely many $\pi$ (at most $m^m$), this is total and computable, giving `ComputablePred (DAGTermLE hE H F)`. $\square$

---

## 5. Examples For and Against `Passes` (**Hand proof**)

1. **Positive example 1 (`F_empty = []`)**: All terms are variables `var v`, and `TermLE (.var i) (.var j) ↔ i ≤ j`, which is trivially computable. Hence `(closedFnLevelGood hE H F_empty).Passes`.
2. **Positive example 2 (`F_succ = [succ]`)**: Using `ex_fn_succ` (**Lean-checked**), every term is `succ^m (var i)`. By normality/cofinality of $\kappa$, `evalF (succ^m (var i)) ≤ evalF (succ^n (var j)) ↔ i < j ∨ (i = j ∧ m ≤ n)`, which is computable directly from the DAG. Hence `(closedFnLevelGood hE H F_succ).Passes`.
3. **Negative example (`F_halt = [0, succ, f_halt]`)**: Using `Kv 0`, `kv_re`, `kv_no_sep`, `hf_lev`, `hf_num`, `num_inj` from `RoadCrossRootMainMeasMemUndec.lean` and `RoadCrossRootMainMeasMemRep.lean`:
   - In `L_δ[V]`, the set $A_0 = \{\mathrm{num}\, n \mid \mathrm{Kv}\, 0\, n\} \subseteq \omega < \kappa$ is $\Sigma_1$-definable over `Lev V ω`, hence belongs to `(inM hE H).rel 1`.
   - Define `f_halt : Iio c → Iio c` in `(inM hE H).fn 1` by `f_halt(x) = 1` if $x \in A_0$, else `0` (via `fn_ite`).
   - Then for every $n \in \mathbb{N}$, `TermLE (f_halt(succ^n(0))) (0) ↔ ¬ Kv 0 n`, and `TermLE (succ(0)) (f_halt(succ^n(0))) ↔ Kv 0 n`.
   - If `(closedFnLevelGood hE H F_halt).Passes`, then `ComputablePred (DAGTermLE hE H F_halt)` by `closedFnLevel_good_passes_iff`, which would make `Kv 0` computable, contradicting `kv_no_sep`. Thus `¬ (closedFnLevelGood hE H F_halt).Passes`.

---

## 6. What the Calculus Sees of the Measure $V$ (**Hand proof**, grounded in Lean-checked `termLE_iff_al`)

1. **Upper bound (`same_termLE_same_calculus`)**: By `termLE_iff_al` (**Lean-checked**), `TermLE hE H F` is completely determined by the product-measure `Al` answers to term inequalities $\{s \in \kappa^n \mid t(s) \le u(s)\}$ for $F$-terms $t, u$. By `resolvePat_spec`, `evalF_le_iff_termLE`, and `evalF_isPt_iff`, two measures $V, V'$ on $\kappa$ that agree on `TermLE` for $F$ yield **identical** sets of occurring closed patterns and **identical** orders on least-copy values in every world $I$.
2. **Lower bound / sharp separation (`sees_measure_set`, `separates_measures`)**: Conversely, for any set $B \subseteq \kappa$ in `(inM hE H).rel 1`, let $f_B(x) = x$ if $x \in B$ else $0$ (in `(inM hE H).fn 1` by `fn_ite`). Consider the 1-node closed pattern
   $$p_B = (1,\ [\mathrm{some}\ \mathrm{true}],\ [(0, [0], 0)])$$
   asserting $f_B(\kappa_0) = \kappa_0$. Since $\kappa_0 > 0$ a.e., $f_B(\kappa_0) = \kappa_0$ holds iff $\{x < \kappa \mid f_B(x) = x\} = B \cup \{0\} \in V$, which (since $V$ is nonprincipal) holds iff $B \in V$. Hence for any nonempty $I$, $p_B$ occurs in $I$ iff $B \in V$. In particular, if two normal measures $V, V'$ on $\kappa$ disagree on a set $B \in (inM\ hE\ H).\mathrm{rel}\ 1 \cap (inM\ hE\ H').\mathrm{rel}\ 1$, the single unary function $f_B$ separates their calculi already on 1-node closed patterns.

---

## 7. Summary Grading Table

| Result / Claim | Grade | Location |
|---|---|---|
| `fn_ite`, `ae_fin_all`, `ex_fn_succ` | **Lean-checked** | `GeminiMeasFinFnCalculus.lean` §1 |
| `knmEquiv` and `opF` transport (`kmap_opF`, `opF_knm`) | **Lean-checked** | `GeminiMeasFinFnCalculus.lean` §2 |
| `FTerm`, `evalF`, `TermLE`, `termLE_iff_al`, `evalF_le_iff_termLE`, `evalF_isPt_iff` | **Lean-checked** | `GeminiMeasFinFnCalculus.lean` §3 |
| `fnLevel`, `fnLevel_emb_carries`, `fnLevel_carries_eq_kmap_on_terms` | **Lean-checked** | `GeminiMeasFinFnCalculus.lean` §4 |
| `fnLevel_not_least_general` (failure of `Least` on unrestricted patterns) | **Lean-checked** | `GeminiMeasFinFnCalculus.lean` §4 |
| DAG encoding & computability of `wfPat`, `ptRank`, `initAssign`, `stepAssign`, `resolvePat` | **Lean-checked** | `GeminiMeasFinFnCalculus.lean` §5a |
| `resolvePat_spec`, `closedPat_leastCopy`, `closedFnLevel_recover`, `closedFnLevel_least_iff_good` | **Hand proof** (Lean written in §5b.1, uncompiled) | `GeminiMeasFinFnCalculus.lean` §5b.1 & Memo §3.2 |
| `term_is_leastCopy_value` | **Hand proof** | Memo §3.2 |
| `closedFnLevel_good_passes_iff` (`Passes ↔ ComputablePred (DAGTermLE)`) | **Hand proof** | Memo §4 |
| Positive (`[]`, `[succ]`) and negative (`F_halt`) examples | **Hand proof** | Memo §5 |
| `same_termLE_same_calculus`, `sees_measure_set`, `separates_measures` | **Hand proof** | Memo §6 |
