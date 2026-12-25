## Disposition

- **Date:** 2026-12-14 · **Harness:** Claude Code main thread · **Result:** recorded (paper, not checked here)
- Claims: the canonical diagram is computable on [0, θ·2]; on countable δ it lives in Π¹₁-TR₀; existence of a countable suitable overlap is Σ¹₂, hence absolute to L; a coherent canonical clique gives no sharp. Takeaway: any obstruction to a ZFC overlap is combinatorial/definability, not consistency strength. Consistent with A-R988's remark on absoluteness.

---

# Blocks 5c & 1c: Descriptive Complexity of $D \upharpoonright \delta$ and Non-Sharp Calibration of Coherent $T$-Cliques

- **Date:** 2026-12-14
- **Project:** `projects/logic-unity`
- **Role:** calibration | complexity-analysis | referee
- **Programme alignment:** `I1-PROGRAMME.md` Front 4 (Component 8: two-sided calibration) and Front 1 (`G35`/`G31` ZFC vs. large-cardinal threshold), testing Blocks 5c and 1c of `tracks/A-reflection-algebra/notes/drafts/I1-REGIMES-SWEEP-draft.md`.
- **Targets examined:** `lean/LogicUnity/CrossRepo/ReflectionDiagramRecursion.lean`, `ReflectionDiagramOverlapClique.lean`, `tracks/A-reflection-algebra/notes/I1-CANONICAL-FINITE-WAVES.md`, `tracks/A-reflection-algebra/notes/I1-G31-POWERSET-FREE-SUPPLIER.md`.
- **Status grade of claims below:** `PROVED` (hand proof from standard descriptive set theory + cited Lean definitions) | `REFUTED` (Block 1c's sharp-like conjecture).

## Summary (max 5 bullets)
- **Exact complexity on $[0, \rho \cdot \omega]$ and $[0, \theta \cdot 2]$ (`PROVED`):** On Cantor-normal-form codes, $D \upharpoonright [0, \rho \cdot \omega]$ (and by the block decomposition of `2026-12-14-i1-theta-periodicity-and-clip-closure.md`, all of $D \upharpoonright [0, \theta \cdot 2]$ for $\theta = \omega^{\omega+\omega}$) is **$\Delta^0_1$ (computable)**. Directly from the raw EF-game definition on arbitrary computable presentations, each wave's existence test is $\Pi^0_\omega$ (arithmetical per fixed quantifier rank $m$, with finite-round Mostowski–Tarski games).
- **General countable $\delta$: $D \upharpoonright \delta$ lives in $\Pi^1_1\text{-TR}_0$ (`PROVED`):** For any countable well-order $\delta$, each recursion step `atTop c` (`ReflectionDiagramRecursion.lean`) asks for an elementary embedding $f : \mathrm{view}(D_{<c}, e, \mathrm{high}) \hookrightarrow_e \mathrm{view}(D_{<c}, c, \mathrm{high})$, which is uniformly **$\Sigma^1_1(D_{<c})$** (one existential real quantifier $\exists f \in \omega^\omega$ over an arithmetical-in-$D_{<c}^{(\omega)}$ matrix). Thus $D \upharpoonright \delta$ is a $\delta$-stage $\Sigma^1_1$-recursion, provably existing in **$\Pi^1_1\text{-TR}_0$** (and in $L_\alpha$ at the $\delta$-th admissible ordinal above $\delta$), far below ZFC.
- **Countable suitable-overlap existence is $\Sigma^1_2$ and Shoenfield-absolute to $L$ (`PROVED`):** The assertion "there exists a countable well-order $\delta$ such that $D \upharpoonright \delta$ contains a suitable overlap" (and likewise "there exists a countable `ImageSys` on a well-order certifying a suitable overlap") is **$\Sigma^1_2$** (since the graph of the $\Sigma^1_1$-recursion is $\Delta^1_2$). By Shoenfield absoluteness, it is invariant between $V$, $L$, and all forcing extensions.
- **Block 1c's sharp-like conjecture is `REFUTED` (`PROVED`):** An infinite coherent canonical $T$-clique $X = (\alpha_n)_{n < \omega}$ in $D$ does **not** yield $0^\#$ or a sharp-like large cardinal. The diagram language $\mathcal{L} = \{<, \mathrm{row}_{n,l}\}$ has no $\in$-relation or $L$-Skolem functions: coherence makes $X$ an $\mathcal{L}$-indiscernible sequence for $(\sup_n \alpha_n, D)$, which is an ordinary relational EM-type compatible with $V = L$ (and already forced below $a$ by a single suitable overlap via `stepOne_clique_of_overlap`).
- **Strategic takeaway for `G35`:** Neither descriptive complexity (Block 5c) nor coherent $T$-cliques (Block 1c) impose a large-cardinal or sharp-like barrier against ZFC existence. Any obstruction to a ZFC suitable overlap in $D$ must be a **combinatorial / first-order definability** barrier inside $L$ (such as Terminal-Wave Preemption), not a consistency-strength wall above $V = L$.

## Details & Exact Arguments

### 1. Block 5c: Descriptive Complexity of $D \upharpoonright \delta$

Let $(\omega, \prec_\delta)$ be a computable presentation of a countable ordinal $\delta$.

1. **Initial waves ($[0, \rho \cdot \omega]$ and $[0, \theta \cdot 2]$):**
   - For fixed finite quantifier rank $m$, the $m$-round Ehrenfeucht–Fraïssé equivalence of two computable pure linear orders (or finite-wave sums $\mathcal{W} \cdot \alpha$) is decidable from CNF codes ($\Delta^0_1$) and arithmetical ($\Delta^0_{2m}$) on arbitrary computable presentations.
   - Quantifying over all $m < \omega$ gives $\Pi^0_1$ on CNF codes (and in fact $\Delta^0_1$ via the explicit closed form of `I1-CANONICAL-FINITE-WAVES.md` and the $\mathcal{W} \cdot \omega^\omega$ block decomposition).
2. **General stage `atTop c`:**
   - Given $D_{<c} \subseteq \omega$ coding the diagram strictly below $c$, the first-order satisfaction predicates $\mathrm{Tr}(\mathrm{view}(D_{<c}, e, \mathrm{high}))$ and $\mathrm{Tr}(\mathrm{view}(D_{<c}, c, \mathrm{high}))$ are uniformly computable from $D_{<c}^{(\omega)}$ (hence $\Delta^1_1(D_{<c})$).
   - Existence of a witness $f : \mathrm{Point}(e) \to \mathrm{Point}(c)$ satisfying `Pins f a xs l` and $\forall \varphi\,\forall \vec a\,(\mathcal{M}_e \models \varphi(\vec a) \leftrightarrow \mathcal{M}_c \models \varphi(f(\vec a)))$ is therefore **$\Sigma^1_1(D_{<c})$**.
   - Splitting `atTop c` into `early c` ($\Sigma^1_1(D_{<c})$) followed by `step c` ($\Sigma^1_1(D_{<c} \oplus \mathrm{early}_c)$) uses at most two hyperjumps per roof $c$.
   - Over $\mathrm{ACA}_0$, **$\Pi^1_1\text{-TR}_0$** proves the existence and uniqueness of the $\delta$-stage transfinite iteration $D \upharpoonright \delta$ for every well-order $\delta$.
3. **$\Sigma^1_2$-absoluteness:**
   - For a fixed code $Y \subseteq \omega$ of a candidate diagram on $\delta$, the condition "$Y = D \upharpoonright \delta$" asserts for every $c \in \delta$ and $(xs, l)$ that $(xs, l) \in Y_c \leftrightarrow \exists f\,\Phi(Y_{<c}, c, xs, l, f)$ (where $\Phi$ is $\Delta^1_1$). The forward implication is $\Sigma^1_1$ and the backward implication is $\Pi^1_1$, so "$Y = D \upharpoonright \delta$" is a conjunction of $\Pi^1_1$ and $\Sigma^1_1$ conditions, hence **$\Delta^1_2$**.
   - Therefore $\exists \delta \in \mathrm{WO}\,\exists Y\,(Y = D \upharpoonright \delta \land \text{suitable}(Y))$ is **$\Sigma^1_2$**, hence absolute between $V$ and $L$ by Shoenfield absoluteness.
   - *Note on $D_{\Sigma_1^+}$ (see `2026-12-14-i1-sigma-stratification-of-imagesys.md`):* Replacing full FO with $\Sigma_1^+$ drops the matrix complexity from $D_{<c}^{(\omega)}$ to $D_{<c}'$ (one Turing jump instead of $\omega$ jumps), while keeping the step $\Sigma^1_1(D_{<c})$ because of $\exists f \in \omega^\omega$.

### 2. Block 1c: Why an Infinite Coherent $T$-Clique in $D$ Is Not Sharp-Like

Let $X = (\alpha_n)_{n < \omega}$ be an infinite strictly increasing sequence in `Ordinal` with $\forall i < j < k,\; D([\alpha_i, \alpha_j, \alpha_k], 1)$ witnessed by a coherent system of elementary embeddings $f_{i,j,k} : \mathrm{view}(D, \alpha_j, \mathrm{false}) \hookrightarrow_e \mathrm{view}(D, \alpha_k, \mathrm{false})$.

1. **What it *does* give:** Composing the coherent maps shows that for every $m$ and any $i_1 < \dots < i_m$ and $j_1 < \dots < j_m$, the tuples $(\alpha_{i_1}, \dots, \alpha_{i_m})$ and $(\alpha_{j_1}, \dots, \alpha_{j_m})$ realize the same first-order $\mathcal{L}$-type in $(\sup_n \alpha_n, D \upharpoonright \sup_n \alpha_n)$. Thus $X$ yields a well-founded EM-type for the **relational structure** $(\sup_n \alpha_n, D)$.
2. **Why it does *not* give $0^\#$ (`REFUTED` Block 1c):**
   - $0^\#$ requires a remarkable well-founded EM blueprint for **$(L, \in)$** (so that Skolem hulls over any ordinal order-type $\gamma$ collapse to $L_\gamma$ and yield non-trivial elementary embeddings $L \to L$).
   - The diagram language $\mathcal{L} = \{<, \mathrm{row}_{n,l}\}$ contains no $\in$-symbol and no Skolem functions for $L$; an $\mathcal{L}$-indiscernible sequence in $D$ cannot be lifted to an $\in$-elementary embedding $L \to L$.
   - Directly from Lean (`ReflectionDiagramOverlapClique.lean`, `stepOne_clique_of_overlap`): **one** suitable overlap $(a, e, c, f)$ in $D$ already generates an infinite $T$-clique $X \subset [0, a)$. And by `I1-G31-POWERSET-FREE-SUPPLIER.md` together with Gitman–Schindler Thm. 4.18 (virtual rank-into-rank / finite iterability is consistent with $V = L$), Candidate A's finite-orbit embedding structures exist inside $V = L$ where $0^\#$ fails.
   - Hence coherent $T$-cliques are **not** sharp-like and remain a legitimate ZFC / $L$ target (not disqualified on consistency-strength grounds).

## Concrete Next Question for Local Harness
- Since both $D \upharpoonright \delta$ and $D_{\Sigma_1^+} \upharpoonright \delta$ are $\Sigma^1_1$-recursive and $\Sigma^1_2$-absolute to $L$, can we use `DiagramVirtual.exists_countable_exact` together with a countable $\beta$-model of $\Pi^1_1\text{-TR}_0$ (or $L_{\omega_1^{\mathrm{CK}}}$) to test whether the **least** suitable overlap in $D_{\Sigma_1^+}$ (if any) occurs below $\omega_1^{\mathrm{CK}}$?
