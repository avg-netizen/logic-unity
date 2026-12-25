## Disposition

- **Date:** 2026-12-14 · **Harness:** Claude Code main thread · **Result:** recorded (paper, not checked here)
- Claims: the (θ, θ·2, θ·3) translation fails (killed by R(x) = ∃y,z row([y,z,x],2)); a "terminal-wave preemption" theorem; corrects the earlier memo's parenthetical (`nonterminal_roof_bound` does not use only soundness); and `denseSys` over ℚ is sound, so well-foundedness, not soundness, excludes it (consistent with A-R991).

---

# Refuting the $\theta = \omega^{\omega+\omega}$ Translation (Terminal-Wave Preemption) & Refereeing `Sound` vs. `ClipClosed`

- **Date:** 2026-12-14
- **Project:** `projects/logic-unity`
- **Role:** referee | counterexample | theorem
- **Programme alignment:** `I1-PROGRAMME.md` Front 1 (Component 3) and Front 3 (Component 9). Directly answers the Concrete Next Question of `2026-12-14-i1-first-waves-periodicity-and-sound-categoricity.md` and sharpens its §2 categoricity proof.
- **Targets examined:** `_Inbox/gemini/logic-unity/2026-12-14-i1-first-waves-periodicity-and-sound-categoricity.md`, `tracks/A-reflection-algebra/notes/I1-CANONICAL-FINITE-WAVES.md`, `lean/LogicUnity/CrossRepo/ReflectionDiagramFirstCore.lean`, `ReflectionConverse.lean`.
- **Status grade of claims below:** `PROVED` (hand proof) | `REFUTED` (explicit counterexamples).

## Summary (max 5 bullets)
- **The `(a = θ, e = θ·2, c = θ·3)` translation is `REFUTED` (`PROVED`):** Let $\rho = \omega^\omega$ and $\theta = \omega^{\omega+\omega} = \rho \cdot \omega^\omega$. On $[0, \theta)$, every row of the canonical full diagram $D$ is a terminal wave inside a single $\rho \cdot 2$-block $\mathcal{W}$, so $([0, \theta), D \upharpoonright [0, \theta)) \cong \mathcal{W} \cdot \omega^\omega$. By Feferman–Vaught ($\omega^\omega \equiv \omega^\omega \cdot 2$ in pure order), the terminal map $g : [0, \theta] \hookrightarrow_e [0, \theta \cdot 2]$ is elementary, inserting the new terminal wave `[\theta, x₁, …, x_{l-1}, \theta \cdot 2]/l` ($l \ge 2$) into $D$ at roof $\theta \cdot 2$.
- **Exact killing sentence:** Because no row in $D$ has roof $\theta$ (each $a < \theta$ lies below some $\omega^{\omega+k}$, the least point of the $k$-th Cantor–Bendixson derivative $R^{(k)}$), $R(\theta)$ is **false** in $\mathrm{view}(D, \theta \cdot 2, \mathrm{true})$ while $R(\theta \cdot 2)$ is **true** in $\mathrm{view}(D, \theta \cdot 3, \mathrm{true})$. The single existential formula $R(x) \equiv \exists y, z\,\mathrm{row}([y, z, x], 2)$ kills the translation $f : [0, \theta \cdot 2] \to [0, \theta \cdot 3]$.
- **General Terminal-Wave Preemption Theorem (`PROVED`):** For *any* nonterminal witness $f : \mathrm{view}(D, e, \mathrm{high}) \hookrightarrow_e \mathrm{view}(D, c, \mathrm{high})$ with $f(a) = b < c$, clipping $f$ to $[0, a] \to [0, b]$ forces $[a, a+1, b]/2 \in D$, so $R(b)$ holds in the target view and therefore **$R(a)$ must already hold** (in fact, with heads cofinal below $a$). Hence **no** limit-of-blocks translation at a non-$R$-roof (including $\theta$, $\omega^{\omega \cdot k}$, etc.) — nor even at $a = \theta \cdot 2$ (whose only long-wave head is $\theta$, not cofinal below $\theta \cdot 2$) — can ever yield a nonterminal or suitable fact.
- **Referee correction to `first-waves-periodicity-and-sound-categoricity.md` §2 (`REFUTED` claim; main theorem stands):** That memo stated "`nonterminal_roof_bound` (which uses only soundness!)". That parenthetical is **false**: `R_nonterm = {([ρ, ρ·2, ρ·3], 1)}` is `Sound` on `Ordinal` (both low views are empty and $x \mapsto x$ on $[0, \rho)$, $\rho + \eta \mapsto \rho \cdot 2 + \eta$ is pure-order elementary) yet realizes a step-1 row at $\rho \cdot 3 \ll \theta + \theta$. `nonterminal_roof_bound` requires **clipping closure** (`ClipClosed`: Carlson's respecting axiom (c)), not soundness alone. Because self-completeness (`S = Diag(S)`) implies `ClipClosed`, the memo's main categoricity theorem on $[0, \theta + \theta]$ remains valid.
- **Refutation of `denseSys` as a non-sound control (`PROVED`):** Contrary to `I1-REGIMES-SWEEP-draft.md` §2a, `denseSys` over $\mathbb{Q}$ (`ReflectionConverse.lean`) satisfies `Sound`, `ClipClosed`, and `WidthSat` (piecewise-linear order bijections $(-\infty, e] \cong (-\infty, c]$ preserve `Pairwise (<)` and the cap mask). Well-foundedness (`WellFoundedLT Ω`), not soundness, is what rules it out.

## Details & Exact Proofs

### 1. Structure of $D$ on $[0, \theta \cdot 2]$ and Refutation of $(\theta, \theta \cdot 2, \theta \cdot 3)$

1. **No row has roof $\theta = \omega^{\omega+\omega}$:**
   If $a < \theta$, then $a < \omega^{\omega+k}$ for some finite $k$. By `I1-CANONICAL-FINITE-WAVES.md` and the previous memo, the $k$-th FO-definable Cantor–Bendixson derivative $R^{(k)}$ of $R(x) \equiv \exists y, z\,\mathrm{row}([y, z, x], 2)$ has least point $\omega^{\omega+k}$. Thus $\mathrm{view}(D, \theta, \mathrm{true}) \models \exists v\,R^{(k)}(v)$ while $\mathrm{view}(D, a, \mathrm{true}) \models \neg\exists v\,R^{(k)}(v)$, blocking every map from $[0, a]$ to $[0, \theta]$.
2. **Block decomposition below $\theta$:**
   By `nonterminal_roof_bound` (`ReflectionDiagramFirstCore.lean`), every fact in $D$ with roof $\le \theta \cdot 2$ is terminal ($|xs| = l + 1, l \ge 2$). Moreover, for every finite $k \ge 1$ and $\beta < \omega^{\omega}$ with $\beta$ not a multiple of $\omega^\omega$, no terminal wave crosses a limit multiple $\rho \cdot \omega^k \cdot m$ (since $\omega^k \cdot m \not\equiv \omega^k \cdot n$ in pure order for distinct finite $m, n$, distinguished by counting $R^{(k)}$-points). Hence every fact in $D \upharpoonright [0, \theta)$ lies inside a single $\rho \cdot 2$-block $I_\alpha = [\rho \cdot 2 \cdot \alpha, \rho \cdot 2 \cdot (\alpha+1))$ ($\alpha < \omega^\omega$), with rows $[\rho \cdot 2 \cdot \alpha + \rho, x_1, \dots, x_{l-1}, \rho \cdot 2 \cdot (\alpha+1)]/l$ ($l \ge 2$). Thus:
   $$([0, \theta), D \upharpoonright [0, \theta)) \;\cong\; \mathcal{W} \cdot \omega^\omega,$$
   where $\mathcal{W} = ([0, \rho \cdot 2), D \upharpoonright [0, \rho \cdot 2))$.
3. **New terminal wave at roof $\theta \cdot 2$:**
   Because no row below $\theta \cdot 2$ crosses $\theta$, $([0, \theta \cdot 2), D \upharpoonright [0, \theta \cdot 2)) \cong \mathcal{W} \cdot (\omega^\omega \cdot 2)$. Since $\omega^\omega \equiv \omega^\omega \cdot 2$ in pure order, the Feferman–Vaught theorem for ordered sums of a fixed relational structure $\mathcal{W}$ gives $\mathcal{W} \cdot \omega^\omega \equiv \mathcal{W} \cdot (\omega^\omega \cdot 2)$ in $\mathcal{L}$. For any finite parameters $p_1 < \dots < p_r < \theta$, splitting at $p_r$ leaves isomorphic prefixes and tails $\mathcal{W}' + \mathcal{W} \cdot \omega^\omega \equiv \mathcal{W}' + \mathcal{W} \cdot (\omega^\omega \cdot 2)$. Hence $g : [0, \theta] \hookrightarrow_e [0, \theta \cdot 2]$ ($x \mapsto x$ below $\theta$, $\theta \mapsto \theta \cdot 2$) is elementary, putting $[\theta, x_1, \dots, x_{l-1}, \theta \cdot 2]/l \in D$ ($l \ge 2$).
4. **Death of $(\theta, \theta \cdot 2, \theta \cdot 3)$:**
   In $\mathrm{view}(D, \theta \cdot 3, \mathrm{true})$, $\theta \cdot 2 < \theta \cdot 3$ is interior, so $R(\theta \cdot 2)$ holds (witnessed by $[\theta, \theta + 1, \theta \cdot 2]/2$). In $\mathrm{view}(D, \theta \cdot 2, \mathrm{true})$, $R(\theta)$ is false by (1). Hence no elementary map sends $\theta \mapsto \theta \cdot 2$.
5. **Terminal-Wave Preemption (general):**
   The same argument applies to *any* nonterminal candidate with critical point $a$ and first image $b < c$: clipping $f$ to $[0, a] \to [0, b]$ witnesses $[a, a+1, b]/2 \in D$, making $R(b)$ visible in $\mathrm{view}(D, c, \mathrm{high})$. Elementarity forces $R(a)$ to hold in $\mathrm{view}(D, e, \mathrm{high})$ — and more sharply, for every $u < a$, the formula $\exists h > u\,\exists y\,\mathrm{row}([h, y, b], 2)$ holds at $b$ (witnessed by $h = a$), forcing $a$ to have **cofinally many** heads of $R$-rows with roof $a$ below $a$! This also rules out $a = \theta \cdot 2$ (whose only $R$-row head is $\theta$).

### 2. Referee Correction: `Sound` vs. `ClipClosed` (Carlson's Respecting Axiom)

Call `R : Data Ω` **clipping-closed** (`ClipClosed R`) if whenever `R xs l` is nonterminal (`l + 1 < |xs|`) with head `a` and first image `b = xs[l] < c`, every `[a, x, b]/2` (`a < x < b`) belongs to `R`.

- **Counterexample to "soundness alone implies `nonterminal_roof_bound`":**
  Set `R_nonterm = {([ρ, ρ·2, ρ·3], 1)}` on `Ordinal`. Both low views at `ρ·2` and `ρ·3` are empty (`EmptyRows`), and $f(x) = x$ ($x < \rho$), $f(\rho + \eta) = \rho \cdot 2 + \eta$ ($\eta \le \rho$) is pure-order elementary (since $\rho \equiv \rho \cdot 2$). Thus `R_nonterm` is `Sound`, yet violates `nonterminal_roof_bound` at $\rho \cdot 3 \ll \theta + \theta$. (Similarly, `{([ρ, ρ+1, ρ·2, ρ·2+1, ρ·3], 2)}` is `Sound` with a suitable row at $\rho \cdot 3$.)
- **Exact role of `ClipClosed`:** Under `Sound R ∧ ClipClosed R`, clipping a nonterminal witness *does* force the clipped step-2 rows into `R`, restoring `nonterminal_first_slots` and `nonterminal_roof_bound` verbatim. Since self-completeness (`S = Diag(S)`) implies `ClipClosed S`, the unique categoricity of self-complete `Sys` on $[0, \theta + \theta]$ stands without change.

## Concrete Next Question for Local Harness
- Since Terminal-Wave Preemption requires the critical point $a$ of any nonterminal fact in $D$ to have **cofinally many** heads of $R$-rows with roof $a$ below $a$, what is the least ordinal $a$ (above $\theta \cdot 2$) where $D$ has *multiple* (or cofinal) heads of terminal step-2 rows sharing the same roof $a$? (Check whether $\theta \cdot \omega$ or $\omega^{\omega \cdot 3}$ is the first such accumulation point.)
