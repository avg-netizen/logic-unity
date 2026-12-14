# I1 component 12 — Qi's f versus Laver's F, through self-application (draft)

Date 2026-12-14. Lane: component 12 of `I1-PROGRAMME.md` (front 6), Candidate A.
Grades: **PROVED** = kernel-checked in `lean/LogicUnity/CrossRepo/LaverFBridge.lean`
(standard axioms only; no `sorry`; `decide +kernel` only on concrete finite tables);
**EXECUTED** = `tracks/A-reflection-algebra/code/i1_laver_f_bridge.py` →
`results/i1_laver_f_bridge.json` (sanity check only); **LITERATURE (read)** = read in the local sources
(Dougherty–Jech `sources/dougherty-jech-1997-arxiv-math9209202.txt` §§3–5, 7–10; Qi
`sources/qi-notes-on-laver-tables-arxiv-2501.06733-source.tex` §§1–3); **CONJECTURE** =
not proved. No novelty or priority claims are made: everything in §1 is the literature,
and the Lean results in §3 formalize short arguments that are already in Qi and in
Dougherty–Jech.

## Summary

1. Qi's `f(p,m)` and Laver's `F(k)` count the same kind of thing at different strengths.
   `F(k)` is the exact number of critical points below `κ_k`. `2^f(p,m)` is a *lower bound*
   on the critical points below the top of any realization of `p`. `f` is a syntactic
   recursion on patterns. It mentions no embedding. Its totality is a termination fact.
   `F` total is a Π⁰₂ existence statement: every `u_k` is nonzero in some finite table.
2. The finite tables `A_n` satisfy the self-application laws on their decided part
   (PROVED by `decide` for `n ≤ 5`; one-line sanity check in §2). They are
   finite-horizon embedding algebras unconditionally, so the content of `F` is how far the
   horizon reaches, not whether such algebras exist.
3. All of the growth comes from the application closure. If a pattern's rows are realized
   by bare strictly increasing maps, Qi's first successor pattern is realized with
   `θ₄ = 4`. Inside any Dougherty–Jech embedding algebra on ℕ it forces `θ₄ ≥ θ₀ + 256`.
   In the same way, no element of any embedding algebra on ℕ acts as the successor map
   (PROVED).
4. Minimal self-applicative extension: label each row with a one-generator term, interpret
   it in the tables, and lift Qi's semantic order (his Def. 2.28) to terms. For the actual
   Laver tables, at every level, this order is well-founded **iff** every term is nonzero
   at some level. That is Dougherty–Jech 4.4(vi), so rank existence for the extension
   gives `∀k ∃n [u_k]_n ≠ 0` (PROVED; the converse is DJ 4.4 (vii)⇒(vi), LITERATURE). The
   well-foundedness on terms already known to have a level holds unconditionally (PROVED).
   So all the strength of `F` lies in the totality of the level, not in any
   well-foundedness.

## 1. What f and F count, and what is known to imply what

**Laver's F (LITERATURE, read).** Dougherty–Jech §9, proof of Thm 9.1:
`F(n) = max{m : [u_n]_m = 0}`, with `u_0 = 1` and `u_{n+1} = 1·u_n` evaluated in
`A_m = {0,…,2^m−1}` (0 is the identity). In the embedding algebra of §7 every natural number
is a critical point (`γ_k = k`, Thm 8.1/Prop 8.3) and `F(n) = e_1^n(0) = κ_n`. So `F(n)` is
"the number of critical points below `κ_n`". Qi §1 defines `F(n)` by `γ_{F(n)} = κ_n`,
where `γ_i` enumerates crit*(j), the critical points of `Iter(j)` (application *and*
composition). The two definitions agree: composition adds no critical point, because
`cr(a∘b) = min(cr a, cr b)` (DJ Prop 5.4(3)), and modulo `≡_{γ_n}` every composition is an
application word (DJ Prop 8.4).

**Qi's f (LITERATURE, read; Lean `QiEvaluator.Computes`/`eval`).** Qi Def. 2.24
(`def:the_f_function`) is a partial recursive function on pairs (blp `p`, `m > 0`):

| case | value |
|---|---|
| zero | `m·2^m` |
| not copyable | `f(p.del, m)` |
| successor | `(x ↦ f(p.del, x))^{2^m}(m)` |
| limit | `f(p.E(m), m)` |
| transient | `f(p.M, m)` |

What it means is Qi Thm 2.25 (`thm:f_is_lower_bound`): if `P` realizes `p` with
`(θ₀,θ₁,θ₂)` `m`-lined, then `(θ₀,θ₁,θ_last)` is `f(p,m)`-lined. By Lemma 2.5 (Dougherty;
LIN of A-R04, `ProofsLIN.lin_crit`), `[θ₀,θ_last)` then contains at least `2^f(p,m)`
critical points. So `f` is log₂ of a lower bound on a critical-point count, valid for every
realization. `F` is an exact count below a specific point, `κ_n`. The link between them is
Qi Cor. `cor:F-lower-bound-BO`, `F(n+3) > f(p_BO, n)`. It is obtained by realizing `p_BO`
below `κ_{n+3}`.

**Known implications.**

| Implication | Source | Grade |
|---|---|---|
| `F` total ⇔ `A_∞` free ⇔ `∀k ∃n [u_k]_n ≠ 0` ⇔ every word is nonzero at some level ⇔ `<_L` irreflexive on `A_∞` | DJ Thm 4.4, provable in PRA | LITERATURE |
| `A_∞` free ⇔ a nontrivial embedding algebra on ω exists | DJ Thm 5.2 (§§6–8), PRA | LITERATURE |
| PRA ⊬ `F` total; functions provably total in PRA + "A_∞ free" lie below some `F_m` | DJ Thm 9.1, Prop 9.2 | LITERATURE |
| I3 ⇒ `A_∞` free; `∀n` n-huge ⇒ `F` total; k-huge ⇒ `∃n [u_k]_n ≠ 0` | DJ §9 after Thm 9.1 (Laver) | LITERATURE |
| I3 ⇒ `f` total | Qi Remark 2.26 (`rmk:f_is_total`): Thm 2.25 plus "every blp has a realization with any `m`", the latter from a cited fact of Dougherty | LITERATURE (the realizability step is cited, not proved, in Qi) |
| `A_∞` free ⇒ Thm 2.25 holds in the canonical algebra ⇒ `F` eventually dominates every PA-provably total function | A-R04 Theorem Q (LIN + FLS replace the two I3-specific lemmas) | repo, paper |
| rank existence (`∀ P, Valid P → Ranked P`) ⇒ `f` total | `QiEvaluator.qi_total_of_general_i1`, `eval_total_of_general_i1` | Lean (in repo) |
| `∀n` n-iterable ⇒ rank existence ∧ `f` total | G31 + powerset-free supplier | repo, paper |
| `f` total ⇒ `F` total | the classical route needs application of graphs; the Scott obstruction applies to virtual maps in L (G36) | **open** |
| `F` total ⇒ `f` total | follows from Theorem Q if every valid blp has a realization (with every `m`) in the canonical two-sorted algebra; that realizability is not established | **open** (conditional route) |

There is no inference in either direction between "f total" and "F total" at present.
`F` total is Π⁰₂, so it is absolute between V and L. The obstruction between the two is
therefore algebraic, not set-theoretic. This agrees with the Gemini memo.

## 2. Computation in the actual tables (EXECUTED)

Computation was kept to a quick sanity check, at the user's direction (no scaling or
enumeration).

Model used: element `a` of `A_n` (`1 ≤ a < 2^n`) stands for the left power `j_a`. Then
`cr(a) = v₂(a)` (DJ Prop 8.3), and `act(a,k) = v₂(a ⋆_n 2^k)` whenever
`a ⋆_n 2^k ≠ 2^n` (DJ §7, `e_a(k) = s(a·2^k)`). Otherwise the action is undecided
(`≥ n`). On the decided part, `A_n` is an exact finite-horizon piece of the canonical
embedding algebra.

Sanity note (EXECUTED in seconds; `results/i1_laver_f_bridge.json`): for `n ≤ 8`, the laws
`cr(a⋆b) = act(a, cr b)` (with `a⋆b = 0` exactly when that action is undecided),
`act(a⋆b, act(a,k)) = act(a, act(b,k))`, "the critical point is the least moved point"
and FLS have no violations. `F(0..3) = 0,1,2,4` and `[u_4]_n = 0` for `n ≤ 16`. "The
generator's critical sequence has `k+1` decided terms in `A_n`" holds iff
`[u_k]_n ≠ 0`. The zero blp with `m = 1` is realized in `A_8` with least span exactly
`4 = 2^f(zero,1)`: Qi's bound is attained.

## 3. Self-application: what it carries, where Qi's patterns fall short, and the extension

### 3.1 All of the growth comes from the application closure (PROVED)

Everything below is stated for the repo's `TrackA.EmbeddingAlgebra` (DJ Def. 5.1 on a
well-order, with the action law built in).

- `linedC_transport`, `linedC_append`, `lined_composition` (Qi Lemma 2.3),
  `lined_aaab` (Qi Lemma 2.4 = the clause `f(zero,m) = m·2^m`). These prove Qi's
  linedness calculus from `crit_app`, `act_app` and `crit_fix` alone.
- `kappa_lined`: in every embedding algebra, `(κ₀, κ₁, κ_{n+1})` is `n`-lined. The
  witnesses are `(j·j)^i·j`, built by application only (Qi Lemma 3.4). `kappa_many_crit`
  gives `2^n` critical points in `[κ₀, κ_{n+1})` on any well-order. `kappa_bound_nat`
  gives `κ₀ + 2^n ≤ κ_{n+1}` on ℕ, which is `F(n+1) ≥ 2^n` in the canonical algebra.
  `crit_uWord`: `crit u_k = κ_k`.
- `no_succ_element`: no element of any embedding algebra on ℕ acts as `x ↦ x+1`. The
  bare critical-sequence pattern `0 ↦ 1 ↦ 2 ↦ 3` can be realized by a map but not inside an
  algebra.
- `P1Realization.lined8` / `.span`: Qi's successor pattern
  `p₁ = (0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2` with `m = 1`, realized in any embedding
  algebra, has `(θ₀,θ₁,θ₄)` 8-lined. On ℕ this gives `θ₀ + 256 ≤ θ₄`; `f(p₁,1) = 8`
  (QiEvaluator test `eval 2 (base ++ [([0,1,2,3,4],2)]) 1 = some 8`). The witnesses are
  explicit: `h = j₃·j₁ : θ₂ ↦ θ₃ ↦ θ₄` and `k = h·j₂ : θ₀ ↦ θ₁ ↦ θ₃ ↦ θ₄`.
  `p1_bare_realization`: the same rows are realized with `θ_i = i` by the maps `succ`,
  `succ`, `+2`, which have the right critical points but no application.

Reading: a Qi pattern on its own constrains only the *actions* of its rows. Without an
application operation it constrains nothing that grows. Theorem 2.25 is a theorem about
realizations inside an application-closed family. Qi gets that family from `Iter(j)`
under I3; A-R04 gets it from the canonical algebra under `A_∞` free.

### 3.2 Where Qi's patterns fall short of encoding a·b

PROVED (`rowActs_app`, general Lemma 2.8): if `b` acts as any row `xs` with step `ℓ`,
then `a·b` acts as `a[xs]` with step `ℓ`. That is the only application law a realization
records.
Qi's patterns already encode `a·b` *on named points*: `ap(s,t,ℓ)` is Lemma 2.8,
`cr(a·b) = a(cr b)`, `(a·b)(a γ) = a(b γ)`, restricted to the named cardinals. Copying
applies the last row to a block of earlier rows. The exact shortfalls are:

1. **Partiality of `ap`.** `ap` is undefined when `b` has a named point above
   `t_{−ℓ−1}` (no name for its image under `a`) or in `[t₁, t_{−ℓ−2})` outside `t`
   (unnamed preimage). The table (or the algebra) always contains `a·b`. The pattern simply has no name for the
   needed points.
2. **No row identity.** A row is realized by *some* element, not by a named one. The
   pattern records only finitely many values of that element. A product with another row
   is therefore determined on the named points only where `ap` is defined.
3. **No generator and no level.** No row is tied to the generator `j`, and a realization
   is never required to sit below a finite horizon. `F` is about the generator's critical
   sequence and the first table level that separates `u_k` from 0.
4. **The last cardinal comes from outside.** Qi's induction (Def. 2.28) orders
   realizations by their last cardinal, an ordinal that I3 (or G31's ordinal-level
   suppliers) provides. In table terms that ordinal is the level of the last row's term.
   Whether that level exists is exactly the `F` question.

### 3.3 The minimal extension and the bridge theorem (PROVED)

**Definition (term-labelled patterns).** Label each row of a pattern with a
one-generator term. Interpret the pattern in the tables `A_n`. Order term-labelled
patterns through their last terms by Qi's Def. 2.28: `x ≺ y` holds if `x` is nonzero at a
level where `y` is still zero (a smaller last cardinal), or if `x` and `y` have the same
nonzero levels and `x = y·c` in `A_∞` (the last embedding of `x` is an application of
that of `y`). This adds exactly items 2–4 of §3.2: row identity through terms, the
generator, and levels. Item 1 becomes moot, because terms close under application.

In Lean (`LevelSystem`, `Prec`, instance `laverLevels`) the order is built on the general
Laver tables `Proofs.III25.value (2^n)` for every `n`. Only formula (3.2′)
(`value_range`, i.e. FLS) and the projection homomorphism (`dyadic_projection`) are used;
left-distributivity is not.

- `wf_on_leveled`: on terms that already have a nonzero level, `≺` is well-founded,
  unconditionally (FLS: `a ⋆ b > a` unless `a ⋆ b = 0`).
- `laver_wf_iff`: `WellFounded ≺ ↔ ∀ t ∃ n, [t]_n ≠ 0`, i.e. DJ 4.4(vi). (⇒) A term that
  is zero at every level is `≺`-below itself, because `t = t·t`.
- `laver_F_total_of_wf`: `WellFounded ≺ → ∀k ∃n [u_k]_n ≠ 0`, i.e. `F` total.
  Converse: DJ 4.4 (vii)⇒(vi) gives `F` total ⇒ well-founded (LITERATURE; not formalized).

**Test of the question in the brief.** Rank existence for the self-applicative extension
does imply `∀k ∃n [u_k]_n ≠ 0`, and in fact it is *equivalent* to it. It is a reformulation
of `F` total, not a weaker hypothesis. The equivalence also shows where the strength
sits. Well-foundedness over leveled terms is free (PRA, FLS). The only obstruction is a
term without a level, which forms a reflexive point. So rank existence for an extension
implies `F` total only if its field includes terms whose levels are not yet known.

**Consequence for Candidate A (CONJECTURE, stated as a target).** Candidate A's rank
existence is a syntactic well-foundedness over blps that carry no levels. A bridge
`rank existence ⇒ F total` would therefore need a *level supplier*: a construction that,
from Candidate A ranks (or from the G31 realizations), produces for each `k` a finite table
level separating `u_k` from 0. Equivalently, it would need a map from term-labelled
patterns to blps under which the descent `≺` is simulated by `del/M/E` steps. One concrete
form: every `≺`-descending chain of terms with *no* level would map to an infinite
descending chain of valid blps. This lane did not construct such a map. G36 identifies why
the classical route does not supply it: virtual maps cannot be applied to each other's
graphs. The Gemini memo's "bounded finite-horizon embedding algebra" is what the tables
`A_n` already are, unconditionally (§2). Finite-horizon algebras therefore exist at every
horizon in PRA. What `F` needs is that the horizon reaches `κ_k`.

## 4. Files

- `lean/LogicUnity/CrossRepo/LaverFBridge.lean` (new; `lake build
  LogicUnity.CrossRepo.LaverFBridge` succeeds; axioms: `propext`, `Classical.choice`,
  `Quot.sound` only).
- `tracks/A-reflection-algebra/code/i1_laver_f_bridge.py` (new, sanity-check helper;
  imports `embedding_algebra.rows` and `blp`).
- `tracks/A-reflection-algebra/results/i1_laver_f_bridge.json` (new, small-n sanity output).

Not touched: DeepRequests valuation, small-Veblen comparison, reflection
certificates/diagrams.
