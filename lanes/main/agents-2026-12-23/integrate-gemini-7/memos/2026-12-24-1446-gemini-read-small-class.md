# Second-Reader Audit: `measure-small-class/NOTE.md` (Row 29 of `BLOCKED-OPUS56.md`)

- **Date:** 2026-12-24
- **Target:** `lanes/main/BLOCKED-OPUS56.md` Row 29 (part of Row 21, Stage 3, one measure): independent second reading of `lanes/main/agents-2026-12-23/measure-small-class/NOTE.md`, Sections 1–4 (especially Step 3) and the waiting page texts in Section 7.
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1446-gemini-read-small-class.md`
- **Lean companion:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasSmallClassAudit.lean` (module `LogicUnity.CrossRepo.GeminiMeasSmallClassAudit`, compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, zero errors/warnings, zero `sorry`, zero `native_decide`).

## Verdict

**HOLDS.** The hand proof in `NOTE.md` Sections 1–4 that occurrence along $\omega$ (and listing minimal copies) is decidable for patterns with sums and one mover (`JPat` / `JCop`, one `σ : ℕ → ℕ`) is mathematically sound, with no fatal gaps. The waiting page texts in Section 7 match the live repository files verbatim (`OPEN-TARGETS.md:176`, `stage-3/EXPOSITION.md:140`, `ROADMAP.md:92`) and accurately state both the result and its grading (hand proof, Presburger arithmetic quoted).

Two minor unstated justifications—full undirected orbit closure ($\sigma$ and $\sigma^{-1}$) in Step 2, and finite-$a^*$ ordinal collapse for $x'_p < m_{i,p}$ in the minimal-copies loop—are documented explicitly below; both hold cleanly.

### Honest Scope Note (What Is Weaker Than It Looks)

- The **full end-to-end decidability theorem** (assembling Steps 1–4 into a `JCop` shrink and invoking Presburger's theorem) remains a **hand proof**.
- `GeminiMeasSmallClassAudit.lean` does **not** formalize Presburger's theorem or the full `JCop` shrinking pipeline end-to-end. Instead, it **Lean-checks** the exact load-bearing algebraic, order-theoretic, and syntactic mechanisms of Sections 1–3:
  1. Closure of partition-relations on `Option (Fin m ⊕ Fin m)` under existential composition over $\mathbb{N}$ and periodicity of $T^q$ in the finite monoid (`PartRel.comp_holds_iff`, `PartRel.pow1_periodic`), yielding uniform simultaneous shortening across all active orbits and exponents (`quietRun_shorten_uniform`).
  2. Structural decomposition of a strictly increasing `σ : ℕ → ℕ` into fixed seeds below the first non-fixed seed $f$ and fundamental domains $D_k = [\sigma^k f, \sigma^{k+1} f)$ (`strictMono_fixed_below`, `strictMono_domains_partition`), plus full-orbit renumbering preserving both $\sigma$-commutation and `Set.range σ` (`strictMono_full_orbit_finite_fixed`, `strictMono_full_orbit_infinite_renumber`).
  3. The exact linear characterization of extending a finite list of seed-image constraints to a `StrictMono` map `ℕ → ℕ` ("Movers on single terms", `exists_strictMono_extending_iff`).
  4. Exact preservation of the $> j_0$ part and lower-part update of `MainMeasCalc.norm (l ++ [j])` for the exponent decomposition $e = \omega^{j_0+1}\cdot a + \sum_{j=0}^{j_0} \omega^j c_j$ (`norm_append_singleton_of_dec`, `norm_append_singleton_hi`, `norm_append_singleton_lo`).
  5. Exact mover count of `GeminiMeasBothOmega.compilePat` (`compilePat_movs_length`).

---

## Claim-by-Claim Grading

| Claim (from `NOTE.md`) | Grade | Audit Notes |
| --- | --- | --- |
| **Sec. 1:** `compilePat S` has `1 + 4v + 9e` points and `1 + (#add) + 3(#mul)` movers; the 1-mover reduction hits `compilePat` only at 0 additions and 0 multiplications. | **Lean-checked** | Verified directly against `GeminiMeasBothOmega.compSize` (`1 + 4 * S.vars + 9 * S.eqs.length`, definitional) and `compilePat_movs_length` (`1 + countP isAddEq + 3 * countP isMulEq`). |
| **Sec. 2:** Every `JCop` condition (equalities, sums, `Ind`, mover `Fx σ x = y`, `<` via leading term `(s, e)`) decomposes pointwise across letters $c = (s, e)$, with addition happening only at $h(y)$ and $\sigma$ acting only on seed indices. | **Hand proof** | Verified directly against `RoadCrossRootMainMeasBothPat.lean` (`JPat`, `JCop`), `RoadCrossRootMainMeasExpMin.lean` (`Fx`), `RoadCrossRootMainMeasPatPt.lean` (`Ft`, `holds`), `RoadCrossRootMainMeasExpInd.lean` (`Ind`), and `RoadCrossRootMainMeasSumRec.lean` (`imul`). |
| **Sec. 3, Step 1:** Special letters (all $h(x)$, highest letter where $x_p \neq x_q$ for $p < q$, and a second letter of every non-indecomposable $x_p$ if one exists) number at most a computable $N$. Between neighbouring special letters, all conditions are pure equalities $x(c) = y(c)$ or $x(c) = 0$. | **Hand proof** | Sound. Because ordinal addition $z = x + y$ ($y \neq 0$) adds multiplicities *only* at the single special letter $h(y)$—copying $x(c)$ above $h(y)$ and $y(c)$ below $h(y)$—no additions occur between neighbouring special letters. Keeping a second letter for every non-indecomposable point also guarantees `¬Ind x'_p` survives Step 3. |
| **Sec. 3, Step 2:** Zeroing idle letter-orbits, keeping only seeds whose $\sigma$-orbit contains a special seed, and renumbering from $0$ preserves `JCop`, `StrictMono σ'`, `range σ'`, and gives $x' \le x$; if finitely many seeds remain, all are fixed and $\sigma'$ extends by the identity. | **Core lemmas Lean-checked; assembly hand proof** | `strictMono_fixed_below`, `strictMono_domains_partition`, `strictMono_full_orbit_finite_fixed`, and `strictMono_full_orbit_infinite_renumber` are Lean-checked. **Subtle point verified** below: `range σ'` preservation requires $S$ to be closed under *both* $\sigma$ and $\sigma^{-1}$. |
| **Sec. 3, Step 3:** Cutting $\mathbb{N}_{\ge f}$ into $D_i = [\sigma^i f, \sigma^{i+1} f)$ gives at most $2N$ busy domains; across any quiet run of length $q$, every active orbit and every exponent sees the same partition-relation $T$ on `Option (Fin m ⊕ Fin m)`, so $T^q = T^{q'}$ for a computable $q' \le \min(q, M)$ simultaneously for all orbits and exponents, with $x' \le x$. | **Core lemmas Lean-checked; assembly hand proof** | `PartRel.comp_holds_iff`, `PartRel.pow1_periodic`, and `quietRun_shorten_uniform` are Lean-checked. Boundary and $x' \le x$ checks are verified in detail below. |
| **Sec. 3, Step 4:** Splitting exponents at $j_0 = \max j$ into $e = \omega^{j_0+1}\cdot a + \sum_{j=0}^{j_0} \omega^j c_j$ turns `JCop` on the bounded seed set into an existential Presburger formula; decidability follows from Presburger's theorem. | **Exponent normal form Lean-checked; Presburger reduction & decision hand proof** | `norm_append_singleton_of_dec`, `norm_append_singleton_hi`, and `norm_append_singleton_lo` are Lean-checked against `MainMeasCalc.norm` / `MainMeasCalc.Dec`. Presburger's theorem is quoted. |
| **Sec. 3 (Minimal copies):** Iteratively searching for a copy below none of $m_1, \dots, m_k$ in Presburger arithmetic terminates by Dickson's lemma / wqo and lists all minimal copies (hence decides whether a least copy exists). | **Hand proof** | Sound. **Subtle point verified** below: why comparing unknown ordinal quotients $a_u$ against fixed $m_i$ remains a Presburger condition over $\mathbb{N}$. |
| **Sec. 3 (Movers on single terms):** Extending a finite partial map $s \mapsto \bar{s}$ to `StrictMono σ : ℕ → ℕ` is equivalent to $s \le \bar{s}$, functionality, and $t - s \le \bar{t} - \bar{s}$ for $s < t$. | **Lean-checked** | Proved in `exists_strictMono_extending_iff` (both directions, no extra hypotheses). |
| **Sec. 3 (Two-mover obstruction):** Steps 1, 2, 4 do not use the one-mover restriction, whereas Step 3 breaks because $D_i$ fits $\sigma$ and not a second map $\tau$, and an orbit under two maps is no longer a line. | **Hand proof** | Sound diagnosis of why the proof does not extend directly to two movers or `compilePat`. |
| **Sec. 4 (`scratch/shrink.py`):** 10,300 random copies tested; no fact changed, no point went up; longest quiet run had 10 domains and 1–2 always sufficed (for $j = 0$, natural exponents). | **Empirical sanity check** | Script inspected in full (`scratch/shrink.py`, 178 lines); faithfully implements Steps 2–3 as a sanity check (not cited as proof). |
| **Sec. 7 (Waiting page texts):** Proposed edits to `OPEN-TARGETS.md`, `stage-3/EXPOSITION.md`, `ROADMAP.md`, and `BLOCKED-OPUS56.md`. | **Verified against live repo** | All three "Old" excerpts match the current repo verbatim (`OPEN-TARGETS.md:176`, `stage-3/EXPOSITION.md:140`, `ROADMAP.md:92`); all four "New" texts accurately reflect the result and its hand-proof status. |

---

## Detailed Audit of Step 3 and Subtle Points

### 1. Step 2: Why Full-Orbit ($\sigma$ and $\sigma^{-1}$) Closure Is Required for `range(σ')`

In `RoadCrossRootMainMeasExpMin.lean`, `Fx σ x = y` enforces both $y(\sigma s, e) = x(s, e)$ and $y(c, e) = 0$ for every $c \notin \text{range}(\sigma)$. When restricting to a surviving seed set $S \subseteq \mathbb{N}$ and renumbering via the unique order isomorphism $\varphi : \mathbb{N} \simeq_o S$ (in the infinite case), the induced mover $\sigma'(k) = \varphi^{-1}(\sigma(\varphi(k)))$ satisfies
$$k \in \text{range}(\sigma') \iff \varphi(k) \in \text{range}(\sigma)$$
precisely because $S$ is closed under **both** $\sigma$ and $\sigma^{-1}$ (full undirected orbits: $t \in S \iff \sigma(t) \in S$). Forward closure alone would fail on a seed $\varphi(k) = \sigma(t)$ with $t \notin S$: $y(\varphi(k), e)$ could be nonzero while $k \notin \text{range}(\sigma')$ would force $y'(k, e) = 0$. Keeping full undirected orbits prevents this (`strictMono_full_orbit_infinite_renumber`). In the finite case, every seed in $S$ must be fixed by $\sigma$, so extending $\sigma'$ by the identity preserves `StrictMono` and `range` (`strictMono_full_orbit_finite_fixed`).

### 2. Step 3: Exact Partition-Relations, Uniformity, Last-Busy-Domain Boundary, and $x' \le x$

- **Why $T$ is an exact partition-relation (no additions):** As `NOTE.md` emphasizes, ordinal addition $z = x + y$ ($y \neq 0$) only adds multiplicities at the single special letter $h(y)$; above $h(y)$ it enforces $z(c) = x(c)$, and below $h(y)$ it enforces $z(c) = y(c)$. Therefore, between any two neighbouring special letters, every constraint across a quiet domain step $D_k \to D_{k+1}$ is strictly a coordinate equality ($v_p = v_q$, $w_b = v_a$) or a zero constraint ($v_p = 0$). Representing $0$ by `none` in `Option (Fin m ⊕ Fin m)`, each step is an exact equivalence relation (`PartRel m`).
- **Closure under composition and uniform periodicity:** `PartRel.comp_holds_iff` proves that existential composition $\exists z : \text{Fin } m \to \mathbb{N},\ P_1(u, z) \land P_2(z, w)$ is exact in `PartRel m`, and `PartRel.pow1_periodic` proves periodicity of $T^q$ for $q \ge 1$ in the finite monoid `PartRel m`. Consequently, `quietRun_shorten_uniform` proves that any run of length $q \ge 1$ can be replaced by a single length $1 \le q' \le \min(q, |\text{PartRel } m|)$ such that for *every* active orbit and *every* exponent simultaneously, $(u, w)$ is connected by a length-$q$ $T$-chain iff it is connected by a length-$q'$ $T$-chain.
- **Order of active orbits across domains:** Because $\sigma$ is strictly increasing, the relative order of active orbits within $D_k$ is identical in every quiet domain $D_k$ of the run, so no ordering between letters in different active orbits changes when the run is shortened.
- **Last busy domain boundary:** Above the last busy domain $D_{\text{last}}$, every domain is quiet and contains no special letters (in particular no $h(x_p)$). Hence every point $x_p$ vanishes identically on all $D_k$ with $k > \text{last}$. If $(a, b) \in \text{movs}$ and $x_a(s, e) > 0$ for some $s \in D_{\text{last}}$, then $x_b(\sigma s, e) = x_a(s, e) > 0$ with $\sigma s \in D_{\text{last}+1}$, contradicting that $h(x_b)$ is special and lies in $\le D_{\text{last}}$. Thus $x_a = 0$ on $D_{\text{last}}$ automatically, and truncating above $D_{\text{last}}$ preserves all mover facts cleanly.
- **Pointwise monotonicity ($x' \le x$):** Consider any point $x_p$:
  - If $h(x_p)$ lies in or below $D_{k_0}$ (the busy domain before a shortened quiet run), then $x_p = 0$ on all domains $> k_0$, so $p$ is constrained to $0$ throughout the quiet run and $x'_p = x_p$.
  - If $h(x_p)$ lies in $D_{k_1}$ or later, shortening the quiet run from $q$ to $q' < q$ removes $(q - q') \cdot |O_{\text{active}}| \ge 1$ seeds strictly below $h(x_p)$ (note $|O_{\text{active}}| \ge 1$ because $O_{\text{active}}$ always contains the orbit of $f$, the first non-fixed seed). Hence the seed of $h(x'_p)$ is strictly smaller than the seed of $h(x_p)$, giving $h(x'_p) < h(x_p)$ and therefore $x'_p < x_p$.
- **Non-indecomposability preservation:** Because Step 1 includes a second letter of every non-indecomposable point (whenever one exists) among the special letters, both the leading letter and that second letter lie in busy/fixed/`none` slots and retain nonzero values after Steps 2 and 3, so `¬Ind x'_p` is preserved.

### 3. Step 4 & Minimal Copies: Finite-$a^*$ Collapse for $x'_p < m_{i,p}$

In Step 4, splitting each exponent at $j_0 = \max j$ as $e = \omega^{j_0+1}\cdot a + \sum_{j=0}^{j_0} \omega^j c_j$ leaves the $> j_0$ part untouched by $+ \omega^j$ (`norm_append_singleton_hi`) and updates the $\le j_0$ coefficients by keeping $i > j$, incrementing $j$, and zeroing $i < j$ (`norm_append_singleton_lo`).

In the minimal-copies loop, we ask Presburger arithmetic for a bounded-shape copy $x'$ such that for each previously found copy $m_i$, there is some coordinate $p$ with $x'_p < m_{i,p}$. One subtle point left implicit in `NOTE.md` is why comparing an unknown ordinal quotient $a_u$ (from $e_u = \omega^{j_0+1}\cdot a_u + \dots$) against the fixed exponents of $m_i$ can still be expressed over $a_u \in \mathbb{N}$:
- Every previously found $m_i$ was itself produced by the Step 4 Presburger solver, so its exponents have finite quotients $a^* \in \mathbb{N}$ above $\omega^{j_0+1}$.
- Let $A = \max a^*$ across all $m_1, \dots, m_k$. For any copy $x'$ whose quotients $a_u$ are arbitrary ordinals, every $a_u \le A$ is already in $\mathbb{N}$, and the finitely many distinct ordinals $a_u > A$ can be order-collapsed into $\mathbb{N}_{> A}$ without changing any order comparison among the $e_u$ or against any exponent of any $m_i$.
- (Even if arbitrary fixed $m_i$ with higher degree were supplied externally, raising $j_0$ to $\max(j_0, \max \deg(m_i))$ puts all exponents of $m_i$ below $\omega^{j_0+1}$, i.e. $a^* = 0$.)

Thus the minimal-copies Presburger encoding is completely sound.

---

## Verbatim `#print axioms` Output

Command run:
```
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasSmallClassAudit.lean
```

Output (exit 0, zero errors, zero warnings):
```
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.PartRel.comp_holds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.PartRel.pow1_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.quietRun_shorten_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_fixed_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_domains_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_full_orbit_finite_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.strictMono_full_orbit_infinite_renumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.exists_strictMono_extending_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.norm_append_singleton_of_dec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.norm_append_singleton_hi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.norm_append_singleton_lo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassAudit.compilePat_movs_length' depends on axioms: [propext, Quot.sound]
```
