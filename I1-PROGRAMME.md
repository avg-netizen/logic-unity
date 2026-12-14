# What "the general I-1 programme" means here

Written 2026-12-14 at the user's request (revised 2026-12-14 to remove residual Qi/`Sys` narrowing), so that every agent reads the phrase the same way. **Read this before working on anything labelled I-1.**

## 1. The meaning

When the user says **"general I-1"**, **"the full I-1"**, or **"the general I-1 programme"**, they mean **Carlson's original programme** (together with Wilken's continuation and `CHARTER.md` Track A's unifying goal), not any single Lean predicate or candidate syntax in this repository.

Carlson, *Patterns of resemblance of order 2* (APAL 2009), introduction (`projects/inverse/logic-lineages/timothy-j-carlson/text/2009-patterns-of-resemblance-of-order-2.txt`):

> This paper continues the investigation into the patterns formed by embeddings between initial segments of structures on the ordinals. The goals are twofold: to eventually find an ultrafinestructure for large cardinal axioms based on embeddings and to derive computable well orderings which can be used for proof theoretic analysis.

Lineages register (`projects/inverse/logic-lineages/OPEN-PROBLEMS.md`, `claude-thread/ROUNDS-2026-11-17/A/R10-I-1.md`): extend patterns of resemblance (finite isomorphism types of $\Sigma_n$-elementarity on the ordinals, over pure order or arithmetic base structures $R_0$) to patterns coding *embeddings that move ordinals*, so as to obtain computable notation systems and combinatorial principles mirroring **the large-cardinal hierarchy** and complementing inner model theory. The register records the residual as: a recursive finite-pattern calculus, recognition and the core, iteration and comparison, and a notation system spanning the intended large-cardinal hierarchy.

Primary source context:
- Carlson, *Patterns of resemblance of order 2* (2009); *Categoricity for patterns of order 2* (2011); *Ranked $\beta$-calculi I* (2006).
- Wilken, *Pure patterns of order 2* (2018); *Pure $\Sigma_2$-elementarity beyond the core* (2021) — highlighting **isominimal realizations**, **coverings**, **descriptive normal forms / tracking chains**, **well-quasi-orderedness (WQO)**, and **concrete mathematical incompleteness** (generalizing Kruskal's theorem).
- `CHARTER.md` Track A — finding the **functorial / categorical "reflection algebra"** unifying patterns of resemblance, idempotent ultrafilters, Laver tables / free left-distributive algebras, and dilators/ptykes (Girard–Freund).

## 2. What it does NOT mean (anti-capture rule)

1. **Not `general_i1`:** The Lean predicate `general_i1` (`∀ P, Valid P → Ranked P`: every valid basic Laver pattern of Qi has a rank) is **one narrow component** — well-foundedness of one candidate calculus. Proving it does not settle I-1. In new notes and commits, call it **"rank existence"** (for Qi's BLPs) and reserve **"general I-1"** for the programme.
2. **Not exclusively Qi's BLPs or `Sys`/`ImageSys`:** Qi's basic Laver patterns and Dot's `ReflectionCertificates` (`Sys`/`ImageSys`) are **Candidate A** — one concrete formalization aimed at the rank-into-rank (`I3`) end of the hierarchy. They are **not** the definition of Carlson's core. If Candidate A encounters structural obstructions (such as having no largest reflection system or pure-order undefinability), treat that as evidence about *Candidate A* and ask whether an enriched base structure (arithmetic $R_0$), a lower moving-ordinal level (measurable / $o(\kappa)$ / extender-mouse patterns), or a different combinatorial formalism (coverings / isominimality / functorial reflection) is the right vehicle.

## Priority (user, 2026-12-14)

**Candidate A (Qi's basic Laver patterns, with the reflection certificates built on them) is the focus, as long as it keeps making progress.** The Laver-table similarity is what all of this repository's I-1 work is built on; advance the programme's components *through* Candidate A where possible (its core, comparison, coverings/WQO, calibration on both sides, categoricity, the bridge to Laver's F).

**Broad sweeps of the other regimes (section 3) are welcome** as a source of fresh ideas and connections: short surveys, known results, analogies that suggest a lemma or a construction for Candidate A. **Translating existing Candidate A work into a new formalism is not wanted** unless it is clearly likely to break a block Candidate A is stuck on; then name the block, say why the translation would break it, and get the user's go-ahead first. If Candidate A stops making progress, say so to the user rather than switching focus silently.

**Method (user, 2026-12-14):** look for general laws and prove them in Lean. Brute force, enumeration and computation of particular cases are allowed only with a clear target and a halting condition (a specific statement to check or a specific object to find, with a known stopping point); not open-ended searches, censuses or scale-ups where it is unknown whether any result will come out.

## 3. The ladder of regimes

Carlson's programme spans a **hierarchy**, not a single leap from $R_2$ to `I3`:

1. **Base structure axis ($R_0$):** pure order patterns ($\le, \le_1, \dots$) vs. arithmetic patterns ($0, +, \le$, closed substructures, additive indecomposability). In Carlson (2009, 2011), arithmetic structure is central to cores and categoricity.
2. **Higher non-moving orders:** $R_1, R_2 \to R_3, R_n$ ($\Sigma_n$-elementarity, and Wilken's work "beyond the core").
3. **Lower moving-ordinal large cardinals (inner-model-theoretic regime):** first measurable ($L[U]$), Mitchell order $o(\kappa)$, strong, Woodin, supercompact, extender/mouse fine-structure patterns.
4. **Rank-into-rank regime (`I3` / `I2`):** elementary embeddings $j : V_\lambda \to V_\lambda$, Laver tables / free left-distributive algebras, Qi's BLPs (Candidate A).

## 4. The components, and where they stand

Existing entries retain their cited milestones. R_n correspondence updated at `0f581e1` (2026-12-14); see the [semantic-reduct continuation](tracks/A-reflection-algebra/notes/I1-RN-REDUCT-CHECKPOINT.md), following the [first correspondence checkpoint](tracks/A-reflection-algebra/notes/I1-RN-CORRESPONDENCE-CHECKPOINT.md) at `d951d70`. Grades: `Lean` = kernel-checked here (standard axioms, no `sorry`/`native_decide`); `paper` = argument in a note, not formalized; `open` = no substantive result. Update this table when a component moves, citing commit and note.

| # | Component (Carlson / Wilken / Charter sense) | State | Grade |
|---|---|---|---|
| 1 | **Formalisms of embedding patterns across the hierarchy** (pure & arithmetic $R_0$; $R_3/R_n$; measurable/$o(\kappa)$/extender-mouse; `I3`) | **Candidate A (`I3` end):** Qi's basic Laver patterns (finite rank-into-rank configurations) and reflection systems (`ReflectionCertificates*.lean`, `ReflectionCompletion.lean`: `Sys`, `ImageSys`; countable full-diagram condensation `DiagramVirtual.exists_countable_exact`). **Higher non-moving ($R_3/R_n$):** the existing `presents` semantics now supports general finite signed-diagram reflection and arbitrary finite-chain caps (`RnFiniteDiagramCap`, `d951d70`, Lean). **Pure R₁/R₂ interface (`0f581e1`, Lean):** the first row of every pure-R₁ presentation equals the calculator's semantic relation; pure-R₂ row 1 agrees through any first-target threshold; when it is attained, each earlier source's reach is exactly its pure-R₁ reach restricted to that threshold. No higher recursive finite calculus or general correspondence with Candidate A is built. **Intermediate moving cardinals (measurable beyond $L[U]$, $o(\kappa)$, Woodin, extenders):** no formalism built here yet. **Arithmetic $R_0$ diagnostic, not a separate work lane:** ordinal addition as an unmasked graph; exact [arithmetic first waves](tracks/A-reflection-algebra/notes/I1-ARITHMETIC-FIRST-WAVES.md) (`898a933`, paper, with the principal-point obstruction checked in Lean). | Lean (Candidate A and general R_n semantic laws); Lean + paper (arithmetic first fragment); open (remaining calculi/correspondences) |
| 2 | **Reconstruction of embeddings from finite patterns** | Arity 3 is the least arity at which finite-arity powerset maps determine an elementary embedding; arity 2 fails at a measurable; full agreement in $L[U]$ (`logic-lineages`, `notes/opus-wind-down-review-2026-11-18.md`). No reconstruction yet for extender sequences / higher mice. | hand proof, root-reviewed |
| 3 | **Core, isominimal realizations, coverings, and recursive calculus** | For **Candidate A**: Qi validity is decidable; realized under `I3` (Qi); per-tape length $L$ realized on paper from virtually $(L+1)$-huge\* (`I1-G31-MASTER-PROOF.md`) and lowered to **ordinary $(L+1)$-iterability** in powerset-free `ZFC⁻` (`I1-G31-POWERSET-FREE-SUPPLIER.md`, consistent with $V = L$, below $0^\#$); in Lean ZFC: countable clean two-leaf (`CleanTwoLeafZFC.exists_countable_clean_twoLeaf_cert`) and wide clean ribbons (`ranked_evenRibbon`). The [canonical first waves](tracks/A-reflection-algebra/notes/I1-CANONICAL-FINITE-WAVES.md) (`4b93d4b`) give exact terminal realization, a finite signed solver and pointwise least realizations on that initial segment; the smaller Lean lemmas and solver acceptance are checked, while the whole core classification is on paper. **R_n finite wrapping family (`0f581e1`, Lean):** full induced relation signatures have the same least top under arbitrary finite ordinary wrapping, conditional on explicit pair and ancestor suppliers; pointwise isominimality is not proved. **Still missing beyond those fragments:** Carlson's actual core machinery — **isominimal realizations** (unique pointwise-minimal embeddings under $\le_{\mathrm{pw}}$), **coverings** between finite patterns, **descriptive normal forms / tracking chains**, and a recursive characterization of the core. | partial (Candidate A); open (core/isominimality/coverings) |
| 4 | **Well-foundedness of the induced ordering** (for Candidate A, rank existence `general_i1`) | For **Candidate A**: proved in ZFC (Lean) for `p_BO`, native starters (including unbounded native families with genuine high `M` insertions, `d037840`), `Covered`, short patterns, wide clean ribbons, and other families. Open in ZFC in general; follows on paper from `∀ n, n-iterable` (G31 + powerset-free supplier; internal referee `I1-G37-REFEREE-VERDICT.md`: pass with explicit rank-graph witness fix checked in `ReflectionRankAnchor.lean`, no outside review). Failure reduced to one deterministic bad spine (`RawMinimalBadSpine`, `I1-FIRST-BAD-PERMANENT-FRAMES.md`). Certificates $\Rightarrow$ ranks in Lean (A-R988, A-R990). | Lean in part, paper in part |
| 5 | **WQO under coverings & concrete mathematical incompleteness** (Kruskal-type generalization; Wilken 2018, 2021) | Candidate A syntax (A-R993, Lean): the natural realization covering `Covers` is not a WQO (infinite antichain of valid rank-ω patterns) and rank is not monotone under it; on forest patterns Kruskal embedding is rank-monotone. Diagram word codes: decidable block-covering WQO on the first-wave fragments (9808a0c). Open: coverings into realizations, normalized patterns, a concrete independence statement. **A-R999 (Lean):** on hereditarily normalized patterns `Covers` is rank-monotone but equals prefix; it fails on last-row-normalized patterns (length 5) and with no transient step (length 7). Next: Kruskal-type embedding on pointer forests. | Lean (negative for literal syntax), partial
| 6 | **Comparison, computable order, and ordinal notations** | The [literal strip comparison](tracks/A-reflection-algebra/notes/I1-COMPUTABLE-STRIP-COMPARISON.md) (`2316961`) recognizes exact literal tapes and computes all three rank comparisons for a stated family with quotient order type ω+1, including a limit with unbounded genuine insertions. Advance completion can raise or lower rank (`I1-NORMALIZATION-RANK-DISTORTION.md`). No general comparator, descriptive normal forms or notation system. **Deep-grammar fragment (A-R995, Lean):** computable `cmp` on DeepItems terms with node-only forests (values below ζ₀) agreeing with `t.eval.val` and with exact ranks of `t.rows`; transfer of well-foundedness to the ε-notation below ζ₀. Not yet: finitary Veblen (needed for the S stage), copy heads, L(1). **A-R998 (Lean):** computable finitary-Veblen notation below S with proved comparison; deep-term comparison extended past φ(ω,0) (markers with node-only bodies). **A-R1001 (Lean):** thresholds proved; comparison on all DeepItems terms without copy heads, plus the first copy head. **A-R1010 (Lean):** the finitary-Veblen notation is complete below S (order-isomorphic to S) and linearly ordered by syntax alone; both copy-head-free term fragments have supremum exactly Γ₀. | Lean (fragment) |
| 7 | **Inner-model-theoretic iteration & coiteration-comparison** (register residual) | Only finite critical orbits appear inside G31's Candidate A proof. No **iterability / iteration trees** or **coiteration-comparison** of embedding patterns/structures (the inner-model-theoretic mechanism that linearly orders mice). | open |
| 8 | **Calibration: exact ordinals & two-sided large-cardinal strength** | **Ordinals (Candidate A):** $L(1) \le$ rank-exact 8-row witness and $L(1) < \text{gain } 2$ (A-R982–A-R985, Lean, ported to Lineages); exact `gain 2`, Qi's $r(p_{\mathrm{BO}}) = \psi(\Omega_\omega)$, and $r(p_{\mathrm{init}})$ remain open. **Cardinals:** one-way upper bound for Candidate A (length $L \Leftarrow (L+1)$-iterability in $V = L$, far below $0^\#$); **no reverse-mathematical lower bound** and **no level-by-level correspondence** across the large-cardinal hierarchy. **Proof-theoretic lower bounds (A-R992):** Lean: Ranked(pat x) ↔ Acc on ONote for forests, rank existence ⟹ WO(ONote) via call trees, rank(P) < otp(KB call order), L(1) < otp(AddressLT) under rank existence. Paper: all forests ranked ↔ WO(ε₀) over RCA₀ (so ACA₀ ⊬ rank existence); ATR₀ proves neither the SVO stage nor the L(1) witness ranked; any Π¹₁-sound theory proving rank existence has ordinal > L(1). **A-R1001 (Lean):** call-tree lower bound at Γ₀ with an explicit notation of exact range Γ₀ (patterns `pend` ranked ⟹ notation well-founded). **A-R1005 (Lean, unconditional):** gain 2 ≥ ω^ω^(deepStem S Δ 0 OM 0) > L(1); exactness open. **A-R1007 (Lean):** the bound is D_S(F₀)(0) (F₀ enumerates the closed ordinals, F₀(0) = L(1)); **strictness gain 2 > D_S(F₀)(0) proved unconditionally (A-R1008, Lean)**, so the bound is not exact; comparison with BHO and an upper bound open. **R_n correspondence (`d951d70`, `0f581e1`):** exact isolated-top successor law; the pure-R₂ least-extent gap excludes [ε₀, ε₀·(ω+1)) from the first-target bound alone, with low realizations now proved in Lean. Exact low/high classification for positive diagrams; unchanged ε₀ extent-cofinality remains obstructed. Finite ordinary unit wrapping preserves rank ε₀ and the exact-diagram least top under explicit pair/ancestor suppliers. A-R1006's general order-only transformed calibration remains open. **A-R1011 (Lean):** F₁(0) ≤ gain 2 (gain 2 reaches the next closed type; chain L(1) < D_S(F₀)(0) < F₁(0) ≤ gain 2); no upper bound yet. | Lean (ordinals and general extent laws, partial); conditional Lean + paper (remaining pure-R₂ suppliers); paper (cardinal upper bound only) |
| 9 | **Categoricity across ambient hierarchies** (Carlson 2011 for order 2) | Not addressed for embedding patterns. Obstructions for pure-order Candidate A: no largest reflection system; no pure-order definable predicate certifies `twoLeaf` (`I1-G32-PURE-ORDER-OBSTRUCTION.md`). Open whether adding arithmetic $R_0$ or switching formalisms restores categoricity. | open, with obstructions for pure-order Candidate A |
| 10 | **Proof-theoretic use** (ranked $\beta$-calculi, ordinal analyses using these notations) | Untouched. | open |
| 11 | **Complement to inner model theory** | Arity-3 reconstruction in $L[U]$; G31's hypotheses are consistent with $V = L$; no systematic link to extender sequences, fine structure, or core models $K$. | fragment |
| 12 | **Functorial / algebraic unification (`CHARTER.md` Track A) & Laver tables** | No single categorical/algebraic object ("reflection algebra") unifying patterns of embeddings, dilators/ptykes (Girard–Freund), idempotent ultrafilters, and free left-distributive algebras. Totality of Qi's $f$ does not give totality of Laver's $F$ (`I1-G36-LAVER-F-INTERFACE.md`). **A-R1003 (Lean):** a pattern records only the row-image law of application; growth of realizations comes from closure under application (p₁: θ₄ ≥ θ₀+256 in any embedding algebra on ℕ vs 4 with plain maps); a minimal self-applicative extension of Candidate A has rank existence ⟺ every term has a Laver-table level ⟹ F total (converse cited, DJ 4.4). f ⇔ F open both ways. | open |

### R_n correspondence checkpoint (2026-12-14)

The [first checkpoint](tracks/A-reflection-algebra/notes/I1-RN-CORRESPONDENCE-CHECKPOINT.md)
records four extent-law modules and the 76-theorem audit at `d951d70`.
The [continuation](tracks/A-reflection-algebra/notes/I1-RN-REDUCT-CHECKPOINT.md)
at `0f581e1` adds five modules, five completed task memos, and a 143-theorem
audit with 59 required interfaces. The pure-R₁ semantic bridge, finite low
chains, and closed-endpoint initial reduct are now proved. The first pure-R₂
least-maximum gap needs only the numerical first-target bound; the former
low-realization supplier is discharged. The gap does not exclude ε₀ as an
internal coordinate of an isominimal realization.

An isolated greatest point raises least extent by one. The existing PhiW
forest approximants have extents cofinal in ε₀, while a unit image containing
a strict row-2 edge has least top at least ε₀·(ω+1). The extra requirement of
extent-cofinality across that unit is therefore obstructed. This is not a
refutation of all compatibility with E: the level-one principal-sum
normalization is already discontinuous at other limits.

Finite ordinary wrappers provide a positive TP-ord consistency test: all
have source rank ε₀, and their target diagrams have the same least top under
explicit pair and ancestor suppliers. The full finite relation signature is
proved for that family, without a pointwise isominimality assertion. The
ancestor supply and numerical first-pair theorem remain semantic inputs.

No general map transfers the R₂ core, WQO, categoricity, or comparison to
Candidate A. The covering theorem does not force normal forms; it excludes
its specified preservation requirements. The announced total BO value would
force some stage above BHO only with the stage-supremum and ordinal-comparison
premises; the prediction about gain 2 needs the additional stage-alignment
conjecture. The current constructive target is A-R1006's order-only encoding
with an explicit limit-row constructor and a proved comparison law.

## 5. What is left — programme-level fronts

Work on I-1 should advance one of these **programme-level fronts**, never mistaking a Candidate A sub-lemma for the whole front:

1. **Core, isominimality, and coverings for embedding patterns (Candidate A vs. new formalisms):**
   Define **isominimal realizations** and **coverings** for a first moving-ordinal level (and/or test whether adding arithmetic base structure $R_0$ resolves pure-order obstructions). Decide whether Candidate A (`BLP`/`Sys`) can support a recursive core at all, or whether a cleaner formalism — e.g. higher non-moving $R_3/R_n$ beyond the core, or first-moving measurable / $o(\kappa)$ / extender-pattern structures — is the right entry point.
2. **Iteration trees, coiteration-comparison, and computable notations:**
   Develop a genuine comparison/coiteration mechanism on finite embedding patterns (producing a computable linear/prewellordering and descriptive normal forms for order types), plus WQO under coverings.
3. **Categoricity & base-structure invariance:**
   Determine what structure (pure order vs. arithmetic $R_0$, or reflection-algebraic axioms) makes the order of finite embedding patterns invariant across reasonable ambient hierarchies — or prove a sharp failure theorem explaining why pure-order moving patterns split.
4. **Two-sided calibration (ordinals & large-cardinal strength):**
   Match specific pattern classes to exact proof-theoretic ordinals *and* exact large-cardinal consistency strengths (both upper and lower bounds), bridging the gap between $V = L$ / finite iterability, measurable / Woodin / mouse levels, and `I3`.
5. **Proof theory & concrete independence:**
   Build a ranked $\beta$-calculus / ordinal analysis from the resulting notations, and formulate a Kruskal-style WQO concrete independence statement at the corresponding strength.
6. **Functorial reflection algebra & Laver–Steel bridge (`CHARTER.md` Track A):**
   Unify patterns of embeddings with dilators/ptykes, idempotent ultrafilters, and left-distributive algebras, and resolve the structural boundary between pattern evaluators (like Qi's $f$) and classical Laver tables ($F$).

### Subordinate note: Candidate A (Qi BLPs / `Sys`) local checkpoints
Candidate A remains a valuable laboratory, *provided it is labelled as Candidate A*:
- **ZFC vs. large-cardinal threshold (`G35` / `G31`):** Decide whether one canonical suitable overlap or infinite $T$-clique exists in ZFC (or prove a lower bound exceeding `KP + Σ₁-Sep` / ZFC), and get an independent check on `G31` (`∀ n, n-iterable ⊢ general_i1 ∧ Total(Qi f)`).
- **Exact `p_BO` / `gain 2` ordinal calibration:** Close the exact value of `gain 2` and Qi's $r(p_{\mathrm{BO}}) = \psi(\Omega_\omega)$ (currently $L(1) < \text{gain } 2$ in Lean).
- **All-row `twoLeaf` / forest certificates in `Sys`:** Useful *only* insofar as they clarify whether `Sys` admits a recursive core or hits a structural wall that motivates a better formalism.

Rank existence (component 4) is only the well-foundedness step for one candidate calculus. Closing it alone does not close I-1.
