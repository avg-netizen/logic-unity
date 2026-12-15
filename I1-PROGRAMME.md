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

**Current continuation:** [interacting patterns, limit placement and successor stems](https://github.com/avg-netizen/logic-unity/commit/a3a3d78d6ab78b438fce7f82110524357bd0200d) (`a3a3d78`, 2026-12-14) advances components 3, 6 and 8; the [current checkpoint](tracks/A-reflection-algebra/notes/I1-RN-INTERACTING-CORRESPONDENCE-CHECKPOINT.md) records the exact contracts, the proved limit-row compatibility obstruction, and the still-open gain-2 naturality input. A-R1032 has closed the numerical first-pair witness and equality obligations.

Existing entries retain their cited milestones. R_n correspondence now includes the [serial minima and sharp target bound](https://github.com/avg-netizen/logic-unity/commit/a2f1bb43f107143b4f3b9ae8fbdcca0b771a64de) at `a2f1bb4` and the [effective compositional correspondence](https://github.com/avg-netizen/logic-unity/commit/356172a8e851ccd55968bf501b48da0aa9bc45e3) at `356172a` (2026-12-14). See the [consolidated checkpoint](tracks/A-reflection-algebra/notes/I1-RN-SERIAL-CORRESPONDENCE-CHECKPOINT.md) and [full correspondence assessment](tracks/A-reflection-algebra/notes/I1-RN-FULL-CORRESPONDENCE-ASSESSMENT.md). These continue the [original-code checkpoint](tracks/A-reflection-algebra/notes/I1-RN-CODED-CORRESPONDENCE-CHECKPOINT.md) at `c00da7e`/`c02fd26`, [semantic reduct](tracks/A-reflection-algebra/notes/I1-RN-REDUCT-CHECKPOINT.md) at `0f581e1`, and [first extent laws](tracks/A-reflection-algebra/notes/I1-RN-CORRESPONDENCE-CHECKPOINT.md) at `d951d70`. Grades: `Lean` = kernel-checked here (standard axioms, no `sorry`/`native_decide`); `paper` = argument in a note, not formalized; `open` = no substantive result. Update this table when a component moves, citing commit and note.

| # | Component (Carlson / Wilken / Charter sense) | State | Grade |
|---|---|---|---|
| 1 | **Formalisms of embedding patterns across the hierarchy** (pure & arithmetic $R_0$; $R_3/R_n$; measurable/$o(\kappa)$/extender-mouse; `I3`) | **Candidate A (`I3` end):** Qi's basic Laver patterns (finite rank-into-rank configurations) and reflection systems (`ReflectionCertificates*.lean`, `ReflectionCompletion.lean`: `Sys`, `ImageSys`; countable full-diagram condensation `DiagramVirtual.exists_countable_exact`). **Higher non-moving ($R_3/R_n$):** the existing `presents` semantics now supports general finite signed-diagram reflection and arbitrary finite-chain caps (`RnFiniteDiagramCap`, `d951d70`, Lean). **Pure R₁/R₂ interface (`0f581e1`, Lean):** the first row of every pure-R₁ presentation equals the calculator's semantic relation; pure-R₂ row 1 agrees through any first-target threshold; when it is attained, each earlier source's reach is exactly its pure-R₁ reach restricted to that threshold. **Higher-pair supply (`723af34`, Lean):** every proper pair in an admitted row of level at least 2 supplies arbitrary finite row-1 ancestor stacks. No higher recursive finite calculus or general correspondence with Candidate A is built. **Intermediate moving cardinals (measurable beyond $L[U]$, $o(\kappa)$, Woodin, extenders):** no formalism built here yet. **Arithmetic $R_0$ diagnostic, not a separate work lane:** ordinal addition as an unmasked graph; exact [arithmetic first waves](tracks/A-reflection-algebra/notes/I1-ARITHMETIC-FIRST-WAVES.md) (`898a933`, paper, with the principal-point obstruction checked in Lean). | Lean (Candidate A and general R_n semantic laws); Lean + paper (arithmetic first fragment); open (remaining calculi/correspondences) |
| 2 | **Reconstruction of embeddings from finite patterns** | Arity 3 is the least arity at which finite-arity powerset maps determine an elementary embedding; arity 2 fails at a measurable; full agreement in $L[U]$ (`logic-lineages`, `notes/opus-wind-down-review-2026-11-18.md`). No reconstruction yet for extender sequences / higher mice. | hand proof, root-reviewed |
| 3 | **Core, isominimal realizations, coverings, and recursive calculus** | For **Candidate A**: Qi validity is decidable; realized under `I3` (Qi); per-tape length $L$ realized on paper from virtually $(L+1)$-huge\* (`I1-G31-MASTER-PROOF.md`) and lowered to **ordinary $(L+1)$-iterability** in powerset-free `ZFC⁻` (`I1-G31-POWERSET-FREE-SUPPLIER.md`, consistent with $V = L$, below $0^\#$); in Lean ZFC: countable clean two-leaf (`CleanTwoLeafZFC.exists_countable_clean_twoLeaf_cert`) and wide clean ribbons (`ranked_evenRibbon`). The [canonical first waves](tracks/A-reflection-algebra/notes/I1-CANONICAL-FINITE-WAVES.md) (`4b93d4b`) give exact terminal realization, a finite signed solver and pointwise least realizations on that initial segment; the smaller Lean lemmas and solver acceptance are checked, while the whole core classification is on paper. **R_n finite wrapping family (`723af34`, Lean):** from a presentation admitting rows 1 and 2 and the existence of a proper row-2 pair, the minimum source and target are jointly attained; every finite ordinary wrapper has a unique pointwise least positive cover, which is also the pointwise least exact two-relation realization. No independent numerical pair bound or ancestor supplier remains. The individual ordinal coordinates and a recursive calculus are not computed. **General positive fragment (`c00da7e`, Lean):** every coverable positive diagram with arbitrary row-one constraints and all proper row-two edges ending at its greatest point has a unique pointwise least positive cover. Finite isolated tails preserve and reflect that property. A primitive-recursive filter recognizes the corresponding original order-two codes; their pointwise minima attain the original unmarked canonical value. A general ordinal comparator and full core coverage remain open. **Serial composition (`a2f1bb4`, Lean):** [anchored minima](tracks/A-reflection-algebra/notes/I1-RN-SERIAL-MINIMA.md) give unique pointwise least positive covers for every coverable finite serial composition of common-top blocks, with arbitrary row-one constraints inside each block and arbitrarily many distinct row-two targets. The full minimum vector composes by minimizing each next block above the preceding least top. **Original serial codes (`356172a`, Lean):** the [compositional minimum bridge](tracks/A-reflection-algebra/notes/I1-RN-COMPOSITIONAL-MINIMA.md) identifies every positive cover of each encoded unit stack with its serial-diagram cover, transports the entire minimum vector, and proves that the original coordinate minima jointly attain the unmarked canonical value, without an additional coverability supplier. **Interacting minima (`a3a3d78`, Lean):** [target-to-top links](tracks/A-reflection-algebra/notes/I1-RN-TARGET-REACH-MINIMA.md) allow several proper row-two targets, each reaching the greatest point in row one, with simultaneous absolute/anchored minima and finite serial closure. A complementary [crossing-tail theorem](tracks/A-reflection-algebra/notes/I1-RN-LIMIT-ROW-PLACEMENT.md) permits an interior common row-two pivot and first-row edges crossing into its successor tail. Both have unconditional valid pure-R₂ code instances; the interacting chain minimum vector attains the original value. **Still missing beyond those fragments:** Carlson's actual core machinery — **isominimal realizations** (unique pointwise-minimal embeddings under $\le_{\mathrm{pw}}$), **coverings** between finite patterns, **descriptive normal forms / tracking chains**, and a recursive characterization of the core. | Lean (R_n common-top, serial, target-to-top and crossing-tail positive minima; original-code transport); partial (Candidate A); open (general core/coverings/calculus) |
| 4 | **Well-foundedness of the induced ordering** (for Candidate A, rank existence `general_i1`) | For **Candidate A**: proved in ZFC (Lean) for `p_BO`, native starters (including unbounded native families with genuine high `M` insertions, `d037840`), `Covered`, short patterns, wide clean ribbons, and other families. Open in ZFC in general; follows on paper from `∀ n, n-iterable` (G31 + powerset-free supplier; internal referee `I1-G37-REFEREE-VERDICT.md`: pass with explicit rank-graph witness fix checked in `ReflectionRankAnchor.lean`, no outside review). Failure reduced to one deterministic bad spine (`RawMinimalBadSpine`, `I1-FIRST-BAD-PERMANENT-FRAMES.md`). Certificates $\Rightarrow$ ranks in Lean (A-R988, A-R990). | Lean in part, paper in part |
| 5 | **WQO under coverings & concrete mathematical incompleteness** (Kruskal-type generalization; Wilken 2018, 2021) | Candidate A syntax (A-R993, Lean): the natural realization covering `Covers` is not a WQO (infinite antichain of valid rank-ω patterns) and rank is not monotone under it; on forest patterns Kruskal embedding is rank-monotone. Diagram word codes: decidable block-covering WQO on the first-wave fragments (9808a0c). Open: coverings into realizations, normalized patterns, a concrete independence statement. **A-R999 (Lean):** on hereditarily normalized patterns `Covers` is rank-monotone but equals prefix; it fails on last-row-normalized patterns (length 5) and with no transient step (length 7). Next: Kruskal-type embedding on pointer forests. | Lean (negative for literal syntax), partial
| 6 | **Comparison, computable order, and ordinal notations** | The [literal strip comparison](tracks/A-reflection-algebra/notes/I1-COMPUTABLE-STRIP-COMPARISON.md) (`2316961`) recognizes exact literal tapes and computes all three rank comparisons for a stated family with quotient order type ω+1, including a limit with unbounded genuine insertions. Advance completion can raise or lower rank (`I1-NORMALIZATION-RANK-DISTORTION.md`). No general comparator, descriptive normal forms or notation system. **Deep-grammar fragment (A-R995, Lean):** computable `cmp` on DeepItems terms with node-only forests (values below ζ₀) agreeing with `t.eval.val` and with exact ranks of `t.rows`; transfer of well-foundedness to the ε-notation below ζ₀. At A-R995, finitary Veblen (needed for the S stage), copy heads, and L(1) remained open; the later milestones below advance those boundaries. **A-R998 (Lean):** computable finitary-Veblen notation below S with proved comparison; deep-term comparison extended past φ(ω,0) (markers with node-only bodies). **A-R1001 (Lean):** thresholds proved; comparison on all DeepItems terms without copy heads, plus the first copy head. **A-R1010 (Lean):** the finitary-Veblen notation is complete below S (order-isomorphic to S) and linearly ordered by syntax alone; both copy-head-free term fragments have supremum exactly Γ₀. **A-R1015 (Lean):** comparison extended with copy heads up to S (`cmp4_rank`, values of `bareUnit d` cofinal in S); call-tree transfer to the notation below S via a semantic cofinality step (no RCA₀ reading yet). **A-R1019 (Lean):** threshold calculus over any base; a call-closed fragment reaching S with computable comparison and computable cofinality (lower bound at S on the same footing as Γ₀). **A-R1024 (Lean):** complete computable notation below L(1) (transfinite-arity Veblen codes; eval an order isomorphism onto L(1); LV = longMinimum 1). **A-R1026 (Lean):** term comparison and transfer reach L(1) by the semantic route (om values, tape ranks cofinal in L(1)); the call-closed computable fragment still ends at S, obstacle = transfinite-depth copy-forest states. **Candidate A ↔ original R₂ codes (`356172a`, Lean):** the [one-pair-prefix domain](tracks/A-reflection-algebra/notes/I1-RN-EFFECTIVE-PAIR-TAIL.md) has primitive-recursive original-code comparison and complete value quotient ω. The [serial unit correspondence](tracks/A-reflection-algebra/notes/I1-RN-COMPOSITIONAL-CORRESPONDENCE.md) encodes a nonempty list of ordinary wrapped unit roots followed by a finite leaf tail in the existing `UnitForest.U` calculus; rank ε₀·k+n and original unmarked value T_k+n have exactly the same lexicographic comparison. Its exact numerical encoder image has primitive-recursive recognition/comparison and complete quotient ω², with the three restricted II-3 obligations in an actual all-row presentation. The general raw-BLP bridge and coverage of all valid original codes remain open; the interacting and limit-row continuation below advances selected cross-block shapes. **A-R1031 (Lean):** depth fixed points (FixAll(1+β)); executable readers for multi-entry Klammersymbols; comparison fragments InV/InW containing the nested-copy and two-stem calls; at that checkpoint the next obstacle was successor-stem blocks. **Interacting original-code correspondence (`a3a3d78`, Lean):** one ordinary root around a nonempty unit forest has rank ε₀^k+n and encodes a full first-row chain across k proper row-two units. Every old serial value lies below the new root for k≥2. Primitive-recursive recognition and all three comparisons are proved on the exact old/new encoder union, with complete value quotient **ω²·2** and an original all-row contract. **Limit-row diagnostic (same commit, Lean):** the proposed sibling family preserves internal comparison, but reverses order against the rooted two-unit assignment; no monotone calibration can retain both fixed encoders. Its first E doubling has no rank-equivalent family member. **L(1) reader (same commit, Lean):** [nfS/cmpS](tracks/A-reflection-algebra/notes/I1-DEEP-SUCCESSOR-STEM.md) preserve every nfW normal form and add same-stem successor tails, including A-R1031's rejected call; exact literal-root rank comparison holds on InS. General call closure and mixed-stem parsing remain open. | Lean (stated effective fragments; complete admitted value quotients ω, ω² and ω²·2) |
| 7 | **Inner-model-theoretic iteration & coiteration-comparison** (register residual) | Only finite critical orbits appear inside G31's Candidate A proof. No **iterability / iteration trees** or **coiteration-comparison** of embedding patterns/structures (the inner-model-theoretic mechanism that linearly orders mice). | open |
| 8 | **Calibration: exact ordinals & two-sided large-cardinal strength** | **Ordinals (Candidate A):** $L(1) \le$ rank-exact 8-row witness and $L(1) < \text{gain } 2$ (A-R982–A-R985, Lean, ported to Lineages); exact `gain 2`, Qi's $r(p_{\mathrm{BO}}) = \psi(\Omega_\omega)$, and $r(p_{\mathrm{init}})$ remain open. **Cardinals:** one-way upper bound for Candidate A (length $L \Leftarrow (L+1)$-iterability in $V = L$, far below $0^\#$); **no reverse-mathematical lower bound** and **no level-by-level correspondence** across the large-cardinal hierarchy. **Proof-theoretic lower bounds (A-R992):** Lean: Ranked(pat x) ↔ Acc on ONote for forests, rank existence ⟹ WO(ONote) via call trees, rank(P) < otp(KB call order), L(1) < otp(AddressLT) under rank existence. Paper: all forests ranked ↔ WO(ε₀) over RCA₀ (so ACA₀ ⊬ rank existence); ATR₀ proves neither the SVO stage nor the L(1) witness ranked; any Π¹₁-sound theory proving rank existence has ordinal > L(1). **A-R1001 (Lean):** call-tree lower bound at Γ₀ with an explicit notation of exact range Γ₀ (patterns `pend` ranked ⟹ notation well-founded). **A-R1005 (Lean, unconditional):** gain 2 ≥ ω^ω^(deepStem S Δ 0 OM 0) > L(1); exactness open. **A-R1007 (Lean):** the bound is D_S(F₀)(0) (F₀ enumerates the closed ordinals, F₀(0) = L(1)); **strictness gain 2 > D_S(F₀)(0) proved unconditionally (A-R1008, Lean)**, so the bound is not exact; comparison with BHO and an upper bound open. **R_n correspondence (`c00da7e`, `c02fd26`, Lean):** finite isolated tails preserve pointwise least positive covers and raise the maximum by their length; the common-top fragment has a primitive-recursive filter on original order-two codes and its minima attain the original unmarked values. Pure-R₂ semantics at that checkpoint gave ε₀·ω ≤ source and ε₀·ω+ω ≤ target, hence the unconditional least-extent gap [ε₀, ε₀·ω+ω), excluding ε₀·ω and every finite successor. The [sharp-target continuation](tracks/A-reflection-algebra/notes/I1-RN-SHARP-TARGET-BOUND.md) (`a2f1bb4`) now proves target ≥ ε₀·(ω+1), the full least-maximum gap [ε₀, ε₀·(ω+1)), and the original `LeastPair` lower-bound supplier. A-R1032 closes equality/existence at the first pair; A-R1006's general order-only transformed calibration remains open. Canonical ordinary wrappers retain exact two-relation realizations at their shared symbolic first top. **A-R1011 (Lean):** F₁(0) ≤ gain 2 (gain 2 reaches the next closed type; chain L(1) < D_S(F₀)(0) < F₁(0) ≤ gain 2); no upper bound yet. **A-R1013 (Lean):** gain 2 > sup_k F_k(0) (every finite closed type); BHO comparison reduced to a row-one reach test for closed types. **A-R1016 (Lean):** F_k(0) = least epsilon x with R₁(x, x^x·(k+1)); sup_k F_k(0) < BHO (`howardThreshold`); gain 2 vs BHO open both ways. **A-R1018 (Lean):** transfinite closed types with reach test R₁(a, a^a·(1+α)); gain 2 ≥ sup_n Lv_n(0) (levels of fixed points of α ↦ F_α(0)); Lv₁ < BHO; gain 2 vs BHO still open. **A-R1022 (Lean):** reach levels Λ_n (Λ_n(0) = least epsilon reaching x^(x+n)); sup_n Λ_n(0) ≤ towerMinimum 2 < BHO. **A-R1023 (Lean):** gain 2 ≥ Γ(f0), with Λ₁(0) < Γ(f0) ≤ Λ₂(0) < BHO. **A-R1025 (Lean):** head-chain family pinned: sup = Wd = D 1 (Λ 1) 1 ≤ gain 2, Wd < nextType (Λ 1) 0 ≤ Λ₂(0). Passing Wd needs a point-dependent number of stem heads. **A-R1027 (Lean):** a descendant T15 of block with a potentially point-dependent head count; Wd < gain 2 was reduced to rank(T15) ≥ ptValue, subsequently proved in A-R1029. **A-R1028 (Lean, model fragment):** higher-type Church semantics with all limit laws by definition; the upper bound reduces to atom domination / naturality (N). **A-R1029 (Lean):** Wd < gain 2 PROVED (A-R1027's lemma closed via a sub-lawful per-point valuation evp). **A-R1032 (Lean):** pure-R₂ first pair proved unconditionally: firstSource = ε₀·ω, firstTarget = ε₀·(ω+1); finite ordinary wrappers calibrated with no numerical premise. **Numerical integration (`a3a3d78`, Lean):** the unchanged A-R1032 witness is independently rebuilt and gives V(1,n)=C(1,n)=ε₀·(ω+1)+n, sibling baseline ε₀·(ω+1), and the numerical original pair-tail valueIs formula. The first-pair obligation is closed. Higher base values and exact gain 2 remain open; the successor-stem normal-map laws do not discharge A-R1028's higher-type atom-domination/naturality condition over PN X. | Lean (exact first pure-R₂ pair, selected numerical values, positive minima and lower bounds); open (higher/exact gain-2 values and upper bound); paper (cardinal upper bound only) |
| 9 | **Categoricity across ambient hierarchies** (Carlson 2011 for order 2) | Not addressed for embedding patterns. Obstructions for pure-order Candidate A: no largest reflection system; no pure-order definable predicate certifies `twoLeaf` (`I1-G32-PURE-ORDER-OBSTRUCTION.md`). Open whether adding arithmetic $R_0$ or switching formalisms restores categoricity. | open, with obstructions for pure-order Candidate A |
| 10 | **Proof-theoretic use** (ranked $\beta$-calculi, ordinal analyses using these notations) | Untouched. | open |
| 11 | **Complement to inner model theory** | Arity-3 reconstruction in $L[U]$; G31's hypotheses are consistent with $V = L$; no systematic link to extender sequences, fine structure, or core models $K$. | fragment |
| 12 | **Functorial / algebraic unification (`CHARTER.md` Track A) & Laver tables** | No single categorical/algebraic object ("reflection algebra") unifying patterns of embeddings, dilators/ptykes (Girard–Freund), idempotent ultrafilters, and free left-distributive algebras. Totality of Qi's $f$ does not give totality of Laver's $F$ (`I1-G36-LAVER-F-INTERFACE.md`). **A-R1003 (Lean):** a pattern records only the row-image law of application; growth of realizations comes from closure under application (p₁: θ₄ ≥ θ₀+256 in any embedding algebra on ℕ vs 4 with plain maps); a minimal self-applicative extension of Candidate A has rank existence ⟺ every term has a Laver-table level ⟹ F total (converse cited, DJ 4.4). f ⇔ F open both ways. | open |

### Current interacting/limit-row/L(1) checkpoint (2026-12-14)

The [completed checkpoint](tracks/A-reflection-algebra/notes/I1-RN-INTERACTING-CORRESPONDENCE-CHECKPOINT.md) and [proof commit `a3a3d78`](https://github.com/avg-netizen/logic-unity/commit/a3a3d78d6ab78b438fce7f82110524357bd0200d) add 16 implementation modules, six enforced gates, five task memos and five persistent receipts directly after A-R1032.

The exact serial/interacting code union has primitive-recursive admission and LT/LE/EQ comparison, with complete original-value quotient ω²·2. Its new ordinary-rooted source family has ranks ε₀^k+n; for k≥2 every old serial value lies below every new covering root. Original simultaneous minima follow from target-to-top row-one links, and crossing-tail minima provide a complementary interior-pivot law.

The proposed limit-row sibling encoder is internally faithful but **cannot share a monotone rank calibration with the fixed rooted-unit encoder**: the two-unit rooted source has smaller rank and larger target value than the first nontrivial sibling source. Its E doubling also lies strictly between adjacent sibling ranks. A compatible general unit/limit constructor must change at least one assignment and represent those expansions.

The L(1) reader now accepts the successor-stem call rejected in A-R1031 and preserves all old InW normal forms. General call closure/mixed-stem parsing remain open. The gain-2 upper-bound input is the named higher-type atom-domination/naturality law; A-R1029 already proved Wd<gain 2.

A-R1032's exact first pair is independently verified and numerically integrated: T₁=ε₀·(ω+1), with no extra numerical premise. Six gates audit 619 definitions/theorems (including 77 existing A-R1032 declarations), 269 required interfaces, 87 typed examples and 21 guarded executions. All focused fresh builds pass; only propext, Classical.choice and Quot.sound occur transitively.

### Historical serial-only correspondence checkpoint (2026-12-14)


The [consolidated checkpoint](tracks/A-reflection-algebra/notes/I1-RN-SERIAL-CORRESPONDENCE-CHECKPOINT.md)
records the structural and numerical milestone at `a2f1bb4` and the effective
compositional milestone at `356172a`. Eleven substantive Lean modules,
five completed task memos, and four enforced audit gates advance components
3, 6 and 8. The gates check 169 required interfaces and 50 typed examples;
12 executable checks also pass. The namespace audits report 41 and 20
theorem declarations for the structural/numerical modules, 126 definitions
and theorems for one-pair comparison, and 266 definitions and theorems
(including 213 theorem declarations) for the compositional package.
All fresh focused rebuilds pass without warnings or errors, with transitive
axioms limited to `propext`, `Classical.choice`, and `Quot.sound`.

**Compositional Candidate A correspondence.** In the existing
`TrackA.UnitForest.U` calculus, a nonempty list of k ordinary wrapped unit
roots followed by n leaves has rank ε₀·k+n. The encoder normalizes ordinary
wrapper multiplicities and produces k ordered three-point positive blocks,
each with a proper row-two edge, followed by n diagonal-only tail points.
For k≥2 the proper row-two targets are distinct. Its original unmarked
value is V(k,n)=T_k+n, with T₁=`firstTarget rows`; all finite tails at k
precede every value at a larger unit count. Strict comparison and equality
are preserved and reflected on the whole stated source class.

The exact numerical encoder image has primitive-recursive admission and
comparison on original natural-number codes. Its entire value quotient is
order-isomorphic to Iio(ω²), with position ω·(k−1)+n. The bundled
`serial_original_contract` gives original `valueIs`, computable comparison,
and that complete quotient in an actual all-row presentation. It restricts
II-3 to the admitted image; it does not establish unrestricted II-3.
The source theorem concerns `UnitForest.U` and `HasRankU`; a general
translation from arbitrary literal `RawBLP` tapes is not part of this result.

**A broader one-pair shape domain.** Every valid original code with one
adjacent proper row-two pair, arbitrary valid forward row-one requirements
inside its prefix, and a diagonal-only tail has value `firstTarget rows+n`.
Primitive-recursive ≤, = and < tests are correct on all such original codes,
including irrelevant extra-bit aliases, and their complete value quotient
is ω. This shape domain differs from the serial recognizer's exact numeric
image; neither is asserted to include all valid order-two patterns.

**Simultaneous minima.** Common-top blocks compose with arbitrarily many
distinct proper row-two targets: minimize each next block strictly above
the preceding least top. The resulting whole vector is pointwise least.
An exact positive-cover adapter transports this vector to the serial
original codes and proves attainment of their unmarked canonical value.
These are positive-cover statements; absent edges impose no negative
requirements. The general ordinal minimum definitions remain noncomputable,
while the finite-code admission and comparison functions are primitive recursive.

**Numerical calibration.** Every proper pure-R₂ pair satisfies
source ≥ ε₀·ω and target ≥ ε₀·(ω+1). At a minimum proper target b,
every proper source a obeys a+ε₀≤b. The unconditional least-maximum gap is
[ε₀, ε₀·(ω+1)); it does not exclude those ordinals as internal coordinates.
The original `LeastPair` lower-bound supplier is proved. A-R1032 subsequently
proved existence at the exact pair and both first-coordinate equalities;
those are no longer open. Numerical values of general internal ancestor
coordinates and higher serial base values remain open.

The [full assessment](tracks/A-reflection-algebra/notes/I1-RN-FULL-CORRESPONDENCE-ASSESSMENT.md)
retains the original I-1/I-2/II-3/II-4/II-6/II-7 completion contracts.
Earlier milestones supply the first-pair and ordinary-wrapper minima
(`723af34`), semantic reduct (`0f581e1`), and finite reflection/extent laws
(`d951d70`). The ancestor and pair-minimum suppliers are discharged.
The isolated-tail constructor raises the least maximum by one.

The existing PhiW forest approximants have extents cofinal in ε₀, while
the proved gap excludes that supremum as the least maximum of a finite
positive pure-R₂ image. The unchanged extent-cofinality requirement remains
obstructed. General compatibility with E needs a stated target operation;
the level-one principal-sum normalization is discontinuous at other limits.
The serial lexicographic correspondence makes progress on A-R1006's order-only
proposal. The current continuation above adds a genuine cross-block family
and a separate limit-row constructor, together with its proved incompatibility
with the fixed rooted-unit assignment; a general compatible constructor remains open.

Beyond the stated classes, core extraction, WQO transfer, categoricity,
and general comparison remain open. The literal-covering obstruction does
not force any particular normal-form implementation. The announced total
BO value would force a stage above BHO only with the stage-supremum and
ordinal-comparison premises; the prediction about gain 2 additionally needs
stage alignment. The new results do not supply those premises.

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
- **Exact `p_BO` / `gain 2` ordinal calibration:** Close the exact value of `gain 2` and Qi's $r(p_{\mathrm{BO}}) = \psi(\Omega_\omega)$ (the current strict lower bound is Wd < gain 2 in Lean, A-R1029; the upper-bound naturality input remains open).
- **All-row `twoLeaf` / forest certificates in `Sys`:** Useful *only* insofar as they clarify whether `Sys` admits a recursive core or hits a structural wall that motivates a better formalism.

Rank existence (component 4) is only the well-foundedness step for one candidate calculus. Closing it alone does not close I-1.
