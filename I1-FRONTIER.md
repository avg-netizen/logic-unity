# I-1 frontier, by component (2026-12-15)

> **Update:** A-R1057 (Fable F1, Lean): κ-index law — value index = κ-index, ν = lh(σ), encoder = ξ ↦ lh(κ_ξ).
> **Update (main thread, 2026-12-15 ~10:30Z):** A-R1054 (W(k,n) = R_k + ε₀·(ω·k+1) + n; R₁ = ε₀; R_k = ε₀^k open), A-R1056 (Gemini Lean: σ ≥ ε₀·ω^(ω²+ω), σ+1 < ν ≤ V(S_ω) < V(Q₂), so ν ≠ V(Q₂); canonicalAnswer 2 = unmarkedOrderType). Running: claudep Fable round F1 (κ-index law), Claude lanes K′ dichotomy (gain 2) and Kruskal-vs-covering (RnKruskalCover*).

Current frontier only. History, superseded statements and full scopes stay in
`I1-PROGRAMME.md` §4 and the cited notes. Read `I1-PROGRAMME.md` §1–2 first: "general
I-1" means Carlson's programme, and Candidate A is one formalization of it.

Grades: **[Lean]** kernel-checked here (standard axioms, no `sorry`/`native_decide`);
**[paper]** argument in a note, not formalized; **[open]** no result yet, including
conjectures (marked *conj.*) and running or queued work. Note ids are in
`tracks/A-reflection-algebra/notes/`. Where notes conflict, the later note wins. The
conflicts are listed at the end.

Snapshot: `c74cff6` (A-R1055), 2026-12-15 ~02:10 UTC-6. Other agents are editing
concurrently, so check `git log` for anything newer.

## Main fronts at a glance

**1. Gain 2 (component 8, Candidate A ordinal).** D_ω f0 (0) ≤ gain 2 < ω₁.
- [Lean] Lower: `gain2_calib_position` (A-R1046, `5cd43ac`): Wd < P1 ≤ D_ω f0 (0) ≤ ⨆ m nestValue m ≤ gain 2, and D_ω f0 (0) < nextType (Λ 1) 0 ≤ Λ 2 0 ≤ towerMinimum 2 < howardThreshold (BHO).
- [Lean] Upper: `gain_two_lt_omega_one` (A-R1041, `44a21bd`). This is the only unconditional upper bound.
- [Lean] Conditional only: `gain_two_le_explicit` gives gain 2 ≤ ω^(ω^ψ₀(L_b, 0)) under the unproved `GenForests` and the stated def `CollapseExists` (A-R1052, `980b505`). `blockTerm_gap` suggests the hypothesis fails (*conj.*: the bound is vacuous). Do not cite it as a bound.
- [open] The decisive question is gain 2 ≥ Λ₂(0)? The steering consult's lane 3 is the K′ dichotomy, boxed to two days. If it fails, park at "D_ω f0 (0) ≤ gain 2, BHO comparison open". The notes do not record it as started.

**2. R_n correspondence: index calibration and encoder (components 3, 6, 8).**
- [Lean] Encoder (A-R1053, `71c9126`): `hasValueU_iff`, `eq_encoder_of_recursion` (unique, order-type continuous); `exists_strictMono_iff` (an encoder of all `UnitForest.U` exists ⟺ veblen 2 0 ≤ canonicalAnswer 2).
- [Lean] Index (A-R1055, `c74cff6`): `valueIndex_add`, `valueIndex_P` (ι(T₁) = ε₀), `valueIndex_serial` (ι(V(k,n)) = ε₀·k+n), `encoder_extends_serial`, `valueIndex_An` (ι(A n) = ε₀·ω^n), `answer_gt` (ε₀·ω^ω < canonicalAnswer 2).
- [open] Blocking lemma for ε_ω ≤ canonicalAnswer 2: a strictly monotone ε_j-indexed family of values below B(j), i.e. an R₂ analogue of `principalSum`. *conj.*: ι(W(k,n)) = ε₀^k+n, ι(B j) = ε_j, ι(ν) = ε_ω.
- [paper] Steering §0 (Fable): ι is Carlson's κ-enumeration read backwards, so ι(lh(κ_ξ)) = ξ, ν = lh(σ), and Candidate A rank = κ-index of Core(R₂).
- [open] **Running:** the F1 κ-index law lane (`lanes/claudep/F1-kappa-index/`, started 08:07Z), building new `RnKappaIndex*.lean` files.

**3. The moving-embedding gap (components 1, 2, 7, 8-cardinal, 11, 12).**
- [paper] Steering §4: nothing proved so far depends on an embedding moving an ordinal. Every ordinal calibration sits at or below the pure-R₂ core. The only large-cardinal statement is G31's one-way upper bound, which is consistent with V = L.
- [Lean] The only foothold is A-R1003: `P1Realization.span` against `p1_bare_realization`, which shows that growth comes from application, not from the pattern.
- [open] Steering lane 4 asks whether rank on p₁ in `LevelSystem` agrees with plain Candidate A rank. It is recommended, not recorded as started. Lane 6 is a paper sweep asking what a hard wall is under a moving realization.

## Components

### 1. Formalisms of embedding patterns across the hierarchy
- [Lean] Candidate A (I3 end): Qi BLPs; `Sys`/`ImageSys` (`ReflectionCertificates*.lean`, `ReflectionCompletion.lean`); `DiagramVirtual.exists_countable_exact`.
- [Lean] R_n semantics: finite signed-diagram reflection and finite-chain caps (`RnFiniteDiagramCap`, `d951d70`); the pure R₁/R₂ row-1 interface (`0f581e1`); higher-pair supply (`723af34`).
- [Lean] `RnWilken313.presents_rows`/`agree` (`e687002`): Wilken's signed relations are rows 1 and 2 of every `(· ≤ 2)` presentation with addition off.
- [paper] Arithmetic R₀: the arithmetic first waves (`898a933`) are a diagnostic, not a work lane.
- [open] No formalism for intermediate moving cardinals (measurable beyond L[U], o(κ), Woodin, extenders). No higher recursive finite calculus.

### 2. Reconstruction of embeddings from finite patterns
- [paper] Arity 3 is the least arity at which finite-arity powerset maps determine an elementary embedding; arity 2 fails at a measurable; L[U] has full agreement (`logic-lineages`, `notes/opus-wind-down-review-2026-11-18.md`; hand proof, root-reviewed).
- [open] No reconstruction for extender sequences or higher mice. Nothing new since 2026-11-18.

### 3. Core, isominimal realizations, coverings, recursive calculus
- [Lean] Pure order two (`e687002`, `805fa51`; `I1-RN-CARLSON-313.md`): every valid order-two code has a pointwise least, exact, isominimal copy (`RnCarlson313.isominimal`). Both converses hold below `coreBound` (`RnSignedCore313.coreConverse`).
- [Lean] A-R1048 (`155218e`, Gemini): `all_row_coreAgreement`, `no_proper_higher_row_le_coreBound`, `mem_unmarkedMaxima_iff_carlsonHardWall` (attained values = hard walls below coreBound). A-R1043: `hardWall_of_valueIs`.
- [Lean] Least-cover laws: `not_exact_iff_of_isLeast_two` (A-R1037, row-1 exactness); `revLexMin_isLeast` for `UnitBlocks` (A-R1038); `muCode_isLeast`/`muCode_exact` (A-R1040); `an_isLeast` (A-R1045); rooted, serial, target-to-top and crossing-tail minima (`ef3267b`, `a3a3d78`, `a2f1bb4`).
- [Lean] Candidate A side: Qi validity decidable; countable clean two-leaf (`CleanTwoLeafZFC.exists_countable_clean_twoLeaf_cert`); `ranked_evenRibbon`.
- [open] `coreBound` is defined semantically (main-thread check of steering risk 4), so `unmarkedOrderType_le_coreBound` gives no number. Nothing in Lean ties it to ψ(Ω_ω). unmarkedOrderType = coreBound is open.
- [open] Descriptive normal forms and tracking chains; a recursive core for Candidate A. Which Candidate A constructor corresponds to Wilken's ν? *conj.* (steering): a U-term of rank ξ names the ξ-th ≤₁-component of R₂.

### 4. Well-foundedness (Candidate A rank existence, `general_i1`)
- [Lean] ZFC for `p_BO`, native starters (`d037840`), `Covered`, short patterns, wide clean ribbons. Certificates ⇒ ranks: `CleanRows.clean_ranked_of_cert` (A-R988), `ranked_of_imageCert` (A-R990). Every raw rank is countable: `hasRankRaw_lt_omega_one` (A-R1041).
- [paper] `∀ n, n-iterable ⊢ general_i1` (G31 plus the powerset-free supplier). Internal referee: `I1-G37-REFEREE-VERDICT.md`. No outside review.
- [open] General rank existence in ZFC. Failure reduces to one bad spine, `RawMinimalBadSpine` (`I1-FIRST-BAD-PERMANENT-FRAMES.md`). `gain` is a `Classical.choose`, so every gain-2 statement is about that chosen ordinal.

### 5. WQO under coverings; concrete incompleteness
- [Lean] Negative results on literal syntax: `covers_antichain`, `covers_not_rank_monotone` (A-R993); `lrn_not_rank_monotone` and `noM_covers_not_rank_monotone` (A-R999).
- [Lean] Positive results: `rank_mono_emb` (A-R993, Kruskal embedding on forests); `hn_covers_rank_mono` (A-R999, but there `Covers` = prefix).
- [Lean] `9808a0c`: decidable block-covering WQO on first-wave word codes.
- [open] A WQO for coverings into realizations; a concrete independence statement. Queued idea (steering lane 5): does a Kruskal embedding of U terms give an R₂ covering of their encoded codes? A two-term counterexample would also settle it.

### 6. Comparison, computable order, ordinal notations
- [Lean] All valid order-two codes: `ii3_two_canonical`, `image_eq_canonicalRange`, `effectiveMinimaCompare_two` (`ebb1b16`, `I1-RN-II3-CANONICAL-313.md`). Total computable comparator: `RnCarlson313.test_computable`, `RnSignedCore313.signed_comparison` (`805fa51`).
- [Lean] Candidate A unit forests (all of `UnitForest.U`, below φ(2,0)): `evalU_spec`, `cmpU_spec`, reader `readU_iff` (A-R1047, `2a0945d`); also `normalizeU_spec` (`1933d42`). These are two independent total normalizers with the same scope.
- [Lean] Notations: `orderIsoL1` (A-R1024), a complete computable notation below L(1). `wo_L1_of_tapes_ranked` (A-R1026) is a semantic transfer to L(1). The call-closed computable fragment (`cmpW_rank`, A-R1031; nfM mixed stems, `ef3267b`) still ends at S.
- [open] Independent identification of the order type canonicalAnswer 2 of the complete image (front 2). A general raw-BLP → R₂ bridge. Full TermCall closure, which steering says to pause.
- [open] Steering risk 3: the "complete quotients" ω, ω², ω²·2, ω²·2+ω measure selected families, not coverage of R₂.

### 7. Inner-model iteration and coiteration-comparison
- [open] No iterability, iteration trees or coiteration of embedding patterns. Only the finite critical orbits inside G31 exist.
- [open] Queued idea (steering lane 6, paper sweep): find the analogue of κ-enumeration for finite iterations of a normal measure and for o(κ) = 2.

### 8. Calibration: exact ordinals and two-sided strength
- [Lean] Gain 2: see front 1. Its upper-bound history: atom domination is solved by `move_le` (A-R1052). `no_total_unitLeaf` shows unitLeaf needs a side condition. Paused per steering: the evq cap (A-R1049, blocked at U-head) and further header designs.
- [Lean] Pure-R₂ values: first pair `firstPair_eq_of_presents` (A-R1032: ε₀·ω, ε₀·(ω+1)). `T_eq`/`V_eq` (A-R1040: T_k = ε₀·(ω·k+1)). `A1_leastTop_pure` (A-R1043). `val_succ_eq`, `iSup_val` = ε₀·ω^ω (A-R1045).
- [Lean] Shared roots and the chain: `value_eq_rootMin` (A-R1054, `53210e7`): W(k,n) = R_k + ε₀·(ω·k+1) + n, with R₁ = ε₀ (`rootMin_one`). `omega_sq_lt_shared` (A-R1050): ε₀·ω^(ω²) < W(k,n) for k ≥ 2. `chain`: W(k,n) < B(1) < … < σ < C(k,n) for k ≥ 2.
- [Lean] Above σ: `iterationSup_not_valueIs` (A-R1043; σ is not attained). `sigma_hierarchy` (A-R1051, Gemini): σ < ν ≤ V(Q₂) < V(P₃) = V(D_lim) < v₅ < C(2,0). `v5_not_least_above_sigma`.
- [open] B2: R_k = ε₀^k for k ≥ 2 (*conj.*). The numerical values of σ, ν and B(j). Is ν = V(Q₂)? *conj.* (steering): σ = ε_ω, ν = ε_ω·(ω+1)+1, ν ≠ V(Q₂). The steering author flags the V(Q₂) reading as unreconciled.
- [Lean] Proof-theoretic lower bounds: rank existence ⟹ WO(ONote); L(1) < otp(AddressLT) (A-R992). A Γ₀ call-tree bound (A-R1001).
- [paper] ACA₀ ⊬ rank existence; ATR₀ does not prove the SVO stage ranked (A-R992). Cardinals: G31 one-way upper bound, length L ⇐ (L+1)-iterability, in V = L.
- [open] r(p_BO) = ψ(Ω_ω)? r(p_init)? A reverse-mathematical lower bound and a level-by-level large-cardinal correspondence are open.

### 9. Categoricity across ambient hierarchies
- [paper] Obstructions for pure-order Candidate A: no largest reflection system; no pure-order definable predicate certifies `twoLeaf` (`I1-G32-PURE-ORDER-OBSTRUCTION.md`).
- [open] Whether arithmetic R₀ or another formalism restores categoricity. Nothing queued.

### 10. Proof-theoretic use (ranked β-calculi, ordinal analyses)
- [open] Untouched. The relevant inputs would be the notations of component 6 (below L(1) and φ(2,0)). The RCA₀-style syntax-only linearity is not written (A-R1019, A-R1024).

### 11. Complement to inner model theory
- [paper] Arity-3 reconstruction in L[U]. G31's hypotheses are consistent with V = L.
- [open] No systematic link to extender sequences, fine structure or core models K. If steering §0 is right, Candidate A ordinals present pure R₂ (regime 2), not the I3 end. Steering risk 7 says to tell the user this plainly.

### 12. Functorial / algebraic unification and Laver tables
- [Lean] A-R1003 (`LaverFBridge.lean`): `rowActs_app`; `P1Realization.span` (θ₄ ≥ θ₀ + 256) against `p1_bare_realization` (θ₄ = 4); `laver_wf_iff`; `laver_F_total_of_wf`; `wf_on_leveled`.
- [paper] The converse of `laver_F_total_of_wf` is cited from Dougherty–Jech 4.4 and not formalized. Totality of Qi's f does not give totality of Laver's F (`I1-G36-LAVER-F-INTERFACE.md`).
- [open] Whether f ⇔ F, in either direction. A level supplier for Candidate A. No unifying reflection algebra with dilators/ptykes or ultrafilters. Steering lane 4 (front 3) is the next step.

## Most recent checkpoint notes (newest first)

- `tracks/A-reflection-algebra/notes/A-R1055.md`: index calibration (draft `notes/drafts/I1-RN-INDEX-CALIBRATION-draft.md` §5 has the exact blocking lemma)
- `tracks/A-reflection-algebra/notes/A-R1054.md`: relative-wall shift and W(k,n) via R_k (draft `I1-RN-SHARED-EXACT-draft.md`)
- `tracks/A-reflection-algebra/notes/I1-STEERING-FABLE-2026-12-15.md`: steering, the κ-index reading, ranked lanes and risks
- `tracks/A-reflection-algebra/notes/A-R1053.md`: Candidate A → R₂ encoder
- `tracks/A-reflection-algebra/notes/A-R1052.md`: gain-2 collapse route (draft `I1-GAIN2-COLLAPSE-draft.md` has the header conditions)
- `tracks/A-reflection-algebra/notes/A-R1051.md`: σ hierarchy (Gemini Lean)
- `tracks/A-reflection-algebra/notes/A-R1048.md`: all-row core agreement (Gemini Lean)
- `tracks/A-reflection-algebra/notes/A-R1046.md`: current gain-2 lower bound
- `tracks/A-reflection-algebra/notes/I1-UNITFOREST-TOTAL-NORMALIZATION.md`: `normalizeU` (`1933d42`)
- `tracks/A-reflection-algebra/notes/I1-RN-SIGMA-CUT.md`: v₅ and the complete-image index law (`ebb1b16`)
- `tracks/A-reflection-algebra/notes/I1-RN-II3-CANONICAL-313.md`: `ii3_two_canonical` (`ebb1b16`)
- `tracks/A-reflection-algebra/notes/I1-RN-CARLSON-313.md`: signed core converses (`805fa51`)
- `tracks/A-reflection-algebra/notes/I1-RN-COMPATIBLE-BOUNDARY-CHECKPOINT.md`: V/W/B assignment (`ef3267b`)
- `lanes/claudep/F1-kappa-index/PROMPT.md`: the running κ-index lane (REPORT.md appears when it finishes)

## Conflicts and superseded statements found

1. `I1-PROGRAMME.md` (row 8 and "Current complete canonical-value boundary") says "ν ≤ v₅" and "identifying ν with v₅ remains open". A-R1051 is later and settles both: it proves ν ≠ v₅ (`v5_not_least_above_sigma`) and sharpens the bound to ν ≤ V(Q₂) < v₅. The open question is now ν = V(Q₂)?
2. A-R1037 leaves the row-2 half of CoreConverse (FiniteExtensionReflection) open as a conjecture. `805fa51` (`RnSignedCore313`, later) proves both converses below coreBound, so that conjecture is closed there.
3. A-R1053 says "unconditionally ω^(ω+1) ≤ canonicalAnswer 2". A-R1055 improves this to `answer_gt`: ε₀·ω^ω < canonicalAnswer 2.
4. Two total `UnitForest.U` normalizers exist with the same scope: A-R1047 (`evalU_spec`, `2a0945d`) and `normalizeU_spec` (`1933d42`). They are duplicate results, not a conflict.
5. The steering predictions (σ = ε_ω, ν = ε_ω·(ω+1)+1, V(Q₂) = φ(2,0)·(ω²+2)) come from OCR of Wilken 2021. Their author could not reconcile the V(Q₂) line with Wilken's Lemma 3.2. The predictions are targets, not facts.
6. Gain-2 predictions disagree. The lower-bound side points near nextType (Λ 1) 0, below BHO. The collapse heuristic in A-R1052 points above BHO. Neither prediction is evidence (steering §2).
