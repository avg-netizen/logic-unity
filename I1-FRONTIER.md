# I-1 frontier, by component (2026-12-15)

> **A-R1140 (Opus 5.5 Lean, `W20` — 20-round Wilken 2021 campaign finale):** Wilken 2021 §3.2 `CoreRest42` reachability, TS-membership, and single-crux closure (`Wilken2021Thm336Final{Reach,Lift,Case,LexMax,Crux,}`, 1,858 lines, 59 theorems): proves `reach_cov`, `case42_lamTS`, and all Case 4.2 lift bookkeeping unconditionally, reducing **all five clauses of Theorem 3.36(1,2,3)** across all of `P ≃ TS` to a single 4-point `μ`-coherence lemma `MuCruxAll` (`thm_3_36_full_of_crux`, or equivalently `MtsLexMaxAll` = Lemma 3.29(3) / `MtsRejectAll`). Closes the 20-round clean-room Wilken 2021 campaign (`W1`–`W20`: **74 modules, 23,874 lines, 1,060 verified theorems**, zero warnings/axioms beyond standard triple).
> **A-R1139 (Opus 5.5 Lean, `W19`):** Wilken 2021 §3.2 Case 3, Case 4 (`n₀ = 0`), and Case 4 `<lex` closure (`Wilken2021Thm336Rest{Sk,Case3,Case3Lift,Case4Lex,Case4Zero,}`, 1,721 lines, 74 theorems): proves `skAt_tracking`/`skAt_reject`/`skAt_last`, **full Def. 3.35 Case 3** (`core_case3`), **full Def. 3.35 Case 4 `n₀ = 0`** (`core_case4_zero` via converse base change `tsBase_step_of_single`), unconditional **`case4_lex`** (`h <lex α⌢β`), and reduces **all of Theorem 3.36(1,2,3)** to the single subcase **`CoreRest42`** (`n₀ > 0` TS-membership + lift, `thm_3_36_full_of_rest42`).
> **A-R1138 (Opus 5.5 Lean, `W18`):** Wilken 2021 §3.2 `<lex` termination & Case 2 closure (`Wilken2021Thm336{Wf,Step,Core,Case2,Case2Lift,}`, 1,424 lines, 52 theorems): proves unconditional well-foundedness of `<lex` on every `λ-TS` (`lamTS_acc`, eliminating the `lSeq`/`ht` measure), discharges the induction, shape facts, and **Def. 3.35 Case 2 on all of `TS`** (`core_case2`, also closing W17's `γ < α < γ^ω` band), and reduces **all of Theorem 3.36(1,2,3)** to `CoreRest` (Cases 3 & 4, `thm_3_36_full_of_rest`).
> **A-R1137 (Gemini Lean, Front 2):** General Raw-BLP → `R_n` order-type-continuous encoder (`HasValueRaw`) and unconditional `Roots` → `R₂` bridge through `smallVeblenOrdinal` (`RnEncoderRawBLP`, 696 lines).
> **A-R1136 (Gemini Lean):** General `R_n` (`k ≥ 1`) `≤_k`-component partition (`MinK`/`rootK`/`CompK`), `lh_k` reach, pure-`R₂` `lh₂` calibration across serial & beyond-core epochs, and pure-`R₃` transfer through `coreBound·ω^(ω·2)` (`RnRowKComponents`, 876 lines).
> **A-R1135 (Gemini Lean, Component 5):** Finite-label gap-condition Kruskal (`gTree_wqo`), covering-WQO for all valid order-1 patterns (`RF₁`) and bounded-`<₂`-depth order-2 patterns `RF₂(k)` (`RnRespectingForestWQO`, 1,578 lines).
> **A-R1134 (Gemini Lean, II-4):** Extends `E'` rank-faithfulness to `FragNExt` (curing leaf-init & nested-`ε_j` init obstructions), proves sharpness of `NoEmptyUnit`, and calibrates `BelowEpsFan` (`RnNodeFaithfulNestBoundary`, 2,266 lines).
> **A-R1133 (Gemini Lean):** Sharp Wilken 2021 §3.1 lower bounds in pure `R₂` for `(n+1)`-forks (`φ(n+1,0)·(ω^(n+1)+n+1)`), `Q₂` (`φ(2,0)·(ω²+2)`), `P₃` (`φ(ω,0)·(ω^ω+ω)+1`), and `G₀` (`Γ₀·(ω^ω+ω)+Γ₀`) (`RnSharpWilkenLandmarks`, 874 lines).
> **A-R1132 (Gemini Lean, II-7):** Iterated `P₃` chains at `coreBound·ω^(ω·(k+1)+n)`, global `ShiftWall` induction, and pure-`R₃` transfer/agreement through `coreBound·ω^(ω²)` (`RnBeyondCoreOmegaPowOmegaSq`, 3,338 lines).
> **A-R1129–1131 (Gemini Lean, Front 1):** Unconditional ZFC calibration of `O15Gain2.inner` & `BOCutSeries.gain 2` above `psi (band Ω) 0`: Veblen-closed `psi2` past `band (ω^(Ω^ω))` (`Gain2InnerCollapse`) and `veblen 2 (Ω+1)` (`Gain2QueryVeblen`), culminating in Veblen+`Γ`-closed `psiV` proving **`psiV (deriv (Γ_Ω) 0) 0 ≤ BOCutSeries.gain 2`** (`Gain2VeblenCollapse`, 2,599 lines).
> **A-R1128 (Gemini Lean, Component 12):** Formalizes Dehornoy `∂`-confluence, `<_L`-trichotomy, and full **Dougherty–Jech Theorem 4.4** + converse of `laver_F_total_of_wf` (`LaverDoughertyJech`, 771 lines, closing A-R1003's `[paper]` gap).
> **A-R1127 (Gemini Lean, Components 8 & 12):** Extends A-R1097's Hardy visibility and conditional Laver-`F` lower bound unconditionally from `φ(ω, 0)` to **`Γ₀`** (`HardyVisibilityGamma0`, 2,605 lines: `fsΓ`, `hardy_visibility_gamma0`, `hardy_F_of_rank_gamma0`).
> **A-R1126 (Gemini Lean, Front 2):** Closes the exact numerical values of `σ`, `ν`, `B(n)`, and `ι(ν)` unconditionally in pure `R₂` (`RnSigmaExactUnconditional`, 2,192 lines): **`σ = ε_(ω^ω)`**, **`ν = ε_(ω^ω)·(ω+1) + ω + 1`**, `B(n) = ε_(ω^n)·(ω+1) + n`, `valueIndex ν = ε_(ω^ω)`.
> **A-R1125 (Opus 5.5 Lean, `W17`):** Wilken 2021 §3.2 full **Lemma 3.22** & **Lemma 3.31** (`Wilken2021TSBijection{Mono,Hat,Eval,}`, 1,570 lines, 52 theorems): unconditional `lemma_3_22_full` / `tsExt_strictMono` / `tsExt_injective` / `tsExt_lex_iff` on all of `P`, full `lemma_3_31` (`β̂ ≤ α̂`, `λ < α̂`), unconditional **Theorem 3.36(1,2)** on all of `M` (`thm_3_36_mult`) + Def 3.20.2.1 joins, and reduction of all of Thm 3.36 to `tsExt (evalO s) = s`.
> **A-R1124 (Gemini Lean):** closes A-R1106's `LimitAtoms` unconditionally in pure `R₂` (`RnLimitAtoms`, 1,086 lines) via `Σ₂` reach-and-avoid reflection (`sigma2_reach_avoid_ex`), proving `Roots rows (ε_N)` and `Pr rows N (ε_N·ω) (ε_N·(ω+1))` for all `N : ℕ`, plus `OpenWall`/`Roots`/`ε_ω·ω <₂ ε_ω·(ω+1)` at `ε_ω`.
> **A-R1123 (Gemini Lean, II-4):** closes A-R1105's open WQO for `E'` on all of `UnitForest.U` (`RnNodeFaithfulBNestWQO`, 657 lines: global `E'_pattern`, `E'_wqo`, `E'_wqo_value`) and refutes raw unnormalized `EmbL → CodeCovers` for both `E` and `E'` (`not_embL_E_covers`, `not_embL_E'_covers`).
> **A-R1122 (Opus 5.5 Lean, `W16`):** Wilken 2021 §3.2 full **Lemma 3.21** & **Theorem 3.36** structure (`Wilken2021TSIso{Sound,Mono,Persist,Seg,}`, 1,615 lines, 37 theorems): `tsBase_mem_TS`, `tsExt_mem_ExtTS`, `lemma_3_21_full`, `tsBase_prefix_of_mu_gen`, **Lemma 3.22** for all `α < γ` with `γ ∈ M ∪ [τ, τ^ω]` (`lemma_3_22_gen_left`, `tsExt_strictMono_mult`), and **Theorem 3.36(2,3)** reductions + root/quot/below-`ε₀` instances.
> **A-R1121 (Astra 6.3 Lean, `W15`):** Wilken 2021 §3.2 evaluation machinery (`Wilken2021Eval{MNF,Loc,Cov,Hat,Sk,}`, 874 lines, 37 checks): unique MNF (`mnfFactors`/`truncMNF`), **Def 3.27–3.35** (`mts`, `hatOp`, `sk`, `hOp`, well-founded `WidthLex`/`lSeq`, `evalO` with all 4 equations), **Lemma 3.29(2,3)**, and **Lemma 3.32**.
> **A-R1120 (Astra 6.3 Lean, `W14`):** Wilken 2021 §3.2 `MuEdgeLoc` & MNF split (`Wilken2021TSFull{,Split,Sound}`, 497 lines, 4 public theorems): `muEdgeLoc_holds`, unconditional **Lemma 3.26** (`lemma_3_26`), full `τ ∈ E₁` (including `τ = 1`) `bar_mnf_split`, `muBase_between`, and insertion invariant `doInsert`.
> **A-R1119 (Astra 6.3 Lean, `W13`):** Wilken 2021 §2.3/§3.1 closure (`Wilken2021MuBase{,Comm,Trans}`, 723 lines, 15 theorems): **Lemma 3.10** (`π_{γ,α}⁻¹(μ^τ_γ) ≤ μ^τ_α`), **Lemma 3.5(a) final clause** (`chi Ω (lambdaOp Ω A x) = chi Ω x`, completing all 6 clauses), and **full Lemma 2.48(e)** (`lambdaOp_base_comm_full` for all `x`, including `argD ≠ 0`).
> **A-R1118 (Astra 6.3 Lean, `W12`):** Wilken 2021 §3.2 tracking sequences (`Wilken2021TS{,Assign,Sound,Factor,Ext,Cover}`, 676 lines, 25 theorems): **Def 3.16–3.20 & 3.24–3.25** (`IsTS`/`IsRS`/`IsLamTS`/`IsExtTS`, `tsMult`/`tsBase`/`tsExt`, `IsMuCover`), `SeqLexLT`, **Lemma 3.21(1)** + multiplicative soundness, `tsExt_mem_of_mult`, `isMuCover_subseq_loc_iff`, and `muCover_repeat_obstruction`.
> **A-R1117 (Astra 6.3 Lean, `W11`):** Wilken 2021 §2.3 **Lemma 2.50(1,3,4)** (`Wilken2021Cof`, 493 lines, 10 theorems): exact `cofRank` characterization of `bar`, full epsilon & corrected non-epsilon Lemma 2.50(1), `bar_trans` (2.50(3)), `fineLoc_trans` (2.50(4)), plus Lean counterexample `bar_lambda_counterexample` to the literal unraised non-epsilon endpoint of 2.50(1).
> **A-R1116 (Astra 6.3 Lean, `W10`):** Wilken 2021 §3.1 `μ_τ` & Lemma 3.14 (`Wilken2021Mu{Probe,Normal,Laws,,Chi,Lambda}`, 892 lines, 23 theorems): `IT.divideOmega`, **Def 3.6** (`muOp`, `muBase`, `muOp_independent`), **Def 3.15** (`muExt`, `lambdaExt`, `lambdaUpsilon`), **Lemma 3.5(b)**, **Lemma 3.7** (`μ < α⁺ ∧ μ < oneInf`), **Lemma 3.8** (`μ` translation), and full **Lemma 3.14(a–d)** (`ι(Δ) = ̺^α_{μ^τ_α}`).
> **A-R1115 (Astra 6.3 Lean, `W9`):** Wilken 2021 §2.3 semantic translation & `α⁺` (`Wilken2021Trans`, 808 lines, 9 theorems): `alphaPlus_eq_thetaLim_alpha` (`α⁺ = ϑα(Δ)`), `iotaT_argD_lt_alphaPlus` (closes **Lemma 2.46(a)**), unconditional **Lemma 2.48(b)** (`λ^τ_α < α⁺`), semantic translation `TRestr_trans`/`theta_trans`/`argD_trans`/`tail_trans`/`zetaDeg_trans`, and **Lemma 2.48(d)** (`λ^τ_β = λ^α_β` on `(α, α⁺)`).
> **A-R1114 (Astra 6.3 Lean, `W8`):** Wilken 2021 §3.1 base commutation & `υ`-segments (`Wilken2021{ChiBase,UpsilonInf}`, 615 lines, 25 theorems): full **Lemma 3.4** (`χσ ∘ π = χτ`), full **Lemma 3.13** (`π ∘ ̺τ = ̺σ ∘ π`), ladder-independence of `oneInf`, **`τ^∞ ∈ Im(υ)`** for all `τ ∈ E₁`, and **Def 3.23** (`upsilonSeg` + `infOp_eq_upsilonSeg`).
> **A-R1113 (Opus 5.5 Lean, `W7`):** Wilken 2021 §2.3 fine base-change & cofinality operators (`Wilken2021{BaseFine,Iota}`, 1,997 lines, 90 theorems): completes **Lemma 2.44 / 2.50.2** (`π` commutes with `·̄`, `fineLoc`, `log`, `logend`, `ζ`), full **Lemma 2.51** (`ω^ζ` & `π(ω^ζ) = ω^{π ζ}`), **Def 2.45** (`Tτ↾α`, `ι_{τ,α}`, `λ^τ_α`), **Lemma 2.46(a)** (`Tτ↾α ≃_{(<,+)} Tα`), full **Lemma 2.47**, and **Lemma 2.48(a)** + non-`ε` **2.48(b,e)**.
> **A-R1112 (Opus 5.5 Lean, `W5`):** Completes Wilken 2021 §2.2 (**Lemma 2.40**) & formalizes §2.3 base transformation `π_{σ,τ}` (**Def 2.43**, **Lemma 2.44** order/`+`/`ϑₖ`/`*`/`Par`/`loc` isomorphism, inverse, composition for arbitrary ladders) (`Wilken2021{FineLex,BaseChange,BaseAdd,BaseLoc}`, 1,618 lines, 83 theorems).
> **A-R1111 (Opus 5.5 Lean, `W6`):** Wilken 2021 §3.1 (`χτ`, `̺τ`) & §1 `υ`-hierarchy (`Wilken2021{Chi,Upsilon}`, 1,263 lines, 119 theorems): `tEnd` uniqueness, walk-based **Def 3.3** (`chi` / `chiDual` with all 4 clauses verbatim), base-change-free **Lemma 3.5(a)** (+ Lean counterexample `lemma_3_5a_logend_fails_at_one` at `τ = 1`), **Def 3.11 / Lemma 3.12** (`rhoOp`), **Def 3.15** (`chiExt`/`rhoExt`), general `baseΩ τ`/`infOp τ = τ^∞` on all of `Ord`, normal function **Def 1.5** `upsilon` (`upsilon 1 = oneInf stdΩ`, unique `υ`-segments, `upsilonOmegaSq`).
> **A-R1110 (Opus 5.5 Lean, `W4`):** Wilken 2021 §2.2 fine localization & log/zeta (`Wilken2021{FineLoc,Log}`, 1,499 lines, 102 theorems): **Lemma 2.30** (+ `η ≤ 1` exception), **Def 2.34** (`bar`), **Lemmas 2.36–2.37** (+ `τ = 1` star exception), **Def 2.38** (`fineLoc`), **Lemma 2.39**, exact level-0 `ϑτ(η) = ω^expoT`, **Lemma 2.41** (corrected 4.10 confirmed), and **Def 2.42** (`zetaDeg`).
> **A-R1109 (Opus 5.5 Lean, `W3`):** Wilken 2021 limit-level comparison & §2.2 ordinary localization (`Wilken2021{LimCompare,Subterm,Localization}`, 1,563 lines, 112 theorems): **Lemma 2.26** (`thetaLim`/`starLim`), **Lemma 2.29**, semantic `Sub`/`PSet` & `starLim_isGreatest_P` (Def 2.23 / Rem 2.25.3), **Lemma 2.31**, **Def 2.32** (`loc`), **Lemma 2.33(a,b,c)**, and **Lemma 2.35** (`loc_lex`).
> **A-R1108 (Gemini Lean, II-7):** proves the complete `<₁`/`<₂` structure at every `Lω n = coreBound · ω^(ω+n)` (pre-limit `ω`-fork, sharp `P₃`, exactly `n` post-`P₃` `<₂`-reentries, global `ShiftWall` at `Tω n`), raising the pure-`R₃` `<₃`-source lower bound and `R₃`/`R₂` agreement through `succ(coreBound · ω^(ω·2))` (`RnBeyondCoreOmegaMulTwo`).
> **A-R1107 (Opus 5.5 Lean, `W2`):** completes Wilken 2021 §2.1 (`Wilken2021{Compare,Segment,EndExt,Limit}`, 1,332 lines, 74 theorems): ANF closure (2.3c), semantic `star` (`α*`), injectivity & comparison (2.10), `hull_closed` (2.11), **Theorem 2.13**, **Lemma 2.15** end-extension, **Theorem 2.18**, **Cor 2.19**, and `TLim_zero_iff_lt_oneInf` (`Tτ ∩ Ω₁ = oneInf`).
> **A-R1106 (Lean):** ε₁ is an open wall and every block root ε₁·k reaches across its block; `Roots rows ε₁` ⟺ LimitAtoms (one Σ₂ atom of ε₁·ω, open), which gives ε₁·ω <₂ ε₁·ω+ε₁.
> **A-R1105 (Lean, II-4):** B(j) keys break E (`not_faithful_pair`); E' (inits laid inside their pair) is rank-faithful on serial/A_n/shared ∪ repeated 0 j ∪ source k (`faithfulNest`) and cures the finite-init obstruction; WQO for E' open.
> **A-R1104 (Opus 5.5 Lean, `W1`):** clean-room ordinal-only Wilken 2021 §2.1 (`Wilken2021{Hull,Theta,OneInf,R2Bridge}`, 836 lines, zero `Partrec` boilerplate): `Ladder`, Def 2.1 hulls `Cⁿₘ` & `ϑⁿₘ`, Lemmas 2.2/2.3/2.7, `ϑⁿₘ(0) = Ωₘ`, `ϑⁿₘ(1) = Ωₘ·ω`, Def 2.12/2.17 `oneInf = 1^∞ < ω₁`, and `first_band` bridge (`ω = ϑ₀(1) ≤ coreBound`).
> **A-R1103 (Gemini Lean, Component 10):** closes both syntax-only linearity items of Component 10 — `TransfiniteVeblenCodeOrder` (below `L(1)`) and `EffectiveSelfIndexedEpsilonOrder` (below `φ(2, 0)`, plus syntactic `power`/`plus`/`nextEpsilonIndex` algebra), with zero transitive dependence on `Ordinal`/`Cardinal`/`eval`.
> **A-R1102 (Gemini Lean):** Carlson–Wilken tracking-sequence eq. (1) (`RnCarlsonWilkenTracking`, global non-`<₂`-source of `Min1`, hard-wall limit dichotomy) and normal-function recursion of Carlson's `κ`-enumeration (`RnKappaRecursion`, hard-wall shift laws, 4-way TFAE for `unmarkedOrderType = coreBound`, complete pure-`R₁` calibration).
> **A-R1101 (Gemini Lean):** unconditional Small Veblen Ordinal lower bound in pure `R₂` (`RnSmallVeblenOrdinal`: `smallVeblenOrdinal ≤ canonicalAnswer 2 = unmarkedOrderType`).
> **A-R1100 (Gemini Lean, II-7):** corrects A-R1095's scope caveat — `Lw = coreBound · ω^ω` has no `<₂`-target above `Mw`, `W0 = Mw + 1` is a global `ShiftWall`, and every proper pure-`R₃` `<₃`-source satisfies `coreBound · (ω^(ω+1) + 1) < a` with `R₃`/`R₂` agreement through `succ(coreBound · (ω^(ω+1) + 1))` (`RnBeyondCoreShiftWall`).
> **A-R1099 (Astra 6.3 Lean, `O1`–`O15`):** resolves the Front 1 Bachmann–Howard disagreement unconditionally in ZFC — `(⨆ t, (evq t []).val 0) < liftBill 0 < towerMinimum 2 < howardThreshold = psi (band 1) 0 = r (child 1) < r (child 2) = psi (band howardThreshold) howardThreshold < r KPRoot = psi (band Ω) 0 < (⨆ n, (psi (band Ω))^[n] 0) < BOCutSeries.gain 2 = mass (ht (run inner .z)) < ω₁`, and `∀ t, psi t 0 < BOCutSeries.gain 2` (`O1Gain2*`–`O15Gain2*`).
> **A-R1098 (Lean + literature, II-6):** least additive <₂-pair = (e(ω), e(ω+1)) given Wilken's base-change hypothesis (`first_pair_of_baseChanges`); additive analogue of ε₀·ξ <₂ ε₀·(ξ+1) proved from it.
> **A-R1097 (Lean):** Hardy visibility to φ(ω,0) for inputs m ≥ 2 (`hardy_F_of_rank_phiOmega`: total F ⇒ 2^(H_α(m)) ≤ F(m+|P|), α < φ(ω,0)); m = 1 fails (`dom_fails_at_one`).
> **A-R1096 (Lean, II-4):** normalized node encoder E: WQO under covering on all unit forests (`E_wqo`) and rank-faithful on serial ∪ A_n ∪ shared (`faithful`); finite inits block faithfulness beyond (`E_not_faithful_outside`).
> **A-R1095 (Gemini Lean)** proves the first infinite (`ω`-branch) beyond-core `<₂`-fork at `Lw = coreBound · ω^ω`, its limit target `Mw = coreBound · (ω^ω + ω)`, the first beyond-core `P₃` configuration `Lw <₂ Mw <₁ Mw + 1` with sharp `<₁`-reach (`∀ z > Mw + 1, ¬ rows 1 Mw z`), and transfers all of it plus `R₃`/`R₂` agreement through `Mw + 2` (and `Mw + 1 < a` for every proper `<₃`-source `a`).

> **A-R1094 (Gemini Lean)** raises the strict lower bound for every proper pure-R₃ row-three source to coreBound·ω^ω. In pure R₂, coreBound·ω^n has exactly n proper row-two targets.

> **A-R1092–1093 (Lean)** give N+ω < N·ω^(ω²) ≤ rank(KPRoot) ≤ gain 2 for N = supₘ nestValue(m). The comparison with nextType (Λ 1) 0 remains open.

> **A-R1090–1091 (Gemini Lean)** give a total unit-forest rank encoder, Γ₀ < φ(ω,0,0) < canonicalAnswer 2 and a strict lower bound of coreBound·ω² on proper pure-R₃ row-three sources.

> **A-R1089 (Lean)** gives D_ω f0(0) ≤ supₘ nestValue(m) ≤ rank for every K′ limit child, strictly improving its direct evq reading. A-R1092–1093 improve the global bound.

> **A-R1085/1086 (Lean)** give ν = lh(σ) = V(S_ω) = σ·(ω+1)+ω+1 and R_k = ε₀^k for k ≥ 1. The κ-index of R_k equals ε₀^k and the encoder preserves every rooted key. See [the four-point proof](tracks/A-reflection-algebra/notes/A-R1085.md) and [the root and index proofs](tracks/A-reflection-algebra/notes/A-R1086.md).

> **A-R1088 (Gemini Lean):** ε_{ω^ω} < canonicalAnswer 2 (encoder defined up to rank ε_{ω^ω}); every pure-R₃ <₃-source > coreBound (υ₁). Astra A-R1085/86: ν = σ·(ω+1)+ω+1 = V(S_ω); R_k = ε₀^k, W(k,n) = ε₀^k+T_k+n.
> **A-R1087 (Lean):** upper witnesses — Σ₂ part done in general (`pair_of_roots`, `blockIso`); σ = ε_{ω^ω} ⇐ two row-one reach facts per n (`sigma_eq_of_steps`); next: `Roots rows ε₁`.
> **A-R1084 (Gemini Lean):** node values are wrapper-invariant and not rank-faithful (identical codes at different ranks; constant rank with values cofinal in σ; order reversal) — the node encoder's flattening of init and limit forest.
> **A-R1083 (Lean, II-7 opened):** pure R₃ initial reduct for every n (`lower_agreement_of_diagonal`), every <₃-source > ε₀·(ω+1); Wilken 2020: least <₃-pair υ_{ω²} <₃ υ_{ω²+2} (literature); remaining lower bound reduced to a pure-R₂ statement beyond the core.
> **A-R1081/1082 (Lean):** Hardy visibility below ε₁ (total F ⇒ 2^(H_α(m)) ≤ F(m+|P|), α < ε₁); **ε_{ω^ω} ≤ σ**, and σ = ε_{ω^ω} ⇐ upper witnesses (U_n) (open, smallest case n = 1).

> **A-R1076 (Fable F7, Lean):** depth-(k+1) nests have top ≥ ε_k for all k; **ε_ω < B(1) and ε_ω < σ** unconditionally (σ ≠ ε_ω); candidate σ = ε_{ω^ω} (hand).

> **A-R1073 (Fable F6, Lean):** nest lemma — c <₂ b, c ≤₁ b+1 ⇒ <₂-nests of every finite depth below c; sup_k T(k) < B(1); B(1) > ε_ω reduced to ε_k ≤ T(k) (least nest tops), blocked at k = 1.

> **A-R1071 (Lean):** f(p_BO, m) < f(gainLimit, m+1), pinned above by 2^m−1 gainTwo-iterates of f(gainLimit, m); G35 splice no-go pushed to ω^(ω²)+cutoff+cutoff.

> **A-R1069 (Fable F5, Lean):** G35 — no coherent limit splice (no seeds, no limit union) below edge = ω^(ω·3)+cutoff+cutoff; suitable rows have shared pin ≥ edge; cap colours S^e_k empty there.

> **A-R1079 (Lean):** realized keys have 2^pivot ≤ depth and big period; parent lemma: SameCapBlock ⟺ JumpBlock ⟺ BigBlock; total F + BigValBlock ⇒ rank existence; BigValBlock ⟺ SameCapBlock open.
> **A-R1081 (Lean):** Hardy visibility — H_α(m) ≤ f(pat, m) and, under total Laver F, 2^(H_α(m)) ≤ F(m+|P|) for every α < ε₁ (`hardy_F_of_rank_eps1`); all of φ(ω,0) conditional on two named lemmas (V1, V2).
> **A-R1078 (Lean):** moving-order rank dominates Candidate A rank (`rank_le_acc_rank`; any ordinal depth chart has height > every rank up to two adjacent rail heights, `valid_rank_lt_height`) — the first ordinal read off the moving structure (conditional on the block).
> **A-R1077 (Lean + literature):** the moving route's block (via the antitone law/ValBlock) forces π_n(1) ≤ π_n(2) (`genPeriods_of_valBlock`) — Laver's I3-only result, open in ZFC (Dehornoy's Question 1); with total F (⟺ π_n(1) → ∞, also I3-only) the route needs both. A ZFC proof of the block would answer an open Laver-table question.
> **A-R1075 (Lean):** the route's necessary antitone law ⟺ `UChainPeriods` (π_n(u_(s+2)) ≤ π_n(u_(s+3)), a closed Laver-table period statement; true under I3 by hand; checked n ≤ 11); HighKey/ValBlock ⇒ it; transport identities alone do not give band 0. *Caveat:* such period inequalities may be known only from I3 (unchecked).
> **A-R1074 (Lean):** ValBlock ⟺ SameCapBlock ⟺ odd-key block; any bounded residue class is equivalent to the full block (`sameCapBlock_iff_residueBlock`); HighKey is necessary, sufficiency open; RealizedBlock remains the only formally weaker target.
> **A-R1072 (Lean):** SameCapBlock ⟺ an ordinal depth realization (`block_iff_realization`); a limit LD structure with Laver–Steel at each limit cap suffices (`general_rank_of_F_and_limit`) — the I3-side content (paper: needs Σ¹₁-elementarity / E₁-type hypotheses, unverified).
> **A-R1070 (Lean):** sharpened to total F + `ValBlock` (realized valuation keys) ⇒ every valid pattern ranked; ValBlock ⟺ NumLess well-founded on HighKey and on LowKey; the fixed region does not suffice (`realized_escape`).
> **A-R1068 (Lean): total Laver F + `SameCapBlock` ⇒ every valid pattern ranked** (`general_rank_of_F_and_block`); SameCapBlock = well-ordering of the direct limit of finite depth chains under the Laver-table `depthMap`, per orbit of cap tops; branch (i) (A-R1067) is its dyadic special case.
> **A-R1066/1067 (Lean):** Laver-F converse needs tapes of unknown rank (any ranked supplier family would prove F total); transported-cap half of Dot's route ⟺ well-founded bands of the critical-level direct limit along u_(n+1)=u_n·u_n (`capLT_wf_iff_bands`), necessary for the route (`bands_of_accessible_roots`).
> **A-R1065 (Fable F4, Lean):** ε₀·ω^(ω²·2) ≤ B(1), ε₀·ω^(ω²·2+ω) ≤ σ; σ = ⨆ E(n+1) reduced to two landmark lemmas; hand candidate σ = ε_{ω^ω} (ε_ω ruled out by hand), R_k = ε₀^k (hand).

> **A-R1062–1064** (`2db7eeb`) establish the ε₀ landmark and a test for σ, prove R_k·ω^ω ≤ R_(k+1), and cap the K′ iterates under evq. A-R1086 settles the shared roots. The numerical value of σ remains open.
> A-R1056 gives ε₀·ω^(ω²+ω) ≤ σ and σ+1 < ν ≤ V(S_ω) < V(Q₂). A-R1057 identifies ν = lh(σ).

> **Canonical native core (Dec 15, Lean):** the entire strip below C+C is exact, where C=ω^(ω²), and the first infinite-scale terminal map C→C+C is verified. The [powered-cut proof](I1-FIRST-INFINITE-WAVE-PROOF.md) does not supply a G35 moving-tail overlap. The next strip and the endpoint 3C are also exact: the checked [first shared-head phenomenon](I1-FIRST-SHARED-HEAD.md) repeats the head C at 2C and 3C and excludes all elementary maps from a source ≤3C into a cap >3C, in either mask. This is not two heads at one roof and not a G35 overlap. Signed least-chart and induced-cover WQO remain established only in the two-scale fragment.

> **Countable structural transition:** `CountableNativeCuts.first_countable_multiple_heads` proves in Lean that the least native roof with two different heads is countable and strictly above 3C; every row through that roof remains terminal. The [stronger countable interior-motion theorem](I1-COUNTABLE-NATIVE-MOTION.md) is also now Lean checked: a literal four-pin step-two native row occurs below ω₁, and the least moving roof is strictly after a countable two-head roof. Neither result provides a G35 overlap.

Current frontier only. History, superseded statements and full scopes stay in
`I1-PROGRAMME.md` §4 and the cited notes. Read `I1-PROGRAMME.md` §1–2 first: "general
I-1" means Carlson's programme, and Candidate A is one formalization of it.

Grades: **[Lean]** kernel-checked here (standard axioms, no `sorry`/`native_decide`);
**[paper]** argument in a note, not formalized; **[open]** no result yet, including
conjectures (marked *conj.*) and running or queued work. Note ids are in
`tracks/A-reflection-algebra/notes/`. Where notes conflict, the later note wins. The
conflicts are listed at the end.

Snapshot through A-R1064, 2026-12-15. Other agents may be editing
concurrently, so check `git log` for anything newer.

## Main fronts at a glance

**1. Gain 2 (component 8, Candidate A ordinal).** `psi (band Ω) 0 < (⨆ n, (psi (band Ω))^[n] 0) < gain 2 = mass (ht (run inner .z)) < ω₁` (A-R1099).
- [Lean] Lower: `gain2_calib_position` (A-R1046, `5cd43ac`): Wd < P1 ≤ D_ω f0 (0) ≤ ⨆ m nestValue m ≤ gain 2, and D_ω f0 (0) < nextType (Λ 1) 0 ≤ Λ 2 0 ≤ towerMinimum 2 < howardThreshold (BHO).
- [Lean] Upper: `gain_two_lt_omega_one` (A-R1041, `44a21bd`). This is the only unconditional upper bound on `gain 2` itself (`r KPRoot = psi (band Ω) 0 < ω₁` is now pinned exactly by A-R1099).
- [Lean] Conditional only: `gain_two_le_explicit` gives gain 2 ≤ ω^(ω^ψ₀(L_b, 0)) under the unproved `GenForests` and the stated def `CollapseExists` (A-R1052, `980b505`). `blockTerm_gap` suggests the hypothesis fails (*conj.*: the bound is vacuous). Do not cite it as a bound.
- [Lean] A-R1059 places a second-level unit inside the iterates at K′. A-R1064 proves that their evq supremum and parent are strictly below ptOmegaValue.
- [Lean] [A-R1089](tracks/A-reflection-algebra/notes/A-R1089.md) proves that the actual rank of every K′ child dominates supₘ nestValue(m) via prefixes and later spine choices.
- [Lean] [A-R1092](tracks/A-reflection-algebra/notes/A-R1092.md) retains copies for N+ω. [A-R1093](tracks/A-reflection-algebra/notes/A-R1093.md) proves N·ω^(ω²) ≤ gain 2 by summing actual ranks under repetition at two levels.
- [Lean] [A-R1099](tracks/A-reflection-algebra/notes/A-R1099.md) (`O1Gain2*`–`O15Gain2*`): proves unconditionally in ZFC that the entire `evq` valuation over all terms stays `< liftBill 0 < towerMinimum 2 < howardThreshold` (`O8Gain2.pointBarrier`), builds an unconditional collapsing function `O13Gain2.psi` (`Ω := ω₁`, `band i := ε_(Ω+i)`), pins `howardThreshold = psi (band 1) 0 = r (child 1)`, `r (child (n+2)) = psi (band (r (child (n+1)))) (r (child (n+1)))`, and **`r KPRoot = psi (band Ω) 0`** (`O14Gain2.rootExact`), separates `(⨆ n, (psi (band Ω))^[n] 0) < gain 2` and `∀ t, psi t 0 < gain 2` (`O15Gain2.collapseOmega`, `noPrice`), and reduces `gain 2` itself to the exact syntax-free higher-order dialogue `BOCutSeries.gain 2 = mass (ht (run inner .z))` (`O15Gain2.blockExact`).
- [open] Calibrating `O15Gain2.inner` with a richer collapsing alphabet above `psi (band Ω) 0`, and an unconditional informative upper bound on `gain 2` itself.

**2. R_n correspondence: index calibration and encoder (components 3, 6, 8).**
- [Lean] Encoder (A-R1053, `71c9126`): `hasValueU_iff`, `eq_encoder_of_recursion` (unique, order-type continuous); `exists_strictMono_iff` (an encoder of all `UnitForest.U` exists ⟺ veblen 2 0 ≤ canonicalAnswer 2).
- [Lean] Index (A-R1055, `c74cff6`): `valueIndex_add`, `valueIndex_P` (ι(T₁) = ε₀), `valueIndex_serial` (ι(V(k,n)) = ε₀·k+n), `encoder_extends_serial`, `valueIndex_An` (ι(A n) = ε₀·ω^n), `answer_gt` (ε₀·ω^ω < canonicalAnswer 2).
- [Lean] [A-R1090](tracks/A-reflection-algebra/notes/A-R1090.md) closes the total rank encoder threshold via φ(2,0) ≤ ι(V(Q₂)). P₃ reaches φ(ω,0), G₀ reaches Γ₀ and Γ₀ < φ(ω,0,0) ≤ ι(chainValue 3) < canonicalAnswer 2 = unmarkedOrderType.
- [Lean] [A-R1101](tracks/A-reflection-algebra/notes/A-R1101.md) (`RnSmallVeblenOrdinal`): generalizes to arbitrary finite arity, proving unconditionally `smallVeblenOrdinal ≤ canonicalAnswer 2 = unmarkedOrderType`.
- [Lean] [A-R1102](tracks/A-reflection-algebra/notes/A-R1102.md) (`RnCarlsonWilkenTracking`, `RnKappaRecursion`): tracking-sequence eq. (1), global hard-wall limit dichotomy, normal-function `κ`-recursion, hard-wall shift laws, and 4-way TFAE for `unmarkedOrderType = coreBound`.
- [open] Exact indices for B(j) still need checking against the successor constraint in A-R1062. The rank encoder does not establish application compatibility.
- [Lean] A-R1057 gives ι(lh(κ_ξ)) = ξ on the canonical values and ν = lh(σ).
- [Lean] A-R1063 gives ι(W(k,n)) = ξ+n iff R_k has κ-index ξ for k ≥ 1. A-R1086 proves ξ = R_k = ε₀^k and `encoder_extends_rooted` for all rooted keys.

**3. The moving-embedding gap (components 1, 2, 7, 8-cardinal, 11, 12).**
- [paper] Steering §4: established ordinal calibrations do not yet use actual ordinal-moving embeddings. Every ordinal calibration sits at or below the pure-R₂ core; the dyadic bridge below instead acts on natural critical indices. The only large-cardinal statement is G31's one-way upper bound, which is consistent with V = L.
- [Lean] A-R1003 compares `P1Realization.span` with `p1_bare_realization`. A-R1060 proves that the current lifted rank on leveled terms in projective systems depends only on the level. On p₁ the choice of labelling decides agreement.
- [Lean] `AppTopFinite`: a separate finite top restores actual same-top application, but no such labelling preserves the first literal limit and its root-chain calls. See `I1-APP-TOP-FIRST-LIMIT.md`.
- [Lean] `AppTopLimit`: a cut at ω preserves the first literal limit and root chain with genuine application in each finite block. No one-cut labeling handles its actual ω+1 successor, and unrestricted application at a limit fails even on the leveled generator orbit. See `I1-APP-TOP-LIMIT-CUT.md`.
- [Lean] `AppObserver`: a bounded observer on a tail suffices for guarded application to be well-founded; arbitrarily high observations on each edge do not suffice. The generator orbit has a sharp finite-prefix detection threshold. See `I1-APP-OBSERVER-COHERENCE.md`.
- [Lean] `AppTopChart`: a global reading of last names reverses real copy calls; fixing pins through 4 (not 5) permits a local chart with a sharp ω gap and compares the next ω+1 call. This is order-only, not a realization. See `I1-APP-LITERAL-TOP-CHARTS.md`.
- [Lean] `AppDoubleCopy`: exact ω² for a literal double copy gate; actual occurrence shifts translate by ω·k, and two local chart changes compare all nested calls while retaining the relevant pins. Order-only, not a realization or an equal-cardinal application rule. See `I1-APP-DOUBLE-COPY.md`.
- [Lean] `AppRootAction`: explicit words retain old pins and pay for new spacing; genuine root actions require at least 2^m−1 critical points between adjacent tops. Already p₁ forbids a unit final gap. See `I1-APP-ROOT-ACTION-SHELLS.md`.
- [Lean] `AppRibbonCopy`: the actual first positive E-call has equal semantic cap and two genuine application steps. A generator can supply each finite input separately in an algebra with composition; a fixed-cap observer suffices for guarded descent but is not constructed. See `I1-APP-FIRST-SEMANTIC-COPY.md`.
- [Lean] `AppDoubleAction`: the outer and inner literal calls transport both rows and preserve a single cap through four genuine application steps. One observer for them needs stage at least 3. See `I1-APP-DOUBLE-SEMANTIC-COPY.md`.
- [Lean] `AppMixedSuffix`: the semantic E-clause holds on any valid literal limit, given a realization and the finite lining for its raw call. Exact name gluing preserves every old word and transports every copied row; the cap and base lining are unchanged and the last word descends by two applications. See `I1-APP-MIXED-SUFFIX-SEMANTICS.md`.
- [Lean] `AppPartialCopy`: a successful `Copied` call (the pre-completion part of M) preserves its cap and acts by genuine application, including all three partial-read branches. See `I1-APP-PARTIAL-COPY-SEMANTICS.md`.
- [Lean] `AppSemanticCompletion`: the actual descending `fullcomp` fold preserves every reused word and the cap; full M descends by one genuine application, leaving its base lining unchanged. See `I1-APP-FULL-M-SEMANTICS.md`.
- [Lean] `AppNamedMove`: literal rows supply movers between any two named points, enough to extend the last lining through deletion and rebase the first row at successor-copy seams. See `I1-APP-NAMED-MOVERS.md`.
- [Lean] `AppSourceSupply`: in an embedding algebra on ℕ, every valid tape and every positive input have a coherent row realization and source lining, by local composition approximation and actual orbit tail shifts. This does not give one tape realization for all inputs. See `I1-APP-FINITE-SOURCE-SUPPLY.md`.
- [Lean] `AppSuccessorChunks`: the exact literal successor unfolding supplies all 2^m deleted-pattern calls at changing inputs. Adjacent chunks share the input/output pin, and the final block inherits the original cap with a two-application descent. See `I1-APP-SUCCESSOR-CHUNKS.md`.
- [Lean] `AppSemanticEvaluator`: all five numeric clauses satisfy the joint computation-and-lining theorem under well-founded capped application. One common active table observation per cap suffices. See `I1-APP-SEMANTIC-EVALUATOR.md`.
- [Lean] `AppDyadicCritical.total_of_F`: the actual dyadic quotient supplies both the semantic action and the fixed observation at every cap. Laver F total implies numeric Qi f total, with no extra model assumption. See `I1-APP-DYADIC-CRITICAL.md`.
- [Lean] `AppDyadicOutputBound` and `AppDyadicFuel`: under total F, `2^f(P,m) ≤ F(m+P.length)` and the numeric implementation succeeds at stack fuel `2^(F(m+P.length)+1)` or above.
- [open] The converse from numeric f to F, a common ω-lined realization, and unconditional raw rank existence. The moving-realization sweep remains queued.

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
- [Lean] [A-R1091](tracks/A-reflection-algebra/notes/A-R1091.md) identifies all pure-R₂ hard walls and gives exact serial pairs beyond the core. Every proper pure-R₃ row-three source exceeds coreBound·ω². The lower rows agree through succ(coreBound·ω²).
- [Lean] [A-R1094](tracks/A-reflection-algebra/notes/A-R1094.md) extends agreement through succ(coreBound·ω^ω) and transfers all finite-power fork edges to pure R₃.
- [Lean] [A-R1095](tracks/A-reflection-algebra/notes/A-R1095.md) proves the first infinite (`ω`-branch) beyond-core `<₂`-fork at `Lw = coreBound·ω^ω`, its limit target `Mw = coreBound·(ω^ω + ω)`, the first beyond-core `P₃` (`Lw <₂ Mw <₁ Mw + 1`) with sharp global `<₁`-reach, and pure-`R₃` agreement through `Mw + 2` (`Mw + 1 < a` for every proper `<₃`-source `a`).
- [Lean] [A-R1100](tracks/A-reflection-algebra/notes/A-R1100.md) (`RnBeyondCoreShiftWall`): corrects A-R1095's scope caveat — `Lw` has no `<₂`-target above `Mw`, `W0 = Mw + 1` is a global `ShiftWall`, and every proper pure-`R₃` `<₃`-source satisfies `coreBound·(ω^(ω+1) + 1) < a` with `R₃`/`R₂` agreement through `succ(coreBound·(ω^(ω+1) + 1))`.
- [Lean] [A-R1108](tracks/A-reflection-algebra/notes/A-R1108.md) (`RnBeyondCoreOmegaMulTwo`): classifies all `Lω n = coreBound·ω^(ω+n)` (including `n` post-`P₃` `<₂`-reentries and global `ShiftWall`s) and raises pure-`R₃` `<₃`-source lower bound and `R₃`/`R₂` agreement through `succ(coreBound·ω^(ω·2))`.
- [Lean] Least-cover laws: `not_exact_iff_of_isLeast_two` (A-R1037, row-1 exactness); `revLexMin_isLeast` for `UnitBlocks` (A-R1038); `muCode_isLeast`/`muCode_exact` (A-R1040); `an_isLeast` (A-R1045); rooted, serial, target-to-top and crossing-tail minima (`ef3267b`, `a3a3d78`, `a2f1bb4`).
- [Lean] Candidate A side: Qi validity decidable; countable clean two-leaf (`CleanTwoLeafZFC.exists_countable_clean_twoLeaf_cert`); `ranked_evenRibbon`.
- [open] `coreBound` is defined semantically (main-thread check of steering risk 4), so `unmarkedOrderType_le_coreBound` gives no number. Nothing in Lean ties it to ψ(Ω_ω). unmarkedOrderType = coreBound is open.
- [Lean] `ReflectionFirstLongExact.exact_strip` and `exact_long_roof` check the full native diagram through θ·2 (θ=ω^(ω+ω)), including the first long wave from θ to θ·2 and a truly nested ordinary row. Every nonterminal roof is strictly above θ·4 (`nonterminal_after_four_blocks`). The exact signed least-chart solver is checked through the smaller ω^ω·ω fragment.
- [Lean] `ReflectionTwoScaleExact.exact_two_scale` proves the full native two-scale classification through ω^(ω·3), including every translated long wave and the final empty macro cap. `nonterminal_above_two_scale` proves the strict lower bound ω^(ω·3)+ω^(ω+ω)·2. Lean checks the pointwise least actual five-pin nested chart over the full cutoff, the two local placement rules (including comparison against long alternatives), their executable finite coordinates, and the negative-rejection argument for charts with passive offsets. `ReflectionTwoScaleAllocator.pack_signed` verifies the executable ordered forest allocator after a given preceding pin, including all positive and negative native rows. `ReflectionTwoScaleMinimum.pack_le` checks pointwise leastness for a structured forest after a preceding pin, when each planned long block is forced by a required inner pair. The zero-start wrapper, executable interval parser, and independent certificate checker are checked for soundness and pointwise leastness on every accepted signed input (`ReflectionSignedForestSolver.solve_sound_and_least`). `ReflectionSignedForestComplete.solve_none_iff` now proves rejection completeness in the full two-scale cutoff, making the signed least-chart solver exact for arbitrary finite signed input. `ReflectionNativeTwoScaleWQO.native_wqo` proves the actual native two-scale finite age is WQO under exact induced covering. `ReflectionTwoScaleCompare.compare_signed` decides exact induced covers of returned least charts; for complete signed triple tables this is the original diagrams' cover relation. Global WQO is still open. The native two-scale endpoint relation is checked laminar, with no three-deep nesting. See `I1-CANONICAL-TRANSFINITE-WAVES.md`.
- [Lean] `ReflectionIteratedRoofScales.no_fact_at_scale_limit` transfers all finite roof-derivative cofinality tests even at the masked cap. This rules out a limiting roof if those tests are cofinal there and each shorter source misses some level. Establishing those premises beyond θ remains open.
- [Lean] The tagged-sum composition and concrete pure-tail chart are checked. `ReflectionPureTailChart.ordinary_wave` gives ordinary canonical row existence assuming the earlier-roof cutoff and no step-one row at the cap. `ReflectionOrdinalSplitGame.rho_equiv` checks the required pure-order equivalence ρ ≡ ρ·2. `ReflectionRightClosedCells.blocksEquiv` now checks the actual ordinal order coordinates of right-closed tagged tails, including convexity and unique ownership of successor boundaries. `ReflectionOrdinaryWaveTail.ordinaryTailIso` proves the positive and negative native row language on these cells whenever the ordinary classification holds inside the tail; this is unconditional below θ. The frozen-prefix/cap attachment and finite games now give the first long map in Lean. All finite successor bands above θ·2 are now checked. Every elementary map to a cap above θ·2 must have source strictly above θ·2, by visibility of the first accumulated roof. Relative names from θ·2 now carry the full next strip through θ·3. `ReflectionSecondLong.exact_before_fourth` and `exact_fourth` reach θ·4, prove the second long wave θ·3→θ·4 with the first retained in the prefix, and establish exactness between. This was the first relocated long-wave check; the subsequent uniform two-scale induction now covers every macro block below the limit.
- [Lean] `ReflectionFiniteScaleGeometry`, `ReflectionFiniteScaleDerivatives`, `ReflectionFiniteScaleGrid`, and `ReflectionFiniteScaleTests` check uniform higher-scale placement bounds, noncrossing geometry, exact abstract roof derivatives, divisibility in closed marker grids, and actual next-marker transport for any finite level. The derivative is instantiated in the native two-scale diagram. `ReflectionFiniteScaleTranslation.translated_pair_iff` also transports each lower-scale endpoint pair in both directions at any aligned later cell. `ReflectionScaledCellChart` and `ReflectionRelocatedScaled` now prove the full signed row chart and cap embedding uniformly from an exact earlier strip of any finite scale. `ReflectionFirstThirdScale` now checks the exact earlier strip and the first native third-scale wave, from ω^(ω·3) to ω^(ω·3)·2. This does not yet classify all finite scales. The signed least solver and native WQO still use the two-scale cutoff.
- [Lean] `ReflectionUniformScaleExact.exact_finite_scales` proves the full native classification at every finite scale by uniform induction; `ReflectionAllFiniteScales.exact_below_limit` joins these below C=ω^(ω²). The cap C has no native row, and every nonterminal roof strictly exceeds C+θ+θ. The first infinite-scale wave and native signed solvers/WQO beyond two scales remain open.
- [open] Descriptive normal forms and tracking chains; a recursive core for Candidate A. Which Candidate A constructor corresponds to Wilken's ν? *conj.* (steering): a U-term of rank ξ names the ξ-th ≤₁-component of R₂.

### 4. Well-foundedness (Candidate A rank existence, `general_i1`)
- [Lean] ZFC for `p_BO`, native starters (`d037840`), `Covered`, short patterns, wide clean ribbons. Certificates ⇒ ranks: `CleanRows.clean_ranked_of_cert` (A-R988), `ranked_of_imageCert` (A-R990). Every raw rank is countable: `hasRankRaw_lt_omega_one` (A-R1041).
- [paper] `∀ n, n-iterable ⊢ general_i1` (G31 plus the powerset-free supplier). Internal referee: `I1-G37-REFEREE-VERDICT.md`. No outside review.
- [open] General rank existence in ZFC. Failure reduces to one bad spine, `RawMinimalBadSpine` (`I1-FIRST-BAD-PERMANENT-FRAMES.md`). `gain` is a `Classical.choose`, so every gain-2 statement is about that chosen ordinal.

### 5. WQO under coverings; concrete incompleteness
- [Lean] Negative results on literal syntax: `covers_antichain`, `covers_not_rank_monotone` (A-R993); `lrn_not_rank_monotone` and `noM_covers_not_rank_monotone` (A-R999).
- [Lean] Positive results: `rank_mono_emb` (A-R993, Kruskal embedding on forests); `hn_covers_rank_mono` (A-R999, but there `Covers` = prefix).
- [Lean] `9808a0c`: decidable block-covering WQO on first-wave word codes. `ReflectionTwoScaleCoverings` checks a sufficient two-level block matcher and its WQO; its induced-cover interpretation on the two-scale fragment is on paper. `ReflectionExactTerminalCover.coverExact_all_rows` checks the exact induced-cover algorithm for finite terminal diagrams. `ReflectionFirstLongCodes.checkedCover` now decides induced covering in the full native fragment through θ·2 on normalized quotient/remainder codes, without an input row table. The wider two-scale application and general WQO remain open.
- [Lean] A-R1058 gives coverings on the serial and shared-root images. A-R1061 proves embedding implies covering for the node encoder on all unit forests and proves `nodeCode_wqo` via limit descent.
- [open] Rank faithfulness of node values, WQO for coverings into realizations, and a concrete independence statement.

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
- [Lean] A-R1056 sharpens the upper bound to ν ≤ V(S_ω) < V(Q₂). A-R1062 proves lh(ε₀) = ε₀·(ω+1), characterizes B(n) by a triple with a row-two pair and a common reach, and proves B(n+1) is a successor. A-R1063 gives the least roots for finite offsets T_k+n relative to R_k.
- [Lean] A-R1085 proves ν = V(S_ω) = σ·(ω+1)+ω+1. A-R1086 proves W(k,n) = ε₀^k + T_k + n for k ≥ 1.
- [open] The numerical values of σ and B(j) for j ≥ 1. The proposed value of ν follows from σ = ε_{ω^ω}.
- [Lean] Proof-theoretic lower bounds: rank existence ⟹ WO(ONote); L(1) < otp(AddressLT) (A-R992). A Γ₀ call-tree bound (A-R1001).
- [paper] ACA₀ ⊬ rank existence; ATR₀ does not prove the SVO stage ranked (A-R992). Cardinals: G31 one-way upper bound, length L ⇐ (L+1)-iterability, in V = L.
- [open] r(p_BO) = ψ(Ω_ω)? r(p_init)? A reverse-mathematical lower bound and a level-by-level large-cardinal correspondence are open.

### 9. Categoricity across ambient hierarchies
- [paper] Obstructions for pure-order Candidate A: no largest reflection system; no pure-order definable predicate certifies `twoLeaf` (`I1-G32-PURE-ORDER-OBSTRUCTION.md`).
- [open] Whether arithmetic R₀ or another formalism restores categoricity. Nothing queued.

### 10. Proof-theoretic use (ranked β-calculi, ordinal analyses)
- [Lean] [A-R1103](tracks/A-reflection-algebra/notes/A-R1103.md): syntax-only strict linear orders proved with zero transitive dependence on `Ordinal`/`Cardinal`/`eval` for both Component 6 notations — `TransfiniteVeblenCodeOrder` (below `L(1)`) and `EffectiveSelfIndexedEpsilonOrder` (below `φ(2, 0)`, plus syntactic `power`/`plus`/`nextEpsilonIndex` algebra).
- [open] Actual proof-theoretic ordinal analyses / ranked β-calculi consuming these notations (and explicit formalization inside `RCA₀`).

### 11. Complement to inner model theory
- [paper] Arity-3 reconstruction in L[U]. G31's hypotheses are consistent with V = L.
- [open] No systematic link to extender sequences, fine structure or core models K. If steering §0 is right, Candidate A ordinals present pure R₂ (regime 2), not the I3 end. Steering risk 7 says to tell the user this plainly.

### 12. Functorial / algebraic unification and Laver tables
- [Lean] A-R1003 (`LaverFBridge.lean`): `rowActs_app`; `P1Realization.span` (θ₄ ≥ θ₀ + 256) against `p1_bare_realization` (θ₄ = 4); `laver_wf_iff`; `laver_F_total_of_wf`; `wf_on_leveled`.
- [paper] The converse of `laver_F_total_of_wf` is cited from Dougherty–Jech 4.4 and not formalized. Totality of Qi's f does not give totality of Laver's F (`I1-G36-LAVER-F-INTERFACE.md`).
- [Lean] Forward implication: Laver F total implies Qi numeric f total via the actual dyadic embedding algebra. Both the output bound and an explicit stack budget use F(m+P.length); see front 3.
- [open] Converse from numeric f to F, a level supplier for the full Candidate A rank problem, and a unifying reflection algebra with dilators/ptykes or ultrafilters.

## Most recent checkpoint notes (newest first)

- [A-R1094](tracks/A-reflection-algebra/notes/A-R1094.md) adds 42 checks in `lean/verification/i1/Round1094Audit.lean`.
- [A-R1093](tracks/A-reflection-algebra/notes/A-R1093.md) gives build instructions for A-R1090–1093 and the 452-theorem audit in `lean/verification/i1/Rounds1090To1093Audit.lean`.
- A-R1064, A-R1063, A-R1062 in `tracks/A-reflection-algebra/notes/` cover K′, shared roots and the Wilken landmarks. Run `lake env lean verification/i1/Rounds1062To1064Audit.lean` from `lean/` after building `LogicUnity.CrossRepo.{Gain2KPrimeLower,RnRootKStep,RnWilkenLandmarks,RnWilkenLandmarksSibling}` (188 declarations).
- A-R1061 through A-R1056 cover the node encoder, application rank, K′ descent, Kruskal coverings, κ-index law and σ bounds.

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
- `lanes/claudep/F3-wilken-landmarks/REPORT.md` records the competing conjectures. See A-R1062 for the exact predecessor condition.

## Conflicts and superseded statements found

1. A-R1051 and A-R1056 supersede the possible equalities of ν with v₅ or V(Q₂) in older summaries. Both are excluded.
2. A-R1037 leaves the row-2 half of CoreConverse (FiniteExtensionReflection) open as a conjecture. `805fa51` (`RnSignedCore313`, later) proves both converses below coreBound, so that conjecture is closed there.
3. A-R1053 says "unconditionally ω^(ω+1) ≤ canonicalAnswer 2". A-R1055 improves this to `answer_gt`: ε₀·ω^ω < canonicalAnswer 2.
4. Two total `UnitForest.U` normalizers exist with the same scope: A-R1047 (`evalU_spec`, `2a0945d`) and `normalizeU_spec` (`1933d42`). They are duplicate results, not a conflict.
5. A-R1076 ruled out σ = ε_ω. A-R1082 established ε_{ω^ω} ≤ σ. Equality remains open. A candidate pair supplies an upper bound for B(1) only with the other hypotheses of the witness theorem. Proving minimality is separate.
6. Gain-2 predictions disagreed (steering §2): the `evq`/lower-bound side pointed below BHO while the collapse heuristic pointed above. [A-R1099](tracks/A-reflection-algebra/notes/A-R1099.md) resolves this unconditionally in Lean: both halves were structurally true — the entire `evq` valuation is capped `< liftBill 0 < towerMinimum 2 < BHO`, while raw `r KPRoot = psi (band Ω) 0 < (⨆ n, (psi (band Ω))^[n] 0) < gain 2`.
7. A-R1095's scope caveat ("`Mw + 1` is not a `ShiftWall`") is refuted by [A-R1100](tracks/A-reflection-algebra/notes/A-R1100.md) (`RnBeyondCoreShiftWall.W0_shiftWall`).
