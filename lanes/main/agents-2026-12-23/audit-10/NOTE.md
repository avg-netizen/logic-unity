# The settled rows of ROADMAP.md outside CROSS-ROOT, read against the older theorems

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-10`. ROADMAP.md as of commit `a44ad2c`; nothing in it and nothing in the old modules was changed.
Read: the statements (not the proofs), with `variable`/`include` lines and the definitions that carry hypotheses. Asked of each row: can the hypotheses hold together; is there a witness that is not trivial; is "exactly", "for all", "none", "refuted" what the theorem says; is an assumption hidden in a class or left out of the row.
**Result.** No theorem read is empty by contradiction, and none was found whose hypotheses exclude each other. No row is false as far as read. Six rows say more than their theorem: in five a hypothesis is missing, in one the word "no totality needed" is wrong for half of the statement. One row says less than is known.

## (a) Rows that say more than the theorem
| # | Row | Its sentence | What is missing | The sentence that would be right |
|---|---|---|---|---|
| 1 | Stage 2c; also Pruned, "A universal single least unlabelled chart" | "**Some valid tape has no pointwise-least unlabelled chart** [lane, `rank_counter`, from A-R1806, 1837]"; "refuted in the intended setting" | `rank_counter` assumes a moving elementary map of a limit rank (I3); `Counter.no_least` assumes `Leveled` (= Laver F total). Without either, only `pair_of_visible`, from the visibility of one word. | "**Under total Laver F (`Leveled`; it follows from I3) some valid tape has no pointwise-least unlabelled chart** [Lean, `Counter.no_least`, `rank_no_least`]." Pruned: "refuted under total F [Lean]". |
| 2 | Stage 2c | "the finite list of all pointwise-minimal charts [lane, `Front.lean`]" | `front` and `exact_front` take `H : Leveled`. | "under total F, the finite list of all pointwise-minimal charts [Lean, `RealizeTapeFront.exact_front`]". |
| 3 | MIXED-MINIMA | "its charts restricted to the first five addresses are exactly the admitted charts of the three-row `stem` (`prefix_iff`, no totality needed)" | `prefix_iff` speaks of `Project`, the local test on five addresses, not of restrictions of charts. That each admitted stem chart is the beginning of a chart uses `Project.extend`, which needs `Leveled`. | "its charts restricted to the first five addresses are admitted charts of the stem (`stem_of_chart`, no hypothesis); under `Leveled` all of these occur (`chart_iff`). The local test on five addresses is the same for both tapes (`prefix_iff`, no totality needed)." |
| 4 | Stage 2c | "same-root comparison (A-R2022)" | `Ready`: the root is valid, **stable** and ranked. For an unstable root a search by word found no such theorem. | "same-root comparison for a stable ranked root (A-R2022)". |
| 5 | ALL ORDERS | "that rank's own algebra has no root family [Lean, `RootTowerRoots`]" | `no_roots_of_least` is about orders that contain a copy of ℕ. Over one point a family exists whenever the algebra has an element (choose r {a}, define r ∅ by the law) [hand]. | "... has no root family over an order containing a copy of ℕ, so over no infinite well-order". |
| 6 | Track A | "Initial model with composition (A-R1629); transfers between ordered-list idempotents and tables (A-R1671–1673); predilator fragments (A-R2349–2351)" | `initiality` assumes `Leveled`; the transfers work in a represented model over a normal measure (`exact_cut`: only this; `transfer`, `limit_transfer`: also `Leveled`); the fragments take a moving rank map and `Leveled`, which follows from it. The row names none of them. A-R1672's equivalences are the exception. | "Under total F an initial model ...; over a normal measure transfers between ..., for product tails also under total F; under I3 predilator fragments ...". |

Smaller, in rows that are otherwise right:
- MIXED-MINIMA, "Any least chart of a legal Mixed tape must begin [0,1,2,4,256] (`mixed_fifth`)": under `Leveled`. The row starts with "Under `Leveled`", but just before this sentence it says "with no hypothesis" (true of `stem_least` only).
- Stage 5 names no hypothesis except by its title. `rank_total`, `rank_all`, `pure_walk` assume I3 as it is defined there (`RankEmbedding o` with `MovesObject`). The algebra of A-R1841 exists as a type without it and may then be empty; A-R1841 says so. Better: "Under I3: ...".
- Stage 3: everything is about given normal measures; `mitchell_pair_coiter_terminates` needs a pair W ◁ U, so a measure that concentrates on points with a measure. By the title "One measure", but no pair is shown to exist, nor can it be without a hypothesis.
- RANK, displays: "With full displays" is a hypothesis in every sentence that uses bₙ, and is named. The library derived it only from a normal measure on a type of the lowest universe. New: a moving map of a limit rank in `Ordinal.{0}` suffices (`full_of_rank`, `available_of_rank`); so the hypothesis of these sentences follows from I3 there.

## (b) A row that says less than is known
- RANK, "The N/C/T move law ... [inbox: ... not yet filed or rebuilt here]". The files are in the library (A-R2398, `DotRankNCT*`), and the entry "Added 21 December evening" says so. The statements match: `nct_sound` (every `Top` term, every supported base), `lower_phiOmega`, `endpoint_thin_tape`, `diag_endpoint_thin_tape`, `endpoint_lt_narrow`. Grade should be [Lean].
- Notation, "For the image system I under a normal measure or a rank map: D ≤ S ≤ K": the three inequalities need only that countable sets are bounded (`Reg`), not a measure (`positive_stage_eq_core`, `posStageOneI_le_stageOneI`, `leastCoreI_spec`).
- "[lane]" for `Front.lean`: `exact_front` is now also in the library, and `rank_counter` has the library form `rank_no_least`.

## (c) Rows that match
| Row | Theorems read | Hypotheses and witness |
|---|---|---|
| C = rank(p_BO) = Bheight = O = W = A; CONE, HEIGHT, W = O, A = C | `rank_bo`, `height_eq`, `C_eq_W`, `C_eq_O`, `rank_coreBound`, `A_eq_C`, `answer` | none. `stdΩ` is a `Ladder` (`stdLadder`). "Proper subset": `image_proper`. |
| "Exactly the ordinals below R occur, and R = U or U + ε₀" | `all_spectrum`, `stable_spectrum`, `dichotomy`, `larger` | none; both suprema run over ranked tapes only, as the row says. Which case holds is open. |
| Hₙ, H; H + ε₀ ≤ U; H attained outside Mixed; R ≠ H; the sixteen rows and (0,1,2,11,17,18)/3 | `height_least`, `attained`, `peak_outside`, `stable_room`, `all_room`, `epsilon_peak`, `peak_rows` | `Jumps T F`; member `epsilon_jump`. No display, measure or rank existence, as claimed. "Outside" means outside the Mixed language over the same base. |
| Next constructor; copy chains | `Sound.diag`, `beyond`, `Chain.limit_sound`, `second_block` | members `large_sound`, `tower_sound`, `tower_chain` |
| Test (b) | `narrow_calls`, `narrow_rank`, `known_below`, `calibrated_stable`, `calibrated_not_reaches`, `Reaches.refutes`, `never_reaches` | displays, named in the row. `narrow_calls` asks 2 ≤ n; the row does not, and rightly: a valid tape has a row of length 3 (**new**: `narrow_calls_all`). |
| "With full positive displays, R ≤ sup bₙ ≤ D" | `BareBounds.lower`, `below_min`, `min_le_pos` | the second inequality needs displays of the native system (`Full`), the first any systems |
| Forest law | `forest_sound`, `fn_iter`, `fn_congr`, `rank_strict`, `forest_onto`, `lower` | none beyond `Jumps`; the values are exactly the ordinals below ε₀ |
| 21 December evening | `linked_eq`, `epsilon_fixed`, `linked_iter`, `epsilon_iff`, `all_iter_iff`, `below_six`, `width_five_lower`, `strict_five`, `five_dichotomy` | `LinkedRanked` where the row says "under linked rank existence"; it follows from displays (`available_linked`) |
| 2b Mixed: recognition, comparison, WQO, least depth, base change, order type, β-calculus; Pruned "Mixed covers ...", C + 1 and Hₙ | `decode_spec`, `cmp_spec`, `compare_spec`, `covers_wqo`, `least_spec`, `least_exact`, `qi_type`, `type_low`; lane files `omitted`, `attained`, `missed_succ`, `exists_inside` | `Jumps` / `Segment`; `epsStep` |
| MIXED-MINIMA, stem | `triple_two_four`, `tau`, `stem_least`, `left_powers`, `chart_all`, `stem_least_iff`, `no_counter` | none, as claimed |
| FINITE PROOF | `covers_iff_emb`, `wo_of_tree_wqo`, `forward`, `converse`, `qi_type`, `gate_zero_lt_type` | on recognized tapes. The hypotheses hold for the class of all sequences (`covers_wqo`). [hand] and [source] parts not checked. |
| 2c "ranks for every valid tape from a rank map or a normal measure"; A-R1837–1841, 1865 | `rank_all`, `ranked_of_normalMeasure`, `rank_total`, `universeLaws`, `allEmbeddings`, `pure_walk` | I3 or a measure, named in 2c |
| Stage 0; DESCENT | `type_eq`, `before_pr`, `measure`, `height_pr`, `normalize`, `consistent`, `wf_iff`, `bo_compare`, `boDown_spec` | none. The row cites no theorem for "the four benchmark results". |
| Stage 0+ | `union_comparison`, `calibrated_run`, `exact_iff`, `covering_iff`, `mixed_exact_iff` | "either value below (b+1)·ω^ω": (a,b) the first third-row pair, which exists (`first_full_range`). The WQO criteria are for height ideals, order ≥ 2, as the row and A-R2230 say. |
| Stage 3; MEASURE, COITERATE | `exists_mitchellLT_iff_concentrates_on_measurables`, `mitchellLT_wellFounded`, `le_rank_iff`, `rank_eq_iff`, `coiter_terminates_small_measures`, `first_agreement_omega` | see (a), smaller points. "Below the order type" is in the row. Stage 0 disagreement is real (`twoSetFamily_not_agreed_zero`). |
| Stage 5, iterations and movers | `transitive_iff`, `iterable_iff`, `comparison_iff`, `divides_iff`, `factors` | the comparison needs a well-founded target; ℕ is one (A-R2359) |
| ALL ORDERS, rest | `critical_tables`, `of_countable_iterations` | `Critical` contains `Leveled`, so "implies total F" is right |
| ALGEBRA, REALIZE | `no_strictMono_rk_eq_kj`, `no_moverI_rk_eq_kj`, `Extension`, `initiality`, `RealizeQiProcess` | a normal measure; "total F" and "a measure" are named in these rows |
| Strict comparison inside R₂ | `dominates`, `required_room` | none; ν·ω^n for every n, so more than B·ω |
| WILKEN-BRIDGE | `through_next_arity_vertex`, `finite_arity_native_phase_iff` | the second for a ≤ `nativeChainIndex 1`; the row says "under stated hypotheses" |

## Skipped, by the blocked list
RANK (W); WITNESSES (F); CLOSURE on E and I with stage 2a (and S_E ≤ C_E in the notation); least copies and MIXED-MINIMA residual 2 (`RoadMixedMinimaResidualColumns`); RECOVER with `named_invariant` in 2b. CROSS-ROOT with A-R2404–2422: audits 7 to 9.

## Not checked
Proofs; anything graded [source] or [hand]; intermediate notes of a cited range where the last theorem states the result; the pruned rows that only say "at their stopping points" (statements of A-R1493, 1494, 1564, 1587 not read in Lean); whether unstable roots really defeat the comparison of A-R2022.

## Files
`RoadCrossRootPlainWitOld` (new): `stem_of_chart`, `chart_iff`, `narrow_calls_all`, `moveMeasure`, `full_of_rank`, `available_of_rank`. `scratch/st.py`: prints statements without proofs. `scratch/Axioms10.lean`: in 86 of the modules read (3163 constants, 1948 theorems, the first version of the new module among them) every declaration rests on the three standard axioms only; the final version of the new module prints the same.
