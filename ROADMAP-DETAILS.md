# Details to the roadmap

Everything that `ROADMAP.md` said at commit be0132a and that is not in the short version, sentence by sentence and unchanged, under the same headings. Two parts stand only in the short version, word for word: "Decisions of the user, 23 December 2026" and "When to change course". Added here: this paragraph, the small headings (####) and the names of the table columns in front of long cells. Paths are relative to the root of the repository. "This file" in the text means the old roadmap; "near the end" refers to its order.

State of 23 December 2026, 14:13 CST. Through A-R2439 the notes are committed; A-R2440–2458 (WITNESSES, CLOSURE on E) are uncommitted, not audited, and quoted as such. CROSS-ROOT, stage 3 and Track A: through the entries of 23 December in `lanes/main/cross-root/LOG.md`. The targets were chosen on 21 December by the Claude main thread (Fable 5.2) and Astra 6.3 high; the user's decisions of 23 December stand near the end. Current holders: `_Inbox/gemini/logic-unity/ACTIVE-LANES.md`. Earlier text: `lanes/main/roadmap-2026-12-17/`.
Full arguments and the entry-by-entry audit: [`lanes/astra/R-roadmap-2/REPORT.md`](lanes/astra/R-roadmap-2/REPORT.md), [`REPLY.md`](lanes/astra/R-roadmap-2/REPLY.md), [`lanes/main/claude-2026-12-21/ROADMAP-DRAFT.md`](lanes/main/claude-2026-12-21/ROADMAP-DRAFT.md).

**Three records, three jobs.** This file decides *which goals* are worked on. Where each proof stands is in the running progress file, now [`lanes/main/full-i1-2026-12-20/PROGRESS.md`](lanes/main/full-i1-2026-12-20/PROGRESS.md), and for CROSS-ROOT, stage 3 and Track A in [`lanes/main/cross-root/LOG.md`](lanes/main/cross-root/LOG.md). Who holds a target is in `_Inbox/gemini/logic-unity/claims/`. The user's priority and method (`I1-PROGRAMME.md`, "Priority") and the user's decisions (the section of 23 December, and those listed under Pruned) stand above all three. A proof that meets a target's settling condition retires the target without waiting for another sweep.

Grades: [Lean] filed with a passing check · [lane] checked in a lane file, not filed as a module · [source] read in a paper · [hand] argument, not formalized · [conj] conjecture · [computation] result of a program, not proved · [inbox] checked where it was made, not filed here · uncommitted: in the working tree only, not audited.
Components are those of `I1-PROGRAMME.md`, section 4. "Blocked" means: not to be given to Opus 5.6 agents (`lanes/main/BLOCKED-OPUS56.md`); it closes nothing.
Most statements marked [Lean] were re-read against their theorems in Astra's audit (533 compiled modules, `lanes/astra/R-roadmap-2/Audit.lean`); the rest are cited as filed. On 23 December the committed statement files of CROSS-ROOT were built from nothing (3624 files, 3219 of this project; `lanes/main/agents-2026-12-23/first-reader/NOTE.md`), and the kernel accepted 699 modules `RoadCrossRoot*` again (`lanes/main/agents-2026-12-23/recheck/NOTE.md`; the modules added since, 179 of them, on 23 December at 22:05: `lanes/main/agents-2026-12-23/recheck-7/NOTE.md`).

"Audit C1" and "C2" are the two parts of the combined audit of 23 December (`lanes/main/agents-2026-12-23/audit-combined-1/NOTE.md`, `.../audit-combined-2/NOTE.md`), "C3" the third part of the same evening (`.../audit-combined-3/NOTE.md`), "C4" the fourth (`.../audit-combined-4/NOTE.md`), "C5" the fifth (`.../audit-combined-5/NOTE.md`: `free-letters`, `seen-seeds`, `ordinal-systems`, `ordinal-parameters`). Rows were read against their theorems in audits 5 to 22 (`lanes/main/agents-2026-12-23/audit-*`). The user's decisions are collected near the end, with what is still to be asked.

## Rule for targets

Keep a target only for a named need that nothing already meets. "Open" is not a reason.
To add one, state the claim, the component that needs it, what settles it either way, and what uses the result.
When a need is met, move the target to **Pruned** in the same commit, and keep its results.

## Where this is going

I-1 asks for a finite calculus of embedding patterns that mirrors the large-cardinal hierarchy and can be used in proof theory.
Carlson's order-two benchmark has four parts: which finite patterns occur, unique pointwise-least copies, a computable comparison of names, and agreement between different hierarchies on the patterns they share [source: Carlson 2009, Thms 14.10–11; 2011, Categoricity Theorem and Cor. 0.8]. He named the next step: structures "with embeddings which move ordinals" [source: 2001, §13].

A level counts as finished when it has a recursive finite calculus, those four results with explicit hypotheses, a theorem saying which embeddings the patterns recover, comparison under iteration where that applies, strength bounds from both sides, and a use in an actual proof. Track A also needs one construction that yields its four families and carries a theorem between them.

**With the copies that are meant (seeds that fit the movers, dyadic charts), no level whose patterns contain moving maps passes this test yet.** The order calculus of stage 3 passes the part that is stated in Lean; its patterns are lists of names of points, without moving maps, and strength bounds from both sides are missing for it as a level. For the **names alone** of the calculus with order, sums and marks they are there, and low [Lean and source + hand, audit C1]: the names over a linear order X, with order, sums and marks, form the order ω^((⊥+X)×ω^ω), whatever θ is and without a measure, and the points of every iterate along X are this order (`Nor.iso`, `Nor.iter`); for a well-order X its type is ω^(ω^ω·(1+type X)) (`type_nor`).

By maps on codes that keep the order for every X (`down`, `up`) "N(X) is a well-order for every well-order X" is equivalent to ACA₀ over RCA₀, given the theorem of Girard and Hirst on ω^X, which was read in later papers only; that the maps keep the order is proved in Lean, not written out in RCA₀. This measures the notation, not a measure, not well-founded iterates, not the theorems on least copies and recovery (`lanes/main/agents-2026-12-23/names-order-type/NOTE.md`).

#### The test as one definition

**The part that can be stated is one definition [Lean, `RoadCrossRootMainBench`, audit 26]:** `Level.Passes` asks, for an arbitrary calculus of finite patterns, that occurrence is decidable, least copies exist, names (pointed patterns) have a computable comparison, any two worlds agree on shared patterns, and the maps that carry copies to copies are the given embeddings. `Level.Front` is the second score of decision 3. Stage 0 passes, in the language without zero and sum (`zero_passes`), and so does the order calculus of one measure, for the points with a name (`order_passes`).

Patterns with one moving map do not pass along any infinite index order (`oneMover_not_passes`); along every infinite ordinal they have the second score, with one primitive recursive program for all of them that gets the pattern and a code of the ordinal (`movers_front_all`, `movers_uniform`; one code for all ordinals from ω^ω on) [Lean, second reader: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/movers-front/NOTE.md`]; the list can change with the ordinal, but only at finitely many computed places (`same_front`, `exD_least`). For moving maps there is a primitive recursive class of patterns that passes all five parts, along all infinite ordinals (`closedMovers_passes`) [Lean, audit 33]; every copy of any pattern lies in a copy of one in the class (`fill`), which depends on the copy.

This level has finitely many kinds of patterns for each size (`closedMovers_few`), but `Types` fails, and its condition `Closed` is no closure of sets: every finite set is a copy of a `Closed` pattern (`old_all`).

**From the increasing maps of the indices, which are the maps between iterates seen on the points κ_i, one gets a closure:** for x < y add the first point to which x cannot move while y stays. It is one of several natural choices; the points that are fixed with y give another one, with finite hulls (`clF_hull`) but without least copies: in each α ≥ ω^3 there is a closed set of 15 points with two incomparable copies and none below both (`clF_no_least`). There are finitely many minimal copies, one list for all worlds (`clF_min`, existence). Both closures together give a level `mrb` with the five parts and a representation theorem (`mrb_passes`, `mrb_rep`); its patterns are those of `mrp` below with a mark for steps by 1.

**The reason is general:** each finite tuple of points is the image of a tuple below ω^ω under an embedding (`from_below`). So a property of tuples that the embeddings keep and reflect is given by patterns of `mrb` with places and occurs below ω^ω if at all (`ceiling`), and its minimal tuples come from one finite list (`min_partsB`). Order, comparison of distances, `Fixed` and "this finite partial map belongs to a mover" are such properties; "the first point that can stay when x goes to y" is not (`fst_not_inv`) [Lean, not audited; `lanes/main/agents-2026-12-23/closure-fixed/NOTE.md`].

Its finite closed sets have a calculus `mrp` that passes the five parts for all ordinals (`mrp_passes`), with a representation theorem (`mrp_rep`), embeddings described without patterns (`scales_iff`): the maps that keep and reflect which finite partial maps extend and take finite closed sets to closed sets (`scales_char`, same file; from ω to ω only n ↦ a + n), and for each finite diagram of points and maps one finite set of closed patterns for its minimal copies, movers going into longer orders (`min_parts`, existence; a program for maps that must belong to movers is `min_program`, below).

Limits: the patterns contain two relations defined from movers, not the maps themselves, which they decide (`moves_pattern`); they amount to weak orders of steps ω^ε (`weak_orders`), and along ω there is one kind of pattern for each size (`along_om`) [Lean, second reader: `lanes/main/agents-2026-12-23/audit-movers/NOTE.md`; `lanes/main/agents-2026-12-23/mover-rep/NOTE.md`]. The level `mmp` has the maps in its patterns: closed sets with finitely many partial maps, each belonging to a mover, with the five parts and a representation theorem with the maps (`mmp_passes`, `mmp_rep`).

**It is a definitional expansion of `mrp`: the named maps add no condition on the copies (`mmp_expand`).** Which maps are named is a label. The points of the pattern decide which partial maps belong to movers, and also the order of all points that one gets by applying their least movers any number of times (`words_order`), because each copy is the image of the least copy under an embedding (`from_least`). A finite set closed under a mover is fixed by it (`app_fixed`); if the mover itself belongs to the world and is named, not all worlds agree (`nam_not_agree`, two movers on ω + 2). Along the iterates of one L_δ[V], V normal at δ and ω·δ = δ, the patterns see only the order of the indices (`iter_copy`), and the iterate of a well-founded stage gives the same patterns (`stage_points`, `stage_copy`). A program computes the finite set of `min_parts` for maps that must belong to movers (`min_program`).

**Do the maps carry information?** Two conditions compare a level with its patterns without maps [Lean, not audited; `lanes/main/agents-2026-12-23/content-test/NOTE.md`]. `Own`: some copy is not forced by a finite pattern without maps in the same world. `News`: some point of a least copy has no name without the maps; it implies `Own` if least copies exist without the maps (`News.own`). `mmp` over `mrp` meets neither, in no world (`mmp_not_own`, `mmp_not_news`). `closedMovers`, `oneMover` and `allMovers` over order alone meet `Own` along every infinite α and `News` along every α > ω. Along α the names of `mrp` are the points below ω^ω (`mrp_named`). `nmv b h` with h not the identity meets both along every α > ω^ω, over `mrp` with first point 0 (`nmv_news`). The conditions do not measure content: the made-up level `blk`, whose map is a colour, meets both, passes the five parts, and has `Types` and `Few`. So the first way of decision 7 can be met by a level without content.

**One named map for all worlds (`nmv`).** The patterns are those of `mrp`; they may also say S x = y for one map S of the indices, the same for all worlds, and copies must start at 0. This condition is needed: without it the level of 1 + ξ has no least copy for "two equal steps, the middle point fixed" (copies 0, ω, ω·2 and ω, ω+1, ω+2). With it, S = β + … is an embedding of its own level only for β = 0. All worlds agree iff every pattern that occurs has a least copy (`fam_agree_iff`); this can fail (`spike_not_least`), but not for a map with S 0 < ω^ω that takes each step by a power of ω to such a step, with one increasing map of the exponents. For the maps that act on the exponents of normal forms by a strictly increasing h : ℕ → ℕ and add a fixed β < ω^ω in front, least copies always exist (`nmv_least`), and the level passes the five parts iff h is computable (`nmv_passes_iff`); examples are ω·ξ and β + ξ (`mv_mul`, `mv_add`). The named map adds conditions on the copies of some pattern unless it is the identity (`info_iff`). Which sets are copies does not depend on S: the finite sets that contain 0 and are closed under stops, and the empty set (`fam_exact`). What the level knows of the ordinals is small: a point is a finite list of exponents, S acts on the finite ones by h, and the infinite ones are all alike. All names have values below ω^(ω+ω), and all worlds from there on have the same patterns. A smaller class, closed also under preimages of S, has finite hulls (`exists_hullS`), and its finite members are copies (`clS_copy`). `Few` and `Common` hold; `Types` and `Omit` fail, and `Lies` fails for ω·ξ (`mul_not_lies`). Open: β ≥ ω^ω, a condition for arbitrary maps, families that do not fit together, what restriction preserves, iteration, strength [Lean, second reader, whose own additions (need for the condition on 0, maps that keep steps, bound ω^(ω+ω)) are Lean in scratch only: `lanes/main/agents-2026-12-23/audit-named/NOTE.md`; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`].

Open: strength bounds, use in a proof, a program for diagrams with forbidden maps; whether decision 7 accepts a level in which the copies are the same with and without the named maps [Lean, second reader: `lanes/main/agents-2026-12-23/audit-late/NOTE.md`; `lanes/main/agents-2026-12-23/mover-maps/NOTE.md`].

**Along ω the level `closedMovers` says nothing about moving maps:** there a pattern is in its class iff the numbers 0, …, m−1 are already a copy, and with this restriction every primitive recursive relation passes (`closed_om`, `filled_passes`, `RoadCrossRootMainBenchContMov`). Content is above ω, where the maps must force each gap ω^k (`closed_least`; all values below ω^ω). The worlds of both levels have order only and no measure. The embeddings of `closedMovers` are the maps that follow the shifts (`Follows`), which is the condition "carries copies to copies" written out; from ω to ω they are the increasing maps with non-decreasing steps (`follows_nat`). For all increasing maps recovery fails.

Order with addition of one measure fails the first score along every index order (`sums_not_least`), has decidable occurrence along every index order (`sums_occ`) and the second score along ω (`sums_front`); recovery fails between index orders with an increasing map from one to the other (`sums_not_recover`, audit 29). Under total F all valid tapes, and Mixed among them, have decidable occurrence and the second score with charts as copies (`valid_front`, `mixed_occ`, `mixed_front`) [audit 28]. For each part an artificial calculus fails it. Comparison under iteration, strength and use are not in the definition.

**It says something only for a level whose patterns and copies are fixed beforehand:** with constants as patterns every computable presentation of a linear order passes, and with ranks as constants Mixed passes, which says nothing (`tag_passes`, `mixed_tag`, `audit-26/scratch`; `mixedOcc`). Asking for a finite relational language does not repair this: stage 0 meets the condition, the order calculus does not, and a finite language that carries the numbering of the points passes for every computable order (`zero_lang`, `order_not_lang`, `trail_passes`; audit 28), also with exact copies (`trail_exact`, `audit-28/scratch`).

Two conditions together exclude the known tricks, and stage 0 meets both: every nonempty finite set of points is a copy of a pattern that determines what its copies look like (`Level.Types`), and for each n there are finitely many patterns with n points up to having the same copies (`Level.Few`) [Lean, `RoadCrossRootMainBenchContDef`, `ContTab`, audit C1]. With both, in a world with infinitely many points some pattern has infinitely many copies, so not all patterns can be names (`names_out`). Order with addition meets them too; the order calculus, `decomp` and `closedMovers` do not. They do not measure content: order alone passes with both (`line_rat`).

A level counts as finished only with both, or with a representation theorem for an independently specified calculus of finite closed structures (decision 7; `lanes/main/agents-2026-12-23/test-content/NOTE.md`, section 6). For Mixed the level meant is the one with charts as copies, where least copies are open. `Agree` is weaker than Carlson's categoricity, which gives an initial segment. Table level by part: `lanes/main/agents-2026-12-23/benchmark-test/NOTE.md`.

### Notation

- C = rank(p_BO) = Bheight = O = W = A [Lean, A-R1800, 1805, 1816, 1819]. The control-case height. Equal types only: the set of code values is a proper subset of the core positions (A-R2237), and no algorithm identifies names across the two-row, Buchholz and tape presentations.
- Valid tapes go on above C. U is the supremum of ranks of valid stable ranked tapes, R of all valid ranked tapes. Exactly the ordinals below R occur, and R = U or U + ε₀ [Lean, A-R2047].
- Mixed is the recursive moving language of A-R2254–2306. Hₙ are its strict rank boundaries above C and H = sup Hₙ, the least common fixed point above C of the functions Fₙ [Lean, A-R2262, 2266]. H + ε₀ ≤ U, and H itself is the rank of a valid stable tape that is not in the Mixed language [Lean, `RoadRankADiagonal.attained`, `stable_room`].
- For the image system I, if countable sets are bounded (so in particular under a normal measure or a rank map): D ≤ S ≤ K, with D the positive first stage (= least positive core, A-R2312), S the signed first stage, K the least signed core point. For E: S_E ≤ C_E. With full positive displays, R ≤ sup bₙ ≤ D for the bare display starts bₙ [Lean, A-R2079, 2090–2092].

### Stages

### 0. Pure R₂

*Has:* The four benchmark results, for the language of the order, R₁ and R₂ without zero and sum (`RoadCrossRootMainStage0`); the height C identified independently; a primitive recursive well-order of type C with translation to BO addresses (A-R1923); cut-elimination heights and a consistency reversal in the ambient logic (A-R1912, 1924).

*Lacks:* Nothing as a control case. A translation of names to pure codes is not needed by any target.

### 0+. Higher rows, arithmetic

*Has:* Partial order-three comparison when either value is below (b+1)·ω^ω (A-R2245–2251); signed positions (A-R2233–2238); WQO criteria on height ideals (A-R2229–2231).

*Lacks:* Global recognition and comparison. WALLS3 is parked.

### 2a. Native E and I

*Has:* Joint rows, completion, invariance, countable cores; positive closure on I (A-R2312).

*Lacks:* Both closure decisions; signed occurrence; least copies; effective comparison; rank calibration.

### 2b. Recursive Mixed

*Has:* Recognition from the raw tape, `Computable` in the sense of mathlib (`mixedOcc`), exact comparison, structural WQO, a canonical representative of least depth, literal base change, exact order type of positions (A-R2285, 2291–2306); a ranked β-calculus connection (A-R2313); **a chain name for the exact rank of every recognized tape, computed from the tape alone, with comparison** (A-R2404–A-R2410); **a translator that actually runs, with names as walks, a least-root normal form and executed comparisons** (`transMixedR`, `qiNormalizeC`); the stem's least chart [0,1,2,4,256] (`RoadStem256`); on critical names, patterns recover only the table data (`RoadRecoverPattern.named_invariant`).

*Lacks:* Pointwise-least copies beyond the stem (waits for an open exact value, see MIXED-MINIMA); a weak-base strength result (FINITE PROOF, at its stopping point); strength bounds from both sides; an account of comparison under iteration; patterns on arbitrary points across unrelated movers (RECOVER). It also misses ranks that valid tapes attain: C + 1 and every Hₙ [lane, `Exchange.lean`, `Boundary.lean`], and H itself [Lean, `RoadRankADiagonal`].

### 2c. Unrestricted Qi tapes

*Has:* Validity decidable; ranks for every valid tape from a rank map (A-R1839) or a normal measure.

**Under one root:** comparison with canonical names and the order isomorphism, for a valid ranked root whose cone has finitely many unstable tapes, a condition with a primitive recursive test (stable roots: A-R2022; the rest: `tame_compare`, `tameB_spec`, `tameP_pr`, `Tried.exact`, `Tried.iso`); it is wrong for some other roots (`stable_needed`; with five rows for exactly two, if they have a rank, `five_iff`); for the exact condition (`fit_iff`) no test is known; a second comparison is never wrong at a valid ranked root, but does not always answer (`ncmp_sound`).

**Names** with comparison on the class `CompositeInput` (A-R2419, 2420), at every supported base (`BasesName`).

**Under total F** the finite list of all pointwise-minimal charts (`RealizeTapeFront.exact_front`) [Lean]. All names and limits: `lanes/main/cross-root/STATE.md`.

*Lacks:* A comparison across roots for every valid tape below H, and names that run for all of them; they run on `NamedC tabS`, so on `OrdK` (`names_named`, `names_ordK`; see CROSS-ROOT). A structural WQO that is monotone for the rank beyond the classes `OrdP` and `OrdW` (`covP_wqo`, `covW_wqo`) and the names below C (`names_wqo`, by a gap theorem for finite trees, `TreeGap.gap_theorem`, a file over mathlib alone) [Lean]: on the tapes reached from the chain bases the relation is a WQO (`lift_wqo_all`); whether it is monotone up to the steps `VStep` from C on, as below C (`lift_rank_V`), is open, `LiftOrd` would give it. Canonical witnesses among all tapes (among those reached from the chain bases: a tape with the least number of rows for every rank below H, `rowsC_least` [Lean]).

An upper bound for R without a measure or I3, or one with a notation (under a normal measure all valid ranks lie below the countable ordinal `posStageOneI`, `ranks_below_posStageOneI` [Lean]).

**Under total Laver F (`Leveled`; it follows from I3) some valid tape has no pointwise-least unlabelled chart** [Lean, `Counter.no_least`, `rank_no_least`; A-R1806, 1837].

### 3. One measure

*Has:*

#### Names of measures

One normal measure; nothing on several.

**Names** (normal measures on all subsets of a well-ordered Ω): two names give the same measure below U iff they agree on a set in U; Mitchell's order and the rank are read off the names at almost all points; at most 2^#Ω measures lie below U; W is below U iff it belongs to the ultrapower by U (`same_iff`, `below_iff`, `rankIso`, `card_pred_le`, `mitchell_iff_mem`); one name of W for all measures above it, if the rank of W is at most #Ω⁺ and at most #Ω measures share it (`absolute_of_few`).

#### Comparison of iterates and levels

**Comparison** (θ regular, uncountable and above the numbers of functions; both iterates along θ well-ordered; no large cardinal): a set in both iterates is large in both or in neither (`Measured.compare`; the size condition is needed, `size_needed`); under the same rule one iterate is an initial part of the other (`Short.initial_part`); for the rule `pairRule` the sets of the iterate below an ample E are the sets of ordinals of L_E over the club filter (`Short.iterate_sets`).

This applies to a U that is a normal measure for the sets and functions with a number below δ, δ a closed limit of closed ordinals (`inner_initial`); for ample δ this says that U is a normal measure on κ for the sets and functions in L_δ[U] (`normalAt_iff`), and if the iterate is well-ordered, its length E is ample and its sets are exactly the sets of ordinals, bounded in E, that belong to L_E over the club filter (`iter_ample`, `iter_sets`).

For all sets of the level [Lean, audit 27]: if δ is ample, V is such a measure, θ is regular, uncountable and above the number of functions κⁿ → κ, and the iterate of (L_δ[V], ∈, V) along θ is well-founded, then this iterate is isomorphic to (L_E[C_θ], ∈, C_θ) with E ample (`set_iterate`) and E > θ (`iterate_small`; θ > |δ| is enough, `iterate_delta`), and of two such iterates one is an initial part of the other (`set_initial`); well-foundedness along countable orders is enough (`set_iterate_of_countable`). These iterates are the usual iterated ultrapowers, with functions in the structure, step by step with their maps (`siter_isIter`), and along a well-order these are unique up to isomorphism (`iter_unique`), so the comparison holds in the usual words (`iterated_ultrapower`, `iterated_compare`) [Lean, audit 30].

Every well-founded iterate is again some L_δ'[V'] with δ' ≥ δ ample and V' a normal measure on the image of κ for its sets and functions (`stage`); the maps between these stages fix what lies below their κ and send it to the next one (`pi_fix`, `pi_kap`), V' is read off from the next map (`pred_iff`), iterating a stage along J is iterating along I + J (`stage_add`), and stages compare as the first structures do (`stage_compare`) [Lean, audit 32]. For a club of stages λ < θ two iterations have the same critical point λ, and their measures agree on the common sets (`agree_club`); the measure of a stage is in no later stage (`pred_notin`), though it can be in its own (`pred_in`).

κ determines V ∩ L_δ[V] among structures with δ ≥ (2^θ)⁺, θ = (2^κ)⁺, whose iterates of length below θ are well-founded (`measure_unique_explicit`; in Lean the only examples are normal measures on all subsets of κ); so for two normal measures W, W' on all subsets of κ, L_d[W] = L_d[W'] for every ordinal d, and W, W' agree there (`one_measure`), after Jech, Theorem 19.14(ii), with a hypothesis on all subsets or on the iterates instead of a measure in L[W] only [Lean, audit 33]. If V is normal on κ also for a level L_μ[V], μ ≥ δ a regular cardinal, all iterates along well-orders are well-founded (`wf_level`); so two V, V' that are normal measures on κ at all levels give the same levels and agree on them (`inner_one_measure`, Theorem 19.14(ii) for levels).

For κ ≤ κ' and large δ, δ' a stage of the first structure has critical point κ', and it and the second structure have the same subsets of κ', the same large ones and the same common levels (`level_two_kappas`, 19.14(iii) for levels) [Lean, restated from plain definitions: `TwoOrdinals`].

#### Small levels

There are V that are not the trace of a normal measure on all subsets of κ: if some well-order has a normal measure on all its subsets, there are countable κ < d and W, normal on κ for the sets and functions in L_d[W], d ample, with well-founded iterates along all well-orders, so that no normal measure on all subsets of κ exists, which is clear for a countable κ and says nothing about W (`small_level_exists`). It is the collapse of a countable elementary part of a level L_δ[U] (`condensation_move`, `wf_down`), so it still comes from such a measure somewhere; its iterate of length κ_U is a level L_E[U], E < κ_U⁺ (`compare_countable`).

It can be taken so that each element is definable, and then its theory determines it (`ptw_unique`) [Lean, the existence restated from plain definitions: `SmallLevel`; `lanes/main/agents-2026-12-23/small-levels/NOTE.md`]. What happens above such a level is exact: if W is normal on κ at d, d > κ a limit, and all ordinals below κ are definable in L_d[W] from one finite tuple, then L_{d+2}[W] has a map from ω onto κ (`exists_onto`), and no W' ⊇ W is normal on κ at any e ≥ d + 2 (`no_extension`); the example is still normal at d + 1 (`small_level_exact`).

Two levels with definable elements, well-founded iterates and the same κ are equal if in both Łoś's theorem holds for all formulas (`Unif`, `los_all_iff`; the maps into the iterates then keep all formulas; `ptw_kap_unique`) [Lean, audit C3; `lanes/main/agents-2026-12-23/small-levels-2/NOTE.md`].

#### Disagreement below κ⁺, and the bound κ⁺ of L[U]

**Two small levels with the same κ need not be comparable** (nothing is said on definable elements here)**:** if U is a normal measure on all subsets of κ, then for almost all ξ < κ there are two levels L_d[W], L_d'[W'] with ξ < d, d' < ξ⁺, both normal on ξ and with well-founded iterates, and a set in both that is large for W and not for W' (`levels_disagree_ae`; `not_initial`); there are also such levels with ξ, d, d' countable (`levels_disagree_countable`). If both lengths are at least ξ⁺, the two measures agree (`AgreeFromPlus`). The proof is indirect and names neither ξ nor the levels. Statements from plain definitions: `RoadCrossRootMainPlainDis` [Lean, definitions read by the main thread, not audited; `lanes/main/agents-2026-12-23/disagree-plain/NOTE.md`; an earlier form with an assumption on L[U], `levels_disagree`, audit C3].

**The same at κ itself, against U:** there are a level L_d[W] with κ < d < κ⁺, normal on κ and with well-founded iterates, and a set y in L_d[W] and in L_d[U] with y ∈ W and y ∉ U (`disagree_measure`; L_d[U] is a small level too, so κ and d do not determine the measure), so in `AgreeFromPlus` it is not enough that one length is at least κ⁺ (`DisagreeMixed`); **The bound:** let μ be κ⁺ of L[U], the least ordinal above κ onto which no function in L[U] maps κ. For each e < μ there are small levels of length > e that disagree with U and with each other (`disagree_below`; that their length can be taken below μ is not in Lean, but each disagreement with U on a common set already occurs at some length below μ, `low` in `audit-bound/scratch/Bnd.lean`), also at the same length as a level of U (`same_length_below`).

For W normal on κ at length d ≥ μ: W agrees with U on the common sets iff κ⁺ of L[W] is at most d (`agree_exact`). For an uncountable cardinal κ, two measures, each normal on κ at a length at least its own κ⁺ of L[·], have the same levels and agree on them (`agree_own_plus`; no measure on all subsets is assumed) [Lean; second reader: `lanes/main/agents-2026-12-23/audit-bound/NOTE.md`; `lanes/main/agents-2026-12-23/agree-bound/NOTE.md`]. If μ has cofinality ω, there is a W, normal on κ at length exactly μ with well-founded iterates, that disagrees with U on a set in L_μ[U] and L_μ[W] (`disagree_at_plus`), so the condition in `agree_exact` is needed there.

For any μ, a small level that disagrees with U at some length d ≥ μ gives one at length μ (`cut_exact`) [Lean, second reader: `lanes/main/agents-2026-12-23/audit-late/NOTE.md`; `lanes/main/agents-2026-12-23/agree-gap/NOTE.md`]. Open: μ < κ⁺ of uncountable cofinality.

There are |μ| many such levels, pairwise in disagreement (`disagree_plus`), so from U alone always κ many, that is uncountably many (`DisagreeKappa`), and κ⁺ many if μ = κ⁺ (`DisagreeFull`), which follows if each relation on κ is in L[U] (`RelationsEnough`); for families in which the i-th level disagrees with U and with all later levels on one set, |μ| is the largest number (`FamilyCard`) [Lean; second reader: `lanes/main/agents-2026-12-23/audit-bound/NOTE.md`; `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`]; for each list in L[U] of κ sets of U there is a small level at κ that has all of them as large sets and still disagrees with U (`disagree_list`).

Statements from plain definitions: `RoadCrossRootMainPlainMix` [Lean; second reader: `lanes/main/agents-2026-12-23/audit-disagree/NOTE.md`; `lanes/main/agents-2026-12-23/disagree-mixed/NOTE.md`]. Open: κ⁺ many if μ < κ⁺; then the i-th level cannot disagree with all later ones on one set y_i in L[U]; sets y_i outside L[U], and sets that depend on both levels, are not excluded. `Unif` does not follow from definable elements and well-founded iterates, if there is a normal measure on all subsets of some κ (`no_unif_level`), and levels generated over all ordinals below κ and at most one more element are not unique for κ (`levels_two`, with the assumption on L[U]) [Lean, audit C3; `lanes/main/agents-2026-12-23/small-levels-3/NOTE.md`].

Open: uniqueness of levels with definable elements without `Unif`; a criterion for when two given levels are comparable.

#### Plain definitions, J-levels, index orders

The main theorems can be read in one file that imports only mathlib, `RoadCrossRootMainPlainMeas.lean` (24 definitions, 9 statements, proved in `...PlainMeasProof.lean`), and the stronger later ones in `RoadCrossRootMainPlainMore.lean` (10 statements with two more definitions: uniqueness for measures at κ⁺ (`same_of_plus` in the proof file: for any two δ, δ' ≥ κ⁺), condensation, iterates for δ = ω^(ω^a), a a limit, levels with a countable κ, elementary maps at uncountable cardinals ν with cof ν ≠ cof κ, along well-orders); the translation found no difference from the words of the library, but some clauses that say nothing and hypotheses hidden in definitions (`lanes/main/agents-2026-12-23/plain-measure-2/NOTE.md`).

For levels closed under rudimentary functions: J_δ[V] = L_δ[V] for every class V if ω·δ = δ (`LevelsAgree`; not at d + ω for V = ∅, ω·d = d > 0, `levels_differ`; the condition is not necessary, since the levels agree at ω; for which other δ they agree is open here), so uniqueness from κ⁺ and condensation at ω^δ = δ hold for J-levels (`OneMeasureJ`, `CondensationJ`; no fine structure). An ordinal has a normal measure on all its subsets iff it is a measurable cardinal, defined from the ultrafilters of mathlib (`MeasurableIff`; at ω there is the ultrafilter but no normal measure, `OmegaDiffers`) [Lean, audit C4; `lanes/main/agents-2026-12-23/j-levels/NOTE.md`]. For index orders that are not well-orders the first plain definition of an iteration (`IsIteration`) is too weak: along ℚ every structure is an iterate of itself.

The definition by points and functions of finitely many variables (`IsIterateAt`) is right for all linear orders: for δ = ω^(ω^a), a a limit, κ < δ and V normal on κ for L_δ[V], the iterates of L_δ[V] exist along each linear order (`IteratesExistAll`); for every structure and every linear order they are unique, by exactly one isomorphism that respects the maps and the points (`IteratesUniqueAll`); for these levels the new notion implies the old one, and along well-orders they are equivalent (`IteratesAgree`); a level with the identity map is never its own iterate along a nonempty order (`ConstantNew`; for limit δ with no other map either, `never_itself` in the scratch files of audit C4) [Lean, audit C4; `lanes/main/agents-2026-12-23/plain-iteration/NOTE.md`]. These statements supersede `IteratesExist` and `LevelIteratesExist`.

An increasing map σ : W → W' gives exactly one map of the iterates that sends the value of each function at points κ_b to its value at the points κ_σ(b), for every structure (`IndexMaps`); for these levels it preserves bounded formulas and one existential quantifier before them (`IndexSigma`), for an uncountable cardinal δ with cof δ ≠ cof κ all formulas (`IndexAll`), and for some δ with ω^δ = δ not all, for each V that is normal on κ for L_δ[V] (`NotAll`). Along ℚ the shift by 1 gives an automorphism that fixes the image of L_δ[V] and moves all points (`RationalShift`). For a < b the map S_a → S_b adds nothing below κ_a, and κ_a is not in its range (`CriticalPoint`). The iterates of a level along all well-orders are well-founded iff the one along ω₁ is (`WfOmegaOne`).

For every structure, iterates along finite orders whose maps keep s = {x, y} give iterates along all linear orders (`ExistFinite`) [Lean, audit C4; `lanes/main/agents-2026-12-23/index-maps/NOTE.md`].

#### Levels from games and ideals

For δ < κ⁺ uniqueness fails for some ample δ, also with well-founded iterates, if κ has a normal measure on all subsets (`disagree_measure`); without this hypothesis, so for the structures of `exists_level_card`, it is open. Such a V exists with an ample δ < κ⁺ and well-founded iterates if κ is uncountable and the first player has no winning strategy in the filter games on κ of the lengths below κ⁺ (`exists_level_card`; `Answers`, a variant of the γ-filter property of Holy and Schlicht) [Lean, audit 29]. The proof uses one strategy, and that this one does not win is equivalent to the existence of V (`level_iff`).

The game hypothesis follows from a normal ideal on κ whose positive sets are distributive for κ many open dense families (`NormalFilter.answers`, `exists_level_ideal`) [Lean, audit 30]; a normal measure is the case with an atom (`measure_iff_atom`). By Foreman, Magidor and Zeman (arXiv 2009.04074, Theorem 1.5) such ideals exist in a model of GCH in which κ is not measurable (definitions compared in audit 30, construction not checked). This does not lower the consistency strength: forcing with the positive sets makes κ measurable [hand]. A dense family of positive sets closed under descending sequences of length ≤ κ is more than is needed: under 2^κ = κ⁺ it gives a normal measure on all subsets (`measure_of_dense`).

#### Calculi for the points of an iterate

**Calculus** (θ regular, uncountable): finite names with primitive recursive comparison for the points without parameters of every iterate, for the order (`named_iff_free`, `nlt_iff`, `nlt_primrec`) and for order and addition (`all_named`, `cmp_iff`, `cmp_primrec`, for primitive recursive orders of the indices), with recovery of the shifts (`recover_iter`; with addition `recover_plus`, from order, sums and the maps x ↦ x·ω^(ω^j) for all j, none of which can be left out: `each_needed`); for patterns of points over the order the four benchmark results (`occurs_iff`, `least_copy`, `agree`) [Lean]; for patterns of points with order, sums, closed points and 1 (`RoadCrossRootMainMeasPat*`): the same patterns along all infinite index orders (`same_infinite`), primitive recursive tests (`occurs_iff`, `occursFin_iff`), no least copy in general, already for three points (`three_no_least`), but one without sums (`least_without_sums`), and along ω a computable finite list of the minimal copies (`minCopies_iff`) [Lean, audit 26].

Decomposed patterns, in which each point is a sum of points marked as indecomposable whose order is decided, have a unique least copy along every well-order that carries one, with the same names along all nonempty ones, finite ones included, also with the maps x ↦ x·ω^(ω^j) (`least_full`, `least_names`). The least copy, and the comparison of points of least copies, are primitive recursive (`leastOf_iff`, `cmpName_iff`), by a search that is not practical. The copies of any pattern are the restrictions of the copies of the decomposed patterns that contain it (`in_closed`); different copies may need different ones, so this gives no least copy for the pattern itself.

With the maps, all infinite orders still carry the same patterns, and occurrence and the list of minimal copies along ω are primitive recursive (`alk_infinite`, `occ_iff`, `minCop_iff`). A map between iterates is a shift iff it keeps the true facts of all finite tuples; no bound on j is enough (`recover_facts`, `bounded_facts`) [Lean, audit 31]. The level of the decomposed patterns with order, sums and one relation x·ω^(ω^j) = y for each j passes all five parts of the test, along all well-orders of the indices (`decomp_passes`); with a bound for j exactly recovery fails (`decompN_four`, `decompN_not_recover`), so the infinitely many relations are used, and `Passes` does not judge this; every point without a seed is a constant of the calculus, and recovery says that the operations generate each world from the seeds [Lean, audit 33].

Their least copies are computed directly, without a search (`direct_iff`); each point along ω has a normal pattern (`nform_iff`); n indices are enough for a pattern on n points (`finite_bound`) [Lean, not audited].

#### All patterns in the finite language

**All patterns in that finite language** (`lab`): both conditions of decision 7 hold (`lab_types`, `lab_few`), with recovery, decidable occurrence and the second score in every world, and the minimal copies have the same names in all worlds with infinite index orders (`min_names`) and compare alike (`lab_all`); the first score fails, because a pattern that decides all facts about its three points can still have no least copy (`typ_no_least`). So `lab` is not finished in the sense of decision 7. [Lean, audit C1; `lanes/main/agents-2026-12-23/label-level/NOTE.md`].

#### Closed sets with sums (`clos`)

**All finite closed sets** (`clos`, the other way of decision 7) [Lean, audit C1; `lanes/main/agents-2026-12-23/closed-sets/NOTE.md`]: a set of points is closed if it contains 0, 1 and with each point the parts of its normal form (partial sums, last summands, factors, marks); this is said on points only (`Cl`), and Carlson's weaker condition, with 0 and 1 added, is carried along (`Ca`). The copies of the patterns are exactly the finite closed sets, each a copy of exactly one pattern, and two closed sets have the same pattern iff they are isomorphic for the eight relations, also between worlds (`clos_rep`).

The level passes all five parts of the test along all well-orders and for all regular uncountable θ (`clos_passes`), also if the class of patterns does not ask for a copy (`wkl_passes`), with finitely many patterns of each size; `Level.Types` fails, since a copy contains 0 and 1 (`clos_not_types`); the pattern of a closed set determines all facts about its subsets (`clos_sub`), and the minimal copies of arbitrary patterns are the chosen parts of least copies of finitely many closed sets (`clos_names`).

**The patterns have a finite list of first-order axioms** (`Ax`, 17 conditions and two on the format, written down before the proofs): a finite structure satisfies them iff it is the pattern of a finite closed set in the sense of `Cl` (`ax_iff`, `ax_rep`; for `Ca` there is no list), and with only "every point is built from its parts" as the condition a pattern occurs iff it satisfies the list and the index order is long enough (`wkl_occurs`) [Lean, audit C1; `lanes/main/agents-2026-12-23/closed-axioms/NOTE.md`].

#### Shifts and existential formulas

**Shifts and existential formulas** in the iterates of this level: an existential sentence is false along all orders, or true exactly along those with at least k elements, for one finite k (`ex_level`). The shift along X ⊆ Y keeps existential formulas with parameters iff every new index is a limit of old ones, from below or from above (`she_iff`, all linear orders); for one finite tuple, along well-orders, the condition is finite and is read off the least closed set around it (`tup_iff`). The analogue of ≤₁ on seeds is simple: for i < j, i ≤₁ j holds iff i is a limit place, whatever j is (`le1_iff`).

For all first-order formulas it is different: if the k-th mark stands for the number k, addition and multiplication of numbers are definable in every iterate, by the same formulas, also along the empty order (`arith`), so the full theory is undecidable [hand]. This is an application inside the level, not a use in a proof [Lean, audit C3; `lanes/main/agents-2026-12-23/shift-elementary/NOTE.md`].

#### Strength of the level of closed sets

**Strength of the level of closed sets** (`rep_nor`, `occ_nor`, `rec_nor`, `least_nor`, `minimal_nor`, `wo_nor`; second reading in `lanes/main/agents-2026-12-23/stage3-page-2/NOTE.md`; `lanes/main/agents-2026-12-23/closed-strength/NOTE.md`). Over N(X) alone, without θ: representation, uniqueness, occurrence and recovery hold for every linear order X; least copies exist exactly for good orders (finite or beginning with ω); only the well-ordering of N(X) and minimal elements of sets of copies need a well-order [Lean]. All parts of the level are provable in RCA₀ [hand; arithmetical cores in Lean].

Beyond the level, for all countable well-orders X given by their order relation alone: one function to the least copies of all patterns is equivalent to ACA₀ (if the first ω elements of X are given as a sequence, RCA₀ is enough), minimal elements of all sets of copies, for all patterns, to BΣ⁰₂ (for one fixed pattern RCA₀ is enough), WO(N(X)) to ACA₀ [hand, constructions in Lean]. So the theorems of the level have no strength above RCA₀, by hand; weaker theories were not examined. **In every model of RCA₀, numbers possibly nonstandard** [Lean, ten modules `RoadWeakBaseClos*`, not audited; `lanes/main/agents-2026-12-23/clos-models/NOTE.md`]: a copy is a renaming of its seeds and marks and grows with them, along every linear order (`copy_ren`, `ren_copy`, `ren_le`); along a well-order each pattern with a copy has a least one (`least_copy`); one function to all least copies exists for every well-order iff Σ⁰₁ comprehension holds (`ca_iff_clos`). Patterns are given there by a closed tuple of names, not by data with `Ax`. On ℕ the coded notions are the usual ones (`pat_true`, `copN_true`). Still by hand: `Ax` inside a model, representation, uniqueness, occurrence, recovery, comparison, agreement, and the equivalences with BΣ⁰₂ and for WO(N(X)). "In every model" is provability by the completeness theorem, not proved here. By the list `Ax` the class of patterns is specified without a search for copies; the list was read off the normal form, and closed, 1, indecomposable, mark and consecutive are basic relations of it.

It also shows how simple this calculus is: which structures occur, the hard question in a calculus with strength, is settled by a first-order list. Points without seeds are constants. For a finished level a proof that needs the calculus and moving maps are missing; its strength is known by hand, and it is low.

#### Systems of equations in ordinals

**A use that is not needed** (`ordinal-systems`): for finite systems of facts x < y, x + y = z, x·ω^(ω^j) = y, x = 1 and their negations in unknown ordinals (mathlib's `Ordinal`), a program lists the minimal solutions (`minSol_iff`, `below_min`, `sols_primrec`), proved through minimal copies of the calculus with sums and these products, not through closed sets; it is a program in principle only, since already for one variable its search bound has more than 10^150 digits; the names over a well-order are an initial segment of the ordinals with their own + and products by ω^(ω^j) (`ord_onto`, `ord_append`, `ord_mul`).

But the bound for minimal solutions, ω^(ω^(J+1)) if all j ≤ J, best possible for each J (`minSol_lt`, `bound_sharp`), has a direct proof by normal forms (`pull_down`), and solvability is decidable by Büchi's theorem, as quoted in arXiv 1803.01418, since these products are definable from + (`mul_def`); in the same way the list of minimal solutions is computable, so what the calculus adds is only that it is primitive recursive [Lean; the steps from Büchi's theorem by hand; audit C5; `lanes/main/agents-2026-12-23/ordinal-systems/NOTE.md`].

With parameters α₀ < … < α_(n-1) of the form ω^(ω^ω·γ), γ ≠ 0, the minimal solutions are finitely many normal forms in the parameters, which depend only on n and the system and are listed by one program (`minP_iff`, `solsP_primrec`); below an uncountable κ these ordinals are a club, for regular κ the largest one with this property (`club_form`, `club_max`). Again a use, not a needed one [Lean, audit C5; `lanes/main/agents-2026-12-23/ordinal-parameters/NOTE.md`]. Statements about ordinals with + and x·ω^(ω^j) are not expected to need the calculus [hand].

#### Finite languages and products

With finitely many relations the test is passed too (`fin_passes`, `fin_lang`): order, sums, closed, 1, indecomposable, x·m = y for a mark m, "is a mark", and consecutive in the sequence 1, ω, ω^ω, ω^(ω²), …; the patterns are decomposed and start with 1, products occur with given marks only, and 'consecutive' is decided for 1 and the given marks (without this a least copy can be missing, `open_next`). Neither the products (if there is a seed) nor 'consecutive' can be left out (`tim_needed`, `next_needed`); points without a seed are constants of the level (`fin_const`). Order, addition and multiplication: the club filter decides the definable relations, and the points of the iterates are the finite sums of ω^p, p a point for order and addition (`mulDecided`, `times_named`, `times_point`).

Its patterns also pass the test (`prd_passes`, `prd_lang`), for all regular uncountable θ and all well-orders, with seven relations: <, sum, product, indecomposable for sums, indecomposable for products, "closed", and x^m = y for a letter x and a mark m; letters are the points ω^(ω^f), and the patterns say "closed" of letters only. The patterns are restricted: every point is decomposed into letters, the order of the letters is decided, and a pattern with powers contains ω, ω^ω and ω^(ω^ω) (without the last a least copy can be missing, `omega_needed`); whether the other restrictions are needed is open.

Sums, products, powers and "closed" are enough for recovery, and none of the four can be left out of this list ("closed" if there is a seed) (`four_iff`, `prd_need`); points without a seed are constants (`prd_const_iff`) [Lean, audit C1; `lanes/main/agents-2026-12-23/product-level/NOTE.md`].

#### Closed sets with products (`pcl`, `frl`, `sds`)

**All finite closed sets for this structure** (`pcl`): closed under the last parts for sums, products and powers by marks, with 0 and 1, said on points only and written down before the calculus; the representation theorem (`pcl_rep`) and the five parts of the test (`pcl_passes`) hold as for `clos`, for all regular uncountable θ and all well-orders.

**It says little:** as soon as a power x^m of a letter x by a mark m occurs in a pattern, all its copies in all worlds are images of one copy under embeddings, so they are renamings of seeds (`pcl_rigid`); other copies exist only for sets whose letters are all closed, for example {0, 1, ω} (`pcl_free`). The class of patterns is described through names, without a search for copies; a list of axioms is open [Lean, audit C3; `lanes/main/agents-2026-12-23/closed-products/NOTE.md`].

**Closed sets with products, without "closed letter"** (`frl`, `fro`, `RoadCrossRootMainBenchFrlDef`, `...Sub`, `...Raw`) [Lean, not audited].

**The maps that carry copies to copies are exactly κ_i ↦ κ_(h i)^(ω^(u i)) with h strictly increasing and exponents u(i) < ω^ω arbitrary; points without seeds are fixed**; the same maps are the ones that keep the true facts of x + y = z, x·y = z and x^m = y (`move_iff`). So "closed letter" is what makes the embeddings renamings. The level `frl` has "x = ω" in place of "closed letter" and a closure without a rule for powers; it passes `Level.Passes` with this class as embeddings, so recovery is partly by definition; with renamings it fails as soon as there is a seed (`frl_shift_fails`). The copies are the finite closed sets (`frl_rep`) and are not all images of one copy (`frl_not_rigid`). Weak:

**the least copies contain no seeds and every pattern occurs in every world, so the patterns do not see the measure** (`frl_seedless`, `frl_occurs`). Without a sign for ω least copies fail in every world (`fro_not_least` with two seeds; without seeds in `audit-combined-5/scratch/Frl5.lean`), first at the pattern of {0, 1, ω, κ, κ'} ("first" by hand), and the second score holds (`fro_front`). Note: `lanes/main/agents-2026-12-23/free-letters/NOTE.md`. With the one further relation "the letters x and y have the same seed" (x ≤ y^m and y ≤ x^m for a mark m; level `sds`) the maps are the same, least copies exist for all finite closed sets, and a pattern occurs iff X is infinite or has at least as many elements as the pattern has classes of letters with a seed (`sds_all`).

The relation is definable; new is only that a finite pattern can say that two letters have different seeds, or that a letter has a seed (`frl_never_apart`, `same_new`).

**None of these levels says anything about the measure: the patterns see at most the number of seeds (`sds_shows`), those of `frl` not even this** [Lean, audit C5; `lanes/main/agents-2026-12-23/seen-seeds/NOTE.md`]. No moving maps occur in these patterns. Transfinite Mitchell rank below the order type (A-R1495, 1521, 1588, 1610). Read against Lean in audits 18 to 24, statements and definitions, not every proof line. Index of the results: `lanes/main/stage-3/STATE.md`; in words: `lanes/main/stage-3/EXPOSITION.md`.

*Lacks:*

#### Comparison and names

Several coherent measures; two-sided strength.

Comparison: an example in Lean other than a normal measure on all subsets (for ideals only by a source; under 2^κ = κ⁺ the game of length κ⁺ gives a normal measure back, `answers_iff_measure`), δ that is not ample, that is, not an epsilon number (`ample_iff`); whether κ and δ determine the measure for small δ when κ has no normal measure on all its subsets (if it has one, they do not for some δ < κ⁺, `disagree_measure`); a description of all δ for which the maps are elementary: Łoś's theorem holds for all formulas in ∈ and V iff witnesses can be chosen, for almost all arguments, by functions in L_δ[V] (`los_all_iff`); it holds for regular uncountable δ, and then the maps between iterates and between well-founded stages are elementary (`regular_los`, `regular_map`, `regular_pi`); for every κ > 0 an ample δ > κ is given, the same for all V, such that M → M_I is not elementary for any V that is normal for L_δ[V] and any I with an element (`exists_bad`, `cst_not_elem`, `los_fails`) [Lean, audit C1].

Names: one name for all measures above W exists if its rank is below #Ω⁺ · #Ω⁺ and at most #Ω measures share it (`absolute_of_few_sq`), or if one set tells W from the others of its rank, however many (`absolute_of_apart`). It can fail above 2^#Ω (`no_absolute_of_rank`), and also for at most 2^#Ω measures if almost all segments have too many measures of the corresponding rank (`gap_fails`; whether its hypotheses can hold together is not known). Under a hypothesis some rank has no function, so no measure of it has such a name (`exists_rank_no_function`) [Lean, not audited; `lanes/main/agents-2026-12-23/names-absolute/NOTE.md`]. Open: more than #Ω and at most 2^#Ω measures when the segments are not crowded and no single set tells W apart.

#### Calculus

Calculus: a level for order, addition and multiplication; for moving maps and sums together, closed patterns have least copies and every copy lies in a copy of a closed one (`gen_least`, `gen_in`) [Lean, not audited], while occurrence and the list of minimal copies for all such patterns are open (blocked list, entry 21) and no level is defined; one theorem for all calculi of this kind: which lists of functions on κ give recovery at the elements they name, and what such a calculus sees of the measure (blocked list, entry 22; first lemma: for σ ≤ τ the map of σ is pointwise ≤ that of τ, `kmap_shift` [Lean, not audited]).

#### Addition, limits and points inside the iterates

Addition inside the iterates (`sums-inside`, [Lean, audit C2]): order, sums, indecomposable elements and points on the image of κ in M_I, for ample δ and for decomposed patterns (each variable is a sum of indecomposable ones; their order, and which of them are points, is decided). A pattern that occurs and says of no variable that it is a point has the same least copy for all I, of constants below ω^ω and below all points; so this part does not see the iteration (`sum_low`). With them: occurrence by one program for all I, from the number of elements of I; least copies and comparison exactly for the good I; all good I agree, and I agrees with itself iff it is good. The programs are those of `plus`, after a translation of the patterns. For good I the names are finite sums of ω^a and κ_j·ω^a.

Recovery fails whenever there is an increasing map (`sum_recover`), also at the named elements only (`named_recover`), because x ↦ ω·x carries copies; with the facts "x = 1" and "y = x·ω" it holds at the named elements, for good I (`sum_named_agree`). With a set X from L_δ[V] sums can be compared iff words over the indecomposable elements can (`sums_compare`), and iff there is a computable rule for names (`sums_rule`); one program serves, for good I, all sets X of indecomposable limits of indecomposable ordinals whose image contains κ (`x_tests`; for these X comparison holds iff I is good, `x_compare`), for example {ω^α < κ : α a nonzero multiple of ω^k}, k ≥ 1 (`pw_fit`, `mem_pwS`).

Order with limits and points (`coloured-points`, [Lean; the main theorem `coloured_points` read by the main thread, no other audit]): occurrence by one program for all I, from the number of elements of I; least copies and comparison exactly for the good I, that is finite or beginning with ω, with one program; all good I agree, and I agrees with itself iff it is good; names κ_j + ω·a + b (`coloured_points`, `lim_closed`). Recovery of the maps of the index orders fails whenever there is one (`lim_recover`), also with "next element" and "next limit" as facts (`facts_short`). A fixed set can be used iff there is a computable rule for names (`compare_iff_rule`); a set can be harmless without the points and not with them (`points_matter`). The measure is used only through the maps.

#### Membership and moving maps

Membership: with three fixed bounded formulas as facts, occurrence is undecidable in every iterate (`undecidable`); a calculus into which these patterns translate by a program, such that the value 0 or 1 can be read from the order of two points of the least copy, has no program for comparison (`no_compare`); without quantifiers (x ∈ y, x = y, "is a point", "is in V") everything occurs that the obvious rules allow, and x ≠ y has no least copy (`free_iff`, `no_least`); for order with finitely many fixed sets below κ, occurrence is decidable, though not by one program for all worlds, and least copies exist in well-founded iterates (`iter_occ`, `iter_least`), but comparison fails for some set of L_δ[V] (`one_set`) [Lean, audit 32].

A unique least copy for patterns with moving maps is refuted, already with one map (`one_mover`); the minimal copies along ω are a computed finite list (`minCopies_iff`, `minCopies_primrec`), which is the second score of decision 3; which patterns occur depends on the order of the indices (`not_along_nat`), and is decidable along every infinite ordinal (`movers_occ_all`).

### 4. Strong, Woodin, supercompact

*Has:* Admission ideas only.

*Lacks:* Everything.

### 5. I3 and I2

*Has:* About I3 only: the algebra of moving elementary maps of a limit rank with the Laver laws, total F, ranks for all valid patterns (A-R1835–1841); every finite Qi walk certified at actual critical points (A-R1865); membership iterations and their comparison (A-R2331–2335, 2359; their existence is characterized by an equivalence, the laws need well-ordered heights, the comparison of lower parts a well-founded target); support and factorization of movers (A-R2360, 2361).

*Lacks:* Recognition of abstract data; the strength of the critical test; I2; proof use at that strength.

### Track A

*Has:* Under total F, an initial model with composition (A-R1629); transfers between ordered-list idempotents and tables (the maps need no measure; a normal measure is needed between idempotents and cuts of points; A-R1671–1673); under I3, predilator fragments (A-R2349–2351). Under total F the same laws hold for pins (words, compared by their critical points), idempotents of the limit of the tables, ordered-list idempotents and critical names over ℕ, and each of the four embeds in the critical names in exactly one way (`four_common`, `laws_iff`) [Lean]; this is not one construction that produces them (audit 19).

Over all linear orders (`RoadCrossRootMainTrackOrd`): the laws hold iff exactly one natural map leads into the critical names (`ordLaws_iff`), every family over ℕ with the laws has a form over all orders, made of critical names (`hasForm_iff`), and pins, tables and idempotents have one with the support condition of a predilator iff `Limit.Exact` (`four_whole_iff`; the same question as `four_same_iff`) [Lean].

*Lacks:* One construction producing all four families with compatible maps in both directions: a map from the critical names back to one of the other three exists iff the open `Limit.Exact` holds (`four_same_iff`; `back_iff` in `audit-19/scratch`) [Lean]. Pure patterns of resemblance of order 2 do not have these laws with arrows that preserve R₁ (`core_no_laws`, row TRACK A) [Lean]; with other arrows this is open. Ptykes are not covered.

The theorem behind each entry of "Has" as of 23 December 12:15 CST, except stage 2a and the entries on RECOVER: `RoadCrossRootMainStage*`, table in `lanes/main/agents-2026-12-23/stages/NOTE.md`. Later entries name theirs.

The stages organize work. They are not a chain of implications or of consistency strengths.

## Active targets

Claim in `_Inbox/gemini/logic-unity/claims/` before starting. Release the claim when you stop. Targets that are open and wait for a new idea are under "Parked, open".

### 1. RANK — locate the supremum of the ranks
- **Settled 2026-12-21 [Lean]: R ≠ H.** The conjecture R = H of the first version of this entry is refuted. For every supported base a valid stable tape has rank exactly H and lies outside the Mixed language, and H + ε₀ ≤ U ≤ R (`RoadRankADiagonal`: `attained`, `peak_outside`, `stable_room`, `all_room`; no display, measure or rank-existence hypothesis). At the epsilon base it is the sixteen rows of rank H₀ plus the limit row (0,1,2,11,17,18)/3. Note: [`lanes/main/agents-2026-12-21/rank-a/NOTE.md`](lanes/main/agents-2026-12-21/rank-a/NOTE.md).
- **The next constructor [Lean].** One limit row whose parent is the first appended row takes the diagonal of a base change that only appends rows (`TailOp.Sound.diag`); the result again supports the whole Mixed machinery at the base `diagOn F`, with `height F < height (diagOn F) ≤ U` (`beyond`). Limits of copy chains of such changes are again sound (`RoadRankAChain`: `TailOp.Chain.limit_sound`, `second_block`).
- **Needed by** components 4, 6, 8: the upper calibration of Candidate A, which no closure result supplies. It is now clear that no height of a language built from `large` by finitely many diagonals and copy-chain limits is the answer.
- **Test (b), reduced 2026-12-21 [Lean], not decided.** With full displays, write w(n) for the bare display width and bₙ for the starts. A valid tape all of whose rows have length ≤ n has call height below the first point of every (n+1)-point display, with no bound on the number of rows (`RoadRankBNarrow.narrow_calls`), so its rank is below bₙ₊₁. Every witness known so far has rows of length ≤ 6: C, H, the diagonal heights and the `second` diagonal are all below b₇ (`RoadRankBDecide.known_below`). `R = sup bₙ` forces R = U and forces every fixed width to be bounded strictly below R (`calibrated_stable`, `calibrated_not_reaches`); if tapes of some width n ≥ 2 have ranks cofinal in U then R < bₙ₊₂ (`Reaches.refutes`); if no width does, R = U without any display hypothesis (`never_reaches`). Note: [`lanes/main/agents-2026-12-21/rank-b/NOTE.md`](lanes/main/agents-2026-12-21/rank-b/NOTE.md).
- **The forest law, proved 2026-12-21 [Lean]** (`RoadRankCForest`, `RoadRankCSix`, `RoadRankCIterate`; note [`lanes/main/agents-2026-12-21/round2/rank-forest/NOTE.md`](lanes/main/agents-2026-12-21/round2/rank-forest/NOTE.md)). Limit rows after the tail, arranged as any ordered forest x under the first tail row, give a sound tail change (`forest_sound`) whose function is the x.o-th iterate of the diagonal and depends only on the ordinal x.o < ε₀ (`fn_iter`, `fn_congr`). The hierarchy is strict (`rank_strict`; in particular along the finite tower and at `second`). With `iter α` the α-th iterate of the diagonal and Λ the first value of `iter ε₀ ε` above C: for every α < ε₀ the first value of `iter α ε` above C is the rank of a valid stable tape with rows of length ≤ 6, these increase strictly, and Λ ≤ narrowSup 6 ≤ U, where narrowSup n is the supremum of the ranks of valid stable tapes with rows of length ≤ n (`lower`). No display, measure or rank-existence hypothesis.
- **The N/C/T move law, reported 2026-12-21 by Dot [Lean, filed: A-R2398, `DotRankNCT*`]** (`_Inbox/gemini/logic-unity/2026-12-21-1755-…`, `…-1804-…`, `…-1808-…`; `DotRankNCT*`). The conjecture (d) of the forest lane holds: for every `Top` N/C/T term x the literal move after the large tail is a sound tail change with function `iter (t3 x)`, on every supported base. At the epsilon base every α < φ(ω,0) gives a valid stable tape with rows of length ≤ 6 at the first value of `iter α ε` above C; the first value of `iter (φ(ω,0)) ε` above C is attained by one limit row closing a transfer-row copy chain, and so is the next iterate; hence that endpoint is strictly below narrowSup 6.
- **Open.** (W) Is there an n such that valid ranked tapes with rows of length ≤ n have ranks cofinal in U? Yes settles (b) negatively and bounds R by an explicit display start; No for every n gives R = U and leaves `w(n) < R` to prove (that R is then additively principal is `available_principal`). At n = 6 the known interval is now: first value of `iter (φ(ω,0)+1) ε` above C ≤ narrowSup 6 ≤ min(U, b₇). (a′) An upper bound for R, or for narrowSup 6, without displays, or one with a notation. With displays, so under a normal measure or I3 (`full_of_rank`), R ≤ sup bₙ ≤ D, a countable ordinal. No candidate and no invariant found; nothing in the two move laws uses row length.
- **Next deliverable.** An upper bound is where a new idea is needed: an invariant of valid tapes with rows of length ≤ 6 that bounds their rank, or a proof that none below U exists; or (W) by a simulation of narrow tapes inside the cone of a wide one. For lower bounds only a general law, not single steps.
- **Settles.** (W) yes for some n ≥ 2: test (b) negative, R < b₍ₙ₊₂₎; for n = 6 this is R < b₈. (W) no for all n together with `w(n) < R`: the display calibration R = sup bₙ. An upper bound for narrowSup 6 meeting a lower-bound law would be the first exact rank calibration beyond C.
- **Added 21 December evening [Lean, Codex, A-R2398–A-R2403].** The inbox proofs of Dot and of two Claude sessions are filed (A-R2398). The linked move law holds through deletion; at each width n ≥ 6 the linked supremum is fixed by ε and lies in the range of its own iterate, and under linked rank existence ε(R) = R iff R = U (A-R2399, 2400). Width five: L₅ = 1 < ε₀ ≤ narrowSup 5, and either ε₁ ≤ narrowSup 5 or an explicit linear family of stable width-five tapes has an unranked tail (A-R2401–2403). Neither (W) nor an upper bound follows.
- **Not wanted.** Further attained ranks one diagonal at a time; naming an ordinal for each auxiliary stage.

### 2. WITNESSES — does a least chart survive one real completion?
- **Claim to test [conj].** For a valid tape P, a suitable row with nonempty requests, Q the full completion and x a pointwise-minimal chart of P: the chart y obtained by loading x and completing is pointwise-minimal for Q.
- **Needed by** components 2, 3, 6, 12: it is the test between a path-dependent named process and canonical names on a tape. Two closures and an exact rank would still leave it open.
- **Done 2026-12-21 [Lean, Codex main thread, A-R2388–A-R2395; summary `lanes/main/full-i1-2026-12-20/WITNESSES.md`].** The admitted charts over a fixed old chart are exactly the feasible replies of the completed row; over a minimal input the lift is minimal iff its reply is pointwise minimal among them (A-R2388; the Claude lane's `RoadWitnessReduce*` duplicates part of this). Reloading and preselection (A-R2389, 2390). **Replies are not rigid:** h·f and (h·h)·f agree on every old pin and differ on a request, with arbitrarily long chains of replies, on nonminimal inputs (A-R2391), and under `Leveled` also on minimal inputs of a suitable extension of each valid tape that ends in an active row (A-R2427); so "agreement of witnesses on requests", proposed by the Claude lane as a sufficient lemma, is false. A single corrected word list gives minimality on every full-completion history from a supplied minimal input, and finite lists `forwardFailures`, `reverseFailures` locate one-step counterexamples on a fixed tape (A-R2392–2395).
- **Also done.** The one-transition test of the first version of this entry cannot be run by evaluation: chart entries are dyadic levels, no admitted chart with entries ≤ 16 exists for any of 63,300 small completion steps, and Codex's run through exponent 27 was likewise inconclusive [computation].
- **(R) refuted 22 December [Lean, uncommitted work of the Codex main thread, A-R2442–2444; statement and axioms read again in the compiled files on 23 December, definitions not audited].** Under `Leveled` a minimal chart of a completion can project to a chart that is not minimal (`ReverseExample.reverse_false`); a finite list of labels, fixed at the start, recovers every front (`Labels.all_histories`, A-R2445–2446).
- **Open.** (F) On a pointwise-minimal input, is the reply of the original deterministic solver pointwise minimal among the feasible replies? **State [note]:** open. The Codex round of 22 December (A-R2423–2439; A-R2440–2457 uncommitted, not audited; `lanes/main/full-i1-2026-12-20/WITNESSES.md`) proves it for one family of steps and for part of a second, and gives an equivalent comparison for the rest of the second; no counterexample. On the tape `middle` it waits for an open exact value (MIXED-MINIMA).
- **Next deliverable.** (F): a reason why the h·f / (h·h)·f splitting cannot undercut the solver over a minimal chart, or a valid tape with a minimal chart and a strictly smaller feasible reply. Two different feasible replies are not enough.
- **Settles.** (F) proved: unlabelled minima are carried forward by completion; backwards they are not, by the failure of (R). A failure of (F) that the corrected list repairs says which choice the solver must make; the failure of (R) says that a dominated old chart can be indispensable.
- **Earlier lane results on (F)** (`RoadWitnessRigid`; `lanes/main/agents-2026-12-21/round2/witness-rigidity/NOTE.md`, `lanes/main/agents-2026-12-21/mixed-minima/round3/NOTE.md`): a least roof cannot be split by transport (`no_split`, `split_agree`); on `middle` the replies are described by orbits (`reply_iff_orbit`, `middle_replies`). Not settled.

## Queue

### CROSS-ROOT

*Target:* A partial computable map taking a tape P alone, halting whenever P is valid of rank α < H, and returning an accepted name for α. Exact statement: `MainQuestion`, also from plain definitions only (`mainQuestion_iff`).

**Open.** Solved for the tapes of the class `NamedC tabS`, which contains `OrdK` (`names_named`, `names_ordK`). Membership in `OrdK`, `OrdC`, `OrdW`, `OrdA` has a test that halts on every valid tape with a rank (`ordK_test`, `ordC_test`, `ordW_test`, `ordA_test`). One comparison of ranks is never wrong and halts exactly on the pairs `Comparable` (`compare_ranks`), among them all pairs of `OrdW` and of `OrdK`. The ranks of `OrdK`, `OrdC` and `OrdA` are exactly the ordinals below `height εF` (`ordK_ranks`, `ordC_ranks`, `ordA_ranks`), but some valid tapes with such a rank are outside `OrdA` (`sevenT_spec`), and calls lead out of it (`call_out`, `farQ_spec`) [Lean].

**Also open:** a name for every tape of `OrdC` or `OrdA`, which would need blocks for all epsilon numbers below H; the comparison for all their pairs; limit rows over chain bases (`RestK`: compared, not decided); prime limit tapes that reach a transient call and are not described; whether every valid tape has a rank (yes under a normal measure); useful running times. Exact forms: `RoadCrossRootMainOpen`. First reading: `lanes/main/cross-root/START-HERE.md`; in the same folder `EXPOSITION.md` (in words), `README.md` (by question), `STATE.md` (all classes, names and limits), `LOG.md` (by date). Some parts are blocked for Opus 5.6 agents (`lanes/main/BLOCKED-OPUS56.md`); that does not close them.

*Needed by:* 3, 4, 5, 6 (unrestricted notation and comparison)

*Settled by:* the map with its correctness proof, or a reduction showing the comparison is not computable on valid inputs. "Below H" is not all valid tapes (RANK, settled 2026-12-21): the promise is a restriction, and tapes built by diagonals need names of their own

### RECOVER

*Target:* An iff saying which generated actions induce the same pattern observations. Met so far: the action on critical names is the same for every mover (`RealizeQiUniversality.action`, A-R1629; `critical_core`); closed slot maps correspond to maps approximable by words on bounded cuts (A-R2086).

**State 2026-12-21 19:01 CST [Lean]** (`RoadRecoverPattern`, `RoadRecoverRank`; note `lanes/main/agents-2026-12-21/round2/recover/NOTE.md`): with observations taken as unlabelled signed patterns (an order and, for each program code, a graph relation, positive and negative facts both counted) — **on an action's own critical names the invariant is trivial**: any two actions on any two well-orders show the same named patterns, namely the full patterns of the initial model on ℕ (`named_invariant`, `observesNamed_iff`, `initial_observes_iff`), and movers at any two limit ranks agree on all five kinds of observation (`cross_rank`); **on arbitrary points the class is not constant**: it separates g from g·g in the initial model and the initial model from every mover (`separation`, `rank_initial`), is bounded below by the initial model and monotone under application (`observes_app`); literal ordinal labels separate two movers of one rank (`literal_separates`; the exact iff there is A-R1875).

**Added 19:43 CST [Lean]** (`RoadRecoverApply`, `RoadRecoverApplyFactors`; note `lanes/main/claude-2026-12-21/recover/NOTE.md`): for movers a, v of one rank, a·v and v show the same finite patterns on arbitrary points (`app_observes_iff`), so every mover shows exactly the finite patterns of its reduced mover in the decomposition of A-R2361 (`reduced_observes`). One later attempt was paused, nothing proved (`lanes/main/agents-2026-12-23/recover-pair/NOTE.md`, uncommitted).

**Open:** whether two movers not related by left application (two reduced movers; movers of different ranks) show the same finite patterns; an invariant for the full class

*Needed by:* 2, and the "which embeddings" clause of the completion test

*Settled by:* the iff, or two actions with equal observations that it should separate. Not wanted: identifying an individual mover from one finite observation (impossible, A-R1890)

### ONE MEASURE

*Target:*

#### (a) Comparison of levels

Approved by the user on 23 December (decision 6). (a) The comparison of two levels L_δ[U], L_δ'[U'] in its usual form; for ample δ, all sets and iterated ultrapowers with functions in the structure it is proved (`iterated_compare`, audit 30), and the stages in between are levels of the same kind (`stage`, audit 32); uniqueness of the measure for one κ is proved for large δ and well-founded iterates (`measure_unique`, audit 33); δ is ample iff it is an epsilon number (`ample_iff`), and for closed δ this is exactly what the step from sets to numbers needs if it is to hold for all families N (`same_sets_iff`, audit C1).

For a closed δ that is a limit of closed ordinals, a V that is normal for the sets of L_δ[V] is still normal for the sets with numbers (`NormalAt.isMeasure`), so the theorems with numbers apply; the converse can fail: if V is normal for the sets with numbers and some subset of κ in L_δ[V] has no number, then some V′ ⊆ V is normal for the sets with numbers and not for those of L_δ[V′] (`exists_flip`); that there is such a V is only a sketch [hand].

The theorems on iterated ultrapowers with functions in the structure need no epsilon number: for every closed limit δ of closed ordinals (δ = ω^(ω^a), a a limit) a well-founded iterate is again a level of this kind (`ultrapower_level`), at a regular uncountable θ > |δ| it is a level over the club filter (`ultrapower_theta`), and two such iterates are comparable (`compare_theta`); given a normal measure there are such δ above each ordinal that are not epsilon numbers (`exists_not_ample`; `lanes/main/agents-2026-12-23/direct-products/NOTE.md`; the main theorems restated from plain definitions).

The same holds for every closed δ, with closed lengths of the iterates, and for every δ > κ with ω·δ = δ (`level_closed`, `theta_closed`, `ultrapower_level`, `compare_theta` in `RoadCrossRootMainCoitCld…`); so do stages of stages (`stage_add`, `stage_compare`) and the agreement of stages on a club (`agree_club`); if the maps into the two iterates along θ have the same values at all ordinals below δ and δ', which is a hypothesis, the levels and measures agree (`agree`). So ample δ are not needed there; well-founded iterates are a hypothesis throughout [Lean, second reader: `lanes/main/agents-2026-12-23/audit-movers/NOTE.md`; `lanes/main/agents-2026-12-23/closed-delta/NOTE.md`].

**Collapses and two critical points for every limit δ:** each X ⊆ L_δ[V] with witnesses for one fixed finite list of bounded formulas is isomorphic to a level L_d[V'], V' the image of V ∩ X (`limit_condensation`; δ any limit, V any class). If V is a family of subsets of κ and X contains all ordinals ≤ κ, it is the same V (`limit_condensation_same`; the condition ω^δ = δ of `Condensation` is not needed). If V is normal on κ < δ and X has witnesses for all bounded formulas, V' is normal on some κ' ≤ κ, also if κ is not a subset of X; it is the same measure if κ ⊆ X and never if κ' < κ (`limit_condensation_normal`). For κ ≤ κ' of the form ω^(ω^a), a > 0, a limit δ ≥ κ⁺ of L[V] and δ' ≥ κ'⁺ of L[V'], the iteration of L_δ[V] of length (2^|κ'|)⁺ is well-founded at all stages, and at some stage κ goes to κ', the measure is V' on the common sets, and the shorter of the two levels is an initial part of the longer (`limit_two_kappas`) [Lean, plain statements in `RoadCrossRootMainPlainLal`, read by the main thread, not audited; `lanes/main/agents-2026-12-23/low-all/NOTE.md`]. Below κ⁺ of L[V] this fails for cofinally many lengths, already for a normal measure on all subsets of κ (`short_fails`) [Lean, not audited; `lanes/main/agents-2026-12-23/low-delta/NOTE.md`].

**For every limit δ > κ, for example κ + ω**, a well-founded iterate of L_δ[V] along a well-order is a level again (`limit_ultrapower_level`; for δ = κ + ω its length is κ' + ω), the iterate of length θ is a level over the club filter (`limit_ultrapower_theta`), two such iterates are comparable (`limit_compare_theta`), and the measures agree at a club of stages (`limit_agree_club`, all stages well-founded); θ is regular, uncountable and above the lengths. Closed lengths stay closed (`closed_ultrapower_level`). For successors δ there is no ultrapower with functions in L_δ[V] (`succ_no_ultrapower`). Well-foundedness is a hypothesis, proved if V is normal for all sets (`limit_iterates_wf`). Statements from plain definitions: `RoadCrossRootMainPlainAle`; a table of part (a) is in the note [Lean, second reader: `lanes/main/agents-2026-12-23/audit-late/NOTE.md`; `lanes/main/agents-2026-12-23/all-lengths/NOTE.md`]. Missing: a short first level against a long second one; two short levels on κ < κ' that are not stages of the same V at some lengths; agreement of V and V' for a collapse with κ' = κ, κ not a subset of X, d < κ⁺ of L[V']; for which δ < κ⁺ the measure is unique for one κ, when V is normal only at δ (it is not for all δ, `disagree_measure`). From κ⁺ on it is proved: a V that is normal at κ⁺ is normal at all levels, and two of them have the same levels and the same large sets there (`normal_up`, `unique_plus`); below κ⁺ `same_of_gen` says what would be enough. For two different κ: `level_two_kappas`, for large δ. The collapse of a part X of L_δ[V] that contains all ordinals ≤ κ and has witnesses for the true ∃y φ, φ bounded, is a level L_d[V] with the same V (`condensation`, δ ample).

For a cardinal δ > κ Łoś's theorem holds for all formulas iff no nondecreasing unbounded function κ → δ is definable over L_δ[V] with parameters (`card_unif_iff`), so whenever cof δ ≠ cof κ (`card_los`); (`lanes/main/agents-2026-12-23/condensation/NOTE.md`). Whether it fails at some cardinal seems to depend on the universe (in Lean only under the hypotheses named here; the other side is the last sentence of this part): at a cardinal δ > κ it fails exactly if L_{δ+1}[V] has a nondecreasing unbounded function κ → δ (`next_iff`). It fails at δ = ℵ_{α+κ} if L_δ[V] is correct about the cardinals between ℵ_α and δ (`aleph_fails`), so at every ℵ_{α+κ}, α ≥ κ, if every set is in some L_d[V] (`inner_fails`); it holds if no level L_E[V] has such a function, so if δ is regular in L[V] (`reg_los`).

When it fails, M → M_J is not elementary for any J ≠ ∅, but all maps M_{1+a} → M_{1+b} are (`one_step`, M_1 well-founded; `measure_first` for a normal measure on all subsets, if every set is in some L_d[V]). The cofinality of δ does not decide it: below a regular limit cardinal θ > κ there is a δ, the limit of an increasing κ-sequence, where it holds (`sing_los`) [Lean, second reader for the statements: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/card-los/NOTE.md`]. Open: a criterion for cardinals δ that are the δ-th cardinal of L_δ[V]; that V normal on all subsets of κ alone gives no example in some universes is concluded by hand from sources that were read only indirectly; the sentence itself was not found in a text, and it is not in Lean.

The main theorems from `direct-products` and `condensation` and `level_two_kappas` are restated and proved from plain definitions (`RoadCrossRootMainPlainMeas`, `...PlainMore`); they have no other audit.

#### (b) Finite calculus

(b) A finite calculus for the iterates with addition; with membership between arbitrary sets: undecidable for some list of three bounded formulas (`undecidable`), and without quantifiers, constants and operations no information on the structure (`free_iff`). Chosen next step, not forced by these theorems: ordinals with the points κ_i and a fixed list of sets, each given with a computable rule for names; that the sets are computable below ω is necessary (`words_compare`) and not sufficient (audit 32). State: stage 3; `lanes/main/stage-3/EXPOSITION.md`, section 9

*Needed by:* 1, 7, 11

*Settled by:* (a) the theorem for all sets and all lengths; the theorem is there for all limits δ, what is left are the points under "Missing"; (b) which patterns occur, comparison and recovery, with least copies scored by decision 3

## Parked, open

Open questions with a written state. A new round needs a new idea; work that is under way is not stopped.

### CLOSURE — parameter closure of E and signed closure of I
- **Claims.** `S_E = C_E` under `OmegaRegular`. `Covers S S` on I under `Reg`, that is S = K.
- **Needed by** components 3, 6, 9: least copies with lower parameters fixed, and invariance of the core. **Not** the rank calibration: S = K leaves R against D and D against S open, and S < K would leave them meaningful too.
- **Done [Lean].** E: a strict gap forces an unpassed path with a maximal protected limit r* and no active level in [r*, a*) (A-R2375). I: D is the least positive core (A-R2312); at a limit of cuts S = K iff no request escapes; otherwise a last cut a < S with `Covers a S` (A-R2318, 2319, 2376–2382).
- **Settles.** Equality; or on E a realizable demand with smaller parameters and least top ≥ S_E, on I a finite F with no exact copy below S fixing F ∩ S. Refuting one sufficient lemma settles nothing.
- **Parked, both open (decision 1).** Both lines had their last round; a new one needs a new idea. Work of another model that is under way is not stopped. Residuals, each with its falsifier: E in [`E-RESIDUAL.md`](lanes/main/claude-2026-12-22/E-RESIDUAL.md) (`ClosureEStraddle.stageOne_eq_coreLimit_iff_straddle`), I in [`I-SIGNED-RESIDUAL.md`](lanes/main/full-i1-2026-12-20/I-SIGNED-RESIDUAL.md) (`signed_gap_exact`, `signed_gap_tested`).
- **Tried:** I, two rounds (A-R2376–2387, A-R2396–2397). E, the inbox rounds of 21 December and least realizations (`RoadELeast`, `lanes/main/agents-2026-12-22/e-least-copies/NOTE.md`), no decision. Uncommitted, 23 December: A-R2458 and `JointPinsClosure{Horizon*,LimitHorizon}` on E, partial by their own account, not audited.

### MIXED-MINIMA and FINITE PROOF

### MIXED-MINIMA

*Target:* Under `Leveled`, does every recognized Mixed tape have a pointwise-least admitted dyadic chart?

**Open. State [Lean]:** every Mixed tape is `stem ++ U` with U linked; its charts restricted to the first five addresses are admitted charts of the stem (`stem_of_chart`), and under `Leveled` all of these occur (`chart_iff`). The stem has the least chart [0,1,2,4,256], with no hypothesis (`stem_least`, `RoadStem256`), so under `Leveled` any least chart of a legal Mixed tape begins with it (`mixed_fifth`). From address 5 on: every admitted chart of the eight-row gain limit lies at or above `floorChart`, which is the least chart if it is admitted (`gain_floor`, `gain_least_of_admitted`); this waits for exact values that are open in the literature [source: Dougherty II §8]. Parked until a new method for exact critical values appears. The known counterexample for valid tapes is not a Mixed tape at any base [lane, `Parser.lean`].

All steps and names: `lanes/main/agents-2026-12-21/mixed-minima/STATE.md`.

*Needed by:* 3 (the unique-least-copy part of the test, on the benchmark level)

*Settled by:* a proof, or a recognized Mixed tape with two incomparable minimal charts (unlabelled score, decision 3)

### FINITE PROOF

*Target:*

#### The paper proof

**The paper proof over RCA₀ is complete since 23 December, 19:47 CST, grade [hand]** (`lanes/main/agents-2026-12-23/finite-proof-second/PROOF.md`; each step has a verdict by a reader who did not write it; all readers were sessions of one model). It stands in place of a formal one (Astra's recommendation, `lanes/astra/R-finite-proof-scope/REPLY.md`; accepted by the user on 23 December for continuing the work, decision 9; a proof in Lean stays the ideal and is open. The paper proof is complete only after an independent audit of every arrow; done on 23 December, see below). The chain, both blocks at `epsStep 5`: KT(Σ), the WQO of closed terms over 4 constants and 4 ternary symbols under `Four.Emb` ⇒ WQO of legal sources under `Mixed.Cover` ⇒ WQO of recognized tapes under `Parse.covers` ⇒ no infinite descent in the canonical `QiCode` order.

Upper part [Lean, no ordinals] (`RoadFiniteProofUpChain`, `covers_iff_emb`). Lower part [hand, tested]; the sequence maps [Lean through ranks] (`RoadFiniteProofReduce`). Since 23 December the whole chain is also in Lean without ranks of tapes (`RoadFiniteProofAudScope.wo_of_tree_wqo_free`, on top of `GeminiFiniteProof{L1,L2,S2,Wired}`; the laws of notations below ε₀ are still taken from mathlib there, and proved apart by induction on notations in `RoadFiniteProofAudNota`), and the canonical order is a strict linear order (`before_linear`). As a bare statement this Lean theorem says nothing new, because its conclusion is known anyway; what counts is the proof.

**First audit of the paper proof, 23 December** (`lanes/main/agents-2026-12-23/finite-proof-audit/NOTE.md`, section 3): no step is wrong; gaps: (C3) is only tested (the Lean proof does without it), small lemmas of (8b), the identities of notations and linearity (all three closed by Lean), totality of `canonical` (closed by hand). The 108 inductions listed in the project's own theorems are for Π⁰₁ formulas [computation and hand].

**Second reading, the same day** (`lanes/main/agents-2026-12-23/finite-proof-second/`): no step is wrong; the section on totality was incomplete (the printer, and `process`, a nested recursion) and is replaced by a general lemma on recursion with changing arguments [hand]; two induction formulas were rewritten so that they are visibly Π⁰₁. The whole proof is now one text, `PROOF.md`; its section 11 lists what has no second reader: that lemma and its uses, and the text as a transcription of the definitions in the library.

**Third reading, the same day** (`lanes/main/agents-2026-12-23/finite-proof-third/NOTE.md`): every arrow of `PROOF.md` was reconstructed on codes and has a verdict; no step is wrong; the parts without a second reader are right; the definitions in its section 2, the whole parser included, were proved equal to those of the library [Lean, scratch file]; the upper side, from the cited Theorem 3.1 to KT(Σ), is right. Five things that the text used without saying them were added and read by the same reader (`8740e89`). Not checked by anyone here: the proof of the cited Theorem 3.1; the size bounds in `CLOSE.md`, which the chain does not need. All readers were sessions of the same model.

#### Toward a proof in Lean, calibration, limits

**Toward a proof in Lean** (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`): models of RCA₀ with arbitrary, also nonstandard, numbers are defined (`RoadWeakBaseModel`), and in each of them the frame of the chain holds: from L1, L2 and a map from codes to trees as hypotheses, good pairs for trees exclude a descending sequence of codes (`RoadWeakBaseChain.no_descent`) [Lean, audit C2]. The frame is easy; the codes, L1 and L2 inside a model are open and are by far the larger part. Finite sequences and primitive recursion inside a model are proved since 24 December (`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean, not audited]; trees of unbounded depth as codes are not. A published library (`revmat`, on top of `Foundation`) has most of the base, but needs a newer Lean than this project.

**Calibration:** the order has type τ, the least fixed point of ξ ↦ φ(1,0,0,ξ) (`Calibration.qi_type`), and ε₀ ≤ φ(1,0,0,0) < τ (`RoadFiniteProofUpType`). KT(Σ) follows from Kruskal's theorem for ordered trees of branching ≤ 3 with wqo labels, equivalent over RCA₀ to ∀X (WO(X) → WO(ϑ(Ω³·X))) [source read in part: Buriola–Weiermann, arXiv 2511.11196v2, Thm 3.1; hand]. This is more than the lower bound needs; the strength of KT(Σ) is not known here, and no arrow is reversed.

**Licensed:** two relative bounds for the covering principle (components 5, 8).

**Not claimed:** a derivation in RCA₀ (the repository has no object theory; in ω-models every arrow is vacuous), exact strength, tightness, independence, consistency strength. `RoadFiniteProofOrder` does not build; nothing may import it. Notes: `NOTE.md`, `UPPER.md`, `CLOSE.md` in `lanes/main/agents-2026-12-22/finite-proof-comparator/`.

*Needed by:* 5, 8, 10

*Settled by:* the weak-base derivation with coding and comparator total on their domain, or a countermodel separating the principles. Only a further reduction from a named proof system's descending traces licenses an independence claim

## Later, each behind a gate

### ALL ORDERS

*Target:* Does a bare moving rank map prove Critical (↔ Tables, A-R1824)? Known: provable from a membership iteration for each countable well-order (A-R2330); implies total F. The all-level test fails for every mover at a least rank [source: Andretta–Dimonte, Claim 4.2], and that rank's own algebra has no root family over an order containing a copy of ℕ, so over no infinite well-order [Lean, `RootTowerRoots`, `no_roots_of_least`]; neither refutes Critical, which does not depend on the mover

*Gate:* A consumer (a whole-domain realization or an unrestricted critical dilator)

**and** a new structural argument. Do not search for a mover where it fails

### TWO MEASURES

*Target:* A finite supported language common to both orders of a two-step iteration of a coherent pair, with the comparison square commuting on ground parameters and predecessor-name tests

*Gate:* one measure was approved by the user on 23 December, two were not started; a further decision of the user; an agreed specification of coherence and of the allowed comparison maps

### HIGHER ROWS

*Target:* Order-three pairs with both values outside the proved interval; additive base

*Gate:* a moving consumer, or the WALLS3 reopening condition

### NAMES FORGOTTEN

*Target:* What must a named refinement preserve when its names are forgotten? Does the raw pattern alone effectively supply finitely many refinements whose projected copies exhaust its intended copies, with projection compatible with completion? Then the minimal projected least copies are exactly the unlabelled list of minima, and the two scores of decision 3 are linked by a theorem. For one measure without moving maps [Lean, audit C1]: a program finds for every pattern finitely many decomposed patterns whose least copies, restricted, are exactly its minimal copies, in every world (`names_forgotten`); the list is computed from the minimal copies, so it is no independent way to them; that finitely many refinements exhaust **all** copies is false there (`not_exhausted`), so the question has to be asked for the minimal copies only.

**In general** [Lean, audit C1; `lanes/main/agents-2026-12-23/names-forgotten/NOTE.md`]: if a program finds from the raw pattern alone finitely many named patterns whose projected copies are copies, and every raw copy lies above one of them, then the minimal raw copies are the minimal ones among the projected least copies (`minimal_least`), and decidable occurrence and the second score pass from the named to the raw level; least copies, comparison, agreement and recovery do not (`not_first_score`). This theorem is bookkeeping: the second score is equivalent to the existence of such a refinement by a level that passes the test (`front_iff`), so a refinement is a gain only if it is found without the minimal copies.

For one measure `closings` is such a list, along every linear order (`closing_below`), and with it all patterns with order, sums and all maps x·ω^(ω^j) have the second score in every world (`allx_front`)

*Gate:* Answered in general and for one measure, open for Mixed: to be decided before a named success is counted towards Mixed. For Mixed it touches rows 1 and 11 of `lanes/main/BLOCKED-OPUS56.md`, so another model should take that case

### TRACK A

*Target:* One construction with the same arrows and supports on all four families

*Gate:* `Limit.Exact` for the strong form `Same`. In plain words: `lanes/main/track-a/EXPOSITION.md` (every name on it checked by `track-a-page/scratch/Names.lean`; the text read in audit C2, its corrections being applied). State: under total F the same laws are stated and proved for four families over ℕ (pins, table idempotents, ordered-list idempotents, critical names; `RoadCrossRootMainTrack`: `Laws`, `Common`). This is not the charter's list, which has patterns of resemblance and ptykes, and it is not one construction. Pure patterns of order 2 cannot have these laws with arrows that preserve R₁ (`core_no_laws`): if the other laws hold, some name never becomes a mark (`core_some_unreached`). Whether the condition on R₁ is needed is open; it is not if `Limit.Exact` holds.

The other laws can be had with arrows that preserve R₁ and R₂, by an action that moves only the points β+n (`moved_related`, `moved_keeps`), but they say nothing about the names that stay fixed (`split_iff`, `any_ends`) [Lean, audit 25]. An action that moves points related by R₁ exists too (`chained_action`, `chained_keeps`): infinitely many marks below C, pairwise in the relation R₁, can be moved by every increasing map of their numbers without changing R₁ or R₂; the points behind each mark move with it, by a rule on finite diagrams without ordinals (`rule_action`), and the action is the least increasing map with its values on the marks (`slide_least`). All laws hold except that only the marks themselves become marks. It gives no link between words and patterns: the critical names enter only as the index of the marks (`chainOrd`).

Infinitely many marks cannot be pairwise in the relation R₂, since chains in R₂ below C are finite (`two_chain`); an action that moves an R₂-pair exists (`towered_action`): blocks that contain chains of any given finite length in the relation R₂ move along a chain of marks, both points together, and both relations are preserved and reflected; it has a rule on finite diagrams without ordinals, for each length n, with a program (`tower_rule`, `Plan.program`), and is the least increasing map with its values on the marks (`shove_least`); the pieces behind a mark are the patterns without a chain of n+2 points in the relation R₂, and these are exactly the patterns whose least copy lies below the first mark (`low_iff`); a program decides whether the name of a pointed pattern moves and finds its diagram (`locate_iff`; the diagram is cut out without search, the decision uses the library's comparison of names, which searches without a computed bound); over all linear orders the rule gives a family with the critical names as marks (`towerOrd`): all laws hold except that every name becomes a mark, the support condition holds, the law of least relabellings fails (`towerOrd_frame`, `towerOrd_whole`, `towerOrd_least_fails`); patterns and critical names stand side by side in it, so this is no link and no construction [Lean, second reader for the statements: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/tower-orders/NOTE.md`]; as before, only the marks become marks (`tower_laws`) [Lean, audit 31 for the action; second reader for the statements of the rule: `lanes/main/agents-2026-12-23/audit-front/NOTE.md`; `lanes/main/agents-2026-12-23/tower-rule/NOTE.md`].

If a strictly increasing map that keeps R₂ moves the lower point of an R₂-pair, it moves it beyond the upper one, so the upper one moves too (`lower_moves`); if the arrows are least, both move by the same mark (`one_mark`), and without that law this can fail by the choice of the marks (`one_mark_least`). The lower point can stay while the upper one moves: there is an action with all laws except that every name becomes a mark, whose marks are the first ordinals ≥₂ one fixed ordinal that no arrow moves (`rising_action`; "the first" is the definition `rung`) [Lean, audit C1]. If "every name becomes a mark" is replaced by "each arrow is the least increasing map with its values on the names that become marks", the four families and the action `chained` satisfy the same laws (`five_new`) [Lean, audit 29].

This is a common form, not a construction: for the four the new law is empty, every family with well-ordered blocks put behind its names has it (`any_blocks`), and over all linear orders it fails for the patterns (`ord_least_fails`). A map between two families over ℕ extends in exactly one way to all orders, if the target has the support condition of a predilator and every name of the source comes from ℕ (`extend_map`)

### WILKEN-BRIDGE

*Target:* A translation between the native rows and Wilken's arithmetic. Known: agreement through φ(1,0,0,0,0) and for finite arities below SVO under stated hypotheses (A-R2294–2296, 2317, 2323); μ at all epsilon indices is not identified. Its first consumer, HEIGHT, is done without it

*Gate:* lowest priority (user, 23 December): when nothing else is left to formalize. The first step is to name source, target and the operation to be transported

## Pruned

Results stay available. Each row says what would reopen it.

| Pruned | Why | Reopens if |
|---|---|---|
| **Standing user decisions.** The SHELVED block (ZFC rank existence, G35(a,b), G38, weaker rank hypotheses); WALLS3 parked (2026-12-18); `A = C` demoted (2026-12-18, since proved) | user decisions | the user asks, or the stated reopening condition is met (WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`) |
| CONE (`B = O`) | done: `rank_bo`, A-R1800, no large-cardinal premise | never; an inverse decoder from ranks to walks would be a new target with its own consumer |
| HEIGHT (`C = W`), `W = O`, `A = C` | done: A-R1805, 1816, 1819 | never |
| ALGEBRA as posed (between-seed mover on the old iterate) | answered: no global solution for that pair (A-R1589); application exists on an enlargement (A-R1660), in the initial model under total F (A-R1625–1629) and on actual rank maps (A-R1841) | never as posed; what survives is RECOVER and WITNESSES |
| REALIZE (one process) | met under total F with a measure (A-R1626, 1627) | a unique process for a bare tape is wanted (that is WITNESSES) |
| DESCENT on the BO cone | done: A-R1807–1811, 1922, 1923 | never; across roots it is CROSS-ROOT |
| MEASURE, DOUBLETREE, COMPILER, COITERATE, PA-USE, WEAKBASE | at their stopping points (A-R1588, 1587, 1564, 1521, 1493, 1494). A-R1493 is about an axiom rule for all lists of literals true at all values, more than PA, and not formalized over PRA; A-R1494 is about families of functions closed under computation, not the formal system RCA₀; A-R1564 holds below φ(2,0) | a named consumer needs more; for MEASURE and COITERATE this is ONE MEASURE |
| A universal single least unlabelled chart | refuted under total F [Lean, `Counter.no_least`] | never; the finite minimal front is reported beside it, as the second score (decision 3), and does not replace it; named decks keep their own leastness theorem |
| Every mover is iterable; an iterable copy of every mover | false at a least rank [source] | never |
| Strict comparison of all Qi tapes inside R₂ | excluded: valid stable tapes need values ≥ B·ω (A-R1418) and B = C | never |
| "Mixed covers the valid tapes up to rank", and "R = H" | refuted: C + 1 and each Hₙ are attained by valid tapes and by no Mixed tape [lane]; H is attained and H + ε₀ ≤ U [Lean, `RoadRankADiagonal`] | never; see CROSS-ROOT |
| Bare comparisons of C_E, C_I, C; more gain values; native wave tables; isolated landmarks; Hardy and Goodstein milestones; formalizing Carlson or Wilken without a consumer (WILKEN-BRIDGE: see Later); TRIPLES recognition; DIAGONAL | no consumer, as on 17 December | a listed target names the lemma |
