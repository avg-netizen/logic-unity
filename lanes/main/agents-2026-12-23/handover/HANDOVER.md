# Open steps to take over

24 December 2026. For models and people who go on where our agents (Claude, Opus 5.6) have stopped or were stopped.

**Missing, first**
- Nothing here is new. Statements were compared with the Lean files, and the names of the theorems and questions below were looked up in Lean (`scratch/Names.log`, `Names2.log`, `Names3.log`, `Names4.log`).
- Many theorems named here have had no second reader. "By Gemini": statements checked by us, proofs only by Lean.
- In all steps a safeguard stopped one of our agents somewhere (the rows are named in the titles). For rows 24 to 32 the text comes from `BLOCKED-OPUS56.md`, the notes and the Lean statements; nothing was worked out further.
- What a yes or a no gives is a Lean theorem only where one is named; the rest is read off from the statements by hand.

**Words.** Some short names occur in several modules; meant is the one of the module named in the step (full names in the logs). Tape, rank, C (`coreBound`), H (`height εF`), chart, total F: `lanes/main/OPEN-TARGETS.md`, top. *Block*: a part of a tape with an ordinal e = ω^e, `Block B e`. "i names x": `denotesE epsStep i x`. `Open.Names K`, here `Names K`: one program takes a tape in K, halts on every valid one with a rank below H, and returns a name of the rank. Lean files: `lean/LogicUnity/CrossRepo/`. N:x is `lanes/main/agents-2026-12-23/x/NOTE.md`.

Order: by what an answer would bring to the programme, as we see it.

## 1. A table of blocks from φ(ω,φ(ω,0)) to C (CROSS-ROOT, row 25)

**Statement, for `NamesC`.** `∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a, phiOmTop ≤ ε_ a → ε_ a < coreBound → ∃ n, Block (B n) (ε_ a)`, where `phiOmTop` = φ(ω,φ(ω,0)). `AtomsOk`: for every k there are e, n with `Block (B k) (ε_ e)` and `Reaches (family epsStep n) (stem ++ Product.advance (B k))`.

**Better, for `OrdE` as well** (`jump-on-names/TABLE-CONDITION.md`; that it is enough is proved [Lean, `RoadCrossRootJump.ordE_of_startTab`, `start_of_feed`]; once `NamesC` is known by any route, it is enough that such blocks exist in the gap, without a table: `ordE_of_gap`). A computable B such that for every k there are e, n with
1. `Block (B k) (ε_ e)`, and
2. `Reaches (family epsStep n) (stem ++ (B k ++ feed2 (slot (B k))))`, where `feed2 p = [stub p, back p (p+1)]`; only the last row differs from `AtomsOk`;

and for every ε_c in the gap some B k has a rank ε_e with e ≤ c < e + ε_e. So not every epsilon number is needed. The finished tables need not meet 2; blocks that do can be exported as a table of their own.

**Proved** (Gemini, `GeminiCrossRootEpsTransfinite`, checked N:integrate-gemini-4). The first table up to φ(ω,φ(ω,0)) (`phiOmTopTab_spec`), joined with the one from C to H (`epsTab_spec`) in `names_tabTrans`; `phiOmTop_lt_core`. Blocks exist for every epsilon number from C to H (`GeminiCrossRootEpsBlocks.blocksAbove`). Not checked: condition 2 for these known parts.

**Start.** The index rules `emitOm_spec` and `emitK_spec` there. Blocks with condition 2 occur, by D's note, in `seq_atom_seg_place` and `seq_feed_seg_place` at k = 0 (step `hW1`). Next goals named in Gemini's memo: φ(ω+1,0) and Γ₀.

**Yes.** `NamesC` (`namesC_of_phiOmTop_gap`), so names for A, B and C (`namesA_iff_namesC`, `namesB_iff_namesC`); also `NextP` and names for `OrdJ` (`ordJ_of_table_top`). With the better table also `JumpP`, so names for `OrdE` [Lean] (`ordE_iff : Names OrdE ↔ NamesC ∧ JumpP`). Not the main question. **No.** Only this way is closed; that `NamesC` gives the table is not proved.

## 2. The step at limit tapes (CROSS-ROOT, row 32; copied)

**Statement.** `LimitStep at'` for one computable `at'`: one program that, for every valid limit tape P of rank x < H, turns a name of the rank of its entry number `at' P` into a name of x.

**Proved.** `mainQuestion_iff_limitStep`: for every computable `at'`, `MainQuestion ↔ LimitStep at'`. `entries_form`: the entries of a limit tape are U ++ copies b D (2^(m+1)); only the number of copies changes. `no_program`: an abstract system with rules of this kind and ranks at most ω·2 has no such program, so the rules alone are not enough.

**Computation only,** on 5,724 tapes: "the rank of V does not fix the rank of V D, nor do the ranks of all beginnings of V; on limit tapes with at most 8 rows the ranks with 1 and 2 copies of D fixed the rank of the limit (49 lists, no failure; a weak test)."

**Start.** `RoadCrossRootCallsOnlyTapes`, `RoadCrossRootCallsOnly`; N:one-copy, N:names-orde, N:stand-ins.

**Yes.** `MainQuestion`: all of target 5. **No.** By the equivalence, `MainQuestion` is false.

## 3. A stand-in in class C for every tape (CROSS-ROOT, row 1)

**Statement.** `Finds (fun _ => True) OrdC`: one program finds, for every valid tape of rank below H, a tape of class C with the same rank. **Done:** a class `OrdG` with idle and squaring rows, with a test, and a program that finds a tape of `OrdE` with the same rank for each of its tapes (`ordG_test`, `finds_ordG`, `RoadCrossRootTailFinds`; N:idle-rows). These rows are only a small part of `Finds` for all tapes: with 8 rows about a third of a sample of 300 linked tapes lies outside *(computation)*. The rest is on offer.

**Proved.** `mainQuestion_iff : MainQuestion ↔ NamesC ∧ Finds (fun _ => True) OrdC`. A class gets names from another one with `Finds.names`; the condition on an operation is `OpOk` (`RoadCrossRootNamesMore`). `OrdE`, a class with a proved test (`ordE_test`), does not contain every valid tape (`outT_spec`). Laws for a row that changes nothing: `Idle.row`, `Idle.grp`, `Idle.lap`; for a row that squares: `Mult.row`, `Mult.grp`. With them 16 and 7 tapes outside `OrdE` have the rank of a tape in it (`StandIns.same_rank`, `same_rank_square`).

**Computation only.** Of 336 linked tapes with 7 rows 42 are outside `OrdE`; 23 are the ones above, 19 are open. 18 of the 19 have a row (3,4,5,6,7)/2. Smallest: S(0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,4,5,6,7)/2 (0,1,2,5,7,8)/3, S the stem, /k the stride.

**Start.** N:stand-ins, N:idle-rows; `RoadCrossRootStandInsIdle`, `…Square`, `RoadCrossRootOrdETestComp`.

**Yes.** With step 1, `MainQuestion`. A part of it gives names for a larger class, not more. **No** (no program): `MainQuestion` is false.

## 4. Do rows of length 5 suffice? (RANK (W), rows 3, 31; copied)

**Statement.** `RoadRankB.Reaches 5`, the smallest open case. First: D₂ = P(4,5,6,7)/1(4,5,6,7,8)/2 has a rank. Here S = (0,1,2)(0,1,2,3)(0,1,2,3,4), P = D₁ = S(2,3,4,5)/1(2,3,4,5,6)/2, and D_k is S followed, for j = 1, …, k, by (2j,…,2j+3)/1(2j,…,2j+4)/2.

**Proved.** P has a rank (`above_ranked`), at least s·ω, and s·ω+ω ≤ `narrowSup 5` (`above_large`, `five_double`; s = `nativeStartSup`). `reaches_iff_stableSup_le_allNarrowSup` (Gemini): the exact form of the question.

**Computation only.** "The call of the row of P for every number m of aims, tested by program on 20,791 calls, not proved." On the other side: of 1394 valid stable tapes of width exactly 6 with at most 5 rows, 23 do not lead to width 5 within the tests; 3 of them are reached from P. The other 20 have no bound by width 5 here; none is shown to need width 6.

**Start.** `RoadRankThreeLeft`, `RoadRankThreeLeftDouble`, N:three-left; `second-floor/NOTE.md`, `second-floor/scratch/stage.py`. The 20 tapes: N:wide-side, section 3; `wide-side/scratch/hard.batch` has the questions for the tape tool, not yet asked.

**Yes** for `Reaches 5`: target 1 is settled. "If all D_k have ranks and these go up to U, width 5 suffices"; D₂ alone does not settle it. **No** for `Reaches 5`: every n ≥ 6 stays open.

## 5. The next wall after ε₀·ω^ω (CLOSURE on E, rows 5, 26; copied)

**Statement.** Is ε₀·ω^ω+ε₀·ω+ω guarded, and which is the first p ≥ ε₀·ω^ω with `Wall p`? In full: do walls come arbitrarily close to S_E = `(iterCore hreg 1).1`?

**Proved.** `stageOne_eq_coreLimit_of_cofinal_walls`: if they do, S_E = C_E. By Gemini (`GeminiClosureEWallTower`), for every finite k: the first wall from ε₀·ω^(k+2) on is ε₀·ω^(k+2)+ε₀·ω+3+k (`wall_WT`, `not_wall_LT_lt_WT`), and after it the walls repeat as from 0 (`wall_DT_mul_add_iff`). From ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is no wall (`not_wall_LOmTower_lt_add_omega`).

**Computation only.** Nothing.

**Start.** `GeminiClosureEWallTower`, last section; `RoadClosureETwoPins` (definition of `Wall`), `RoadClosureEWalls` (`wall_succ`, `gap_stuck`).

**Yes** (walls come arbitrarily close): target 4 is settled, S_E = C_E. The next wall alone is one more step. **No:** nothing about S_E = C_E; the condition is only sufficient. The other way are the three cases in N:check-closure-e, section 4.

## 6. Two points from n = 6 on (RECOVER, row 24; copied)

**Statement.** `∀ n, 6 ≤ n → EqBandAtlas z n ⊆ EqBandAtlas z' n`, for two self-maps z, z' as in `GeminiRecoverTwoPoints`.

**Proved** (Gemini). `two_recover_iff_from_six`: this holds exactly if every finite pattern of two points that z shows is shown by z'. Without a word from one point to the other, and with one word: `two_invariant_of_no_edge`, `two_invariant_singleton`. "True for n ≤ 5"; this rests on `GeminiRecoverUnrelatedMovers`, `…2`.

**Computation only.** Nothing.

**Start.** `GeminiRecoverTwoPoints`, from `EqBandAtlas` on; N:integrate-gemini-3.

**Yes** for all z, z': two points never tell two such maps apart. **No:** a pair z, z' and a pattern of two points that tells them apart. Either way only the case of two points of target 7.

## 7. The seed: five statements (MIXED-MINIMA, rows 11, 30; copied)

**Statement.** Under total F, with G = [0,1,2,4,256,v,w,x,y,z] the values that are least one after another (`Greedy v w x y z`): `∀ i, 5 ≤ i → i < 10 → Step seed G i`. In words: at none of the places 6 to 10 a larger number earlier allows one smaller than in G.

**Proved.** `seed_criterion`: this holds exactly if the seed has a least chart. `RoadMixedSeedCriterion.no_least`: one chart with one number below G is enough for the negative; for place 7 also `no_least_of_smaller`. v ≥ 2^(2^2059) (`gain_six`).

**Computation only.** "The computed failure 4 ↦ 8 ↦ 16 against 4 ↦ 7 ↦ t, t ≥ 22, in the table with 2^22 elements": the principle fails for small numbers; this says nothing yet about 4 and 256.

**Start.** `RoadMixedSeedCriterion`, `RoadMixedLeastSix`, `RoadMixedLeastSeven`; N:seed-criterion.

**No** (one of the five fails): the seed is Mixed, so `MixedLeast` is false and target 6 is settled, under total F [hand]. **Yes:** the first Mixed tape with a least chart; the others stay open.

## 8. Two smaller questions around `OrdE` (CROSS-ROOT, row 1)

**(a) `NamesC → NextP`?** Our agent D is done with it: yes, if each epsilon number in the gap has some block with its ε-jump in the cone (`next_of_exists` [Lean]); whether they have is open. Free to take. `NextP`: a computable g that turns a name of x ≥ ω into a name of the next epsilon number above x. Proved: `ordJ_iff : Names OrdJ ↔ NamesC ∧ NextP`; `next_known`, a program that is never wrong and answers if the last epsilon number up to x is below φ(ω,φ(ω,0)) or at least C (`next_known_top`). A wrong candidate can be found by search; for a right one no search is known [hand]. Yes: `OrdJ` has names exactly if C has. No: C has names and `OrdJ` has none. Start: `RoadCrossRootNamesOrdEJump`, N:jump-on-names.

**(b) `¬ OrdE (stem ++ insV)`?** Proved (`insT_spec`): the tape `stem ++ insU`, 24 rows, is in `Wide.OrdW`, is a limit tape, and its entry number 0 is `stem ++ insV`, valid and of rank below H. Computation only: a search with the steps of the test for `OrdE` ends with no (8 blocks, 489 words, `limit-entries/scratch/Cert.lean`). The draft `limit-entries/scratch/DraftOut.lean` is meant to prove it; four builds were stopped at our limit of 6 GB. **One build with more memory could decide it, or `one_step` split by blocks** (one block alone: about 6 s, 0.5 GB). This is left to others now. Yes: a call can lead out of `OrdE`, so induction along calls does not stay in the class. No: this example is none; nothing more.

## At the end

- **By computation:** 8(b). Partly 4 (ranks of the 20 tapes) and 3 (more tapes of the same rank); there computation gives examples, not the answer.
- **A new idea:** 2, 3 as a whole, 4, 5, 6, 7, and 8(a) unless step 1 is done; 1 may go on step by step as until now, but how to reach C is not known here.
- **Depend on each other:** 1 gives the answer yes to 8(a); 1 and 3 together, or 2 alone, give `MainQuestion`, and `MainQuestion` gives 2, 3 and `NamesC`. The better table of 1 gives names for `OrdE` only once D's condition is proved. 4, 5, 6 and 7 are independent of these and of each other, as far as we know.
