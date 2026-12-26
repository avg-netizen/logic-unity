# integrate-gemini-12: Gemini's last results of 25 December (patterns of order 3, seed of MIXED-MINIMA, RECOVER)

25 December 2026, Claude (Opus 5.6). Method as in `integrate-gemini-11`: the statements were compared with the memos and with the target. The proofs were not read; Lean checks them. One reading.

## Missing

* **No main target is settled, and row 35 stays open.** The rule system with the new rule is *not* shown incomplete, in spite of the names of module and memo file (section 1).
* `GeminiRecoverScalingEmbedFourExact` is not filed: no memo, claim still CLAIMED, last change 17:19. It stops at `ScalingEmbed 7 4`. The theorems its header names for m = 8, for m ≥ 9 and for the tables of n = 10 and 11 are not in the file. It was not built. Copy in `not-filed/`.
* The claim file of `PatOrdLSRIncomplete` still says CLAIMED. Its result line says "settles part of Row 35", which is right.
* Computations of Gemini in the memos (18,819 states, row 35) were not repeated.

## 1. Row 35: the rules with limit source reflection

**Which rules, which N.** N = 3 only. The rules are D, W, R, T, T⁺ (as in `RoadPatOrdNotCN`) and one more, LSR₁. If a ≤₃ c ≤₁ d and a ≤₂ u, LSR₁ inserts a point p₀ directly below a and a point δ directly below u, with p₀ ≤₂ a and p₀ ≤₃ δ (δ below a, if u = a). This is the law `limit_source_reflection_tower` in its lowest case (m = 3, r = 0), with one point δ per step.

**What is proved in Lean** (`GeminiPatOrdLSRIncomplete`):

| Statement | Theorem |
|---|---|
| a more general law: the same for every m ≥ 3, with any finite number of further points bᵢ between a and c, bᵢ ≤₂ c, which get copies near p₀ | `limit_source_reflection_param` |
| the six rules are sound, in every structure with rows 1 to 3, pure or with addition | `derivesLSR_sound` |
| D and W can be done last | `derivesLSR_iff_covered` |
| a pair P\* (7 points), B\* (4 points): the same ordinals are last points of coverings, so the values are equal | `hasPatCoverTop_PStar_iff_BStar` |
| P\* ⊢ B\*, and not P\* ⊢ B\*⊕• | `PStar_derivesLSR_BStar`, `PStar_not_derivesLSR_plus_BStar` |

P\* is B\* with the points that the general law gives for one bᵢ.

**What is not proved: B\* ⊬ P\*.** Since the values are equal, the rules decide the pair exactly if B\* ⊢ P\*. If B\* ⊬ P\*, the six rules are incomplete for N = 3 (`DecidesLSR` and `CN_LSR` are false). Gemini found no derivation among the states up to depth two [computation] and has an invariant with one step missing [hand]. So P\*, B\* is a candidate, no more. (P\* ⊬ B\*⊕• alone says little: it follows from soundness and equal values.)

**Open in row 35:**

1. whether the six rules are complete for N = 3; a proof of B\* ⊬ P\* would answer it with no;
2. if no, whether they are complete with the general law as a rule;
3. the same for N ≥ 4; nothing on it here;
4. so still: a program that compares patterns of order 3.

**Row 33 (cofinality, H_N): the file says nothing on it.** It has no statement on values below a given value. Even incompleteness would not refute H_N: C_N implies H_N, not the reverse.

**Our neighbours.**
* `RoadPatOrdNotCN.not_CN`: the five rules without LSR₁ are incomplete for every N ≥ 3. The new file uses its definitions and does not change it. Its pair Q_N, B_N is a different one.
* `RoadRulesGap.no_generation`: for n ≥ 3 no sound rules generate initial segments of the ordinals. That is a statement on what rules can generate. It holds for the six rules too, and says nothing on whether they decide the order of the values. The two results do not touch.

## 2. The seed of MIXED-MINIMA (rows 11, 30; not CROSS-ROOT)

`GeminiSeedJ11J13Order`: under total F, j₍₁₁₎(4) < j₍₁₃₎(256) < j₍₁₄₎(256) (`named_order_chain`); the finite forms hold in every table with at least 2²⁵⁷ elements in which the values in question exist (`finite_j11_4_lt_j13_256`, `finite_j13_256_lt_j14_256`).

What it gives: an order between named upper bounds. The two best known upper bounds for the sixth number v are j₍₁₃₎(16) and j₍₁₁₎(4) (`greedy_six_bounds`). Which of these is smaller stays open; both lie below j₍₁₃₎(256). None of the five questions on the seed is decided, and no bound for v gets better.

## 3. RECOVER (rows 12, 24)

**Two points, two words.** The general state is that of N:integrate-gemini-11, section 1: settled are the pairs that the critical points γₖ decide. New: this covers w with every word made from w by application alone, without conditions (`two_invariant_pair_pureApp`); and more pairs of the other kinds. **Left** is the same description. Open examples by Gemini's memos: w∘w with the fifth left power of w; two different words made from w by application alone, if they have the same critical point and no γₖ is known to tell them apart.

**Any finite number of points.** New: sets of words in several blocks. Each block consists of words composed from wᵢ, wᵢ·wᵢ, wᵢ·(wᵢ·wᵢ), …; the critical points of a block lie below that of the next wᵢ₊₁. All movers show the same patterns, provided no word of a block sends a point of the pattern up to one that wᵢ₊₁ moves (`multi_invariant_towerMonoid_chain`). All blocks but the last are finite sets. Without this condition the question is open, and w with (w·w)·w on three points as well. The tables for n ≥ 7: nothing new.

## 4. Filed

| Row | Module | Compared with the memo; repeats |
|---|---|---|
| 35 | `GeminiPatOrdLSRIncomplete` | as stated; header corrected; the general law contains `limit_source_reflection` (no further points) |
| 11, 30 | `GeminiSeedJ11J13Order` | as stated; header corrected |
| 12, 24 | `GeminiRecoverPureAppPair` | as stated; contains w with its left powers and w with (w·w)·w (`…KappaShiftCoinc`) |
| 12, 24 | `GeminiRecoverRightCompSep` | as stated; header corrected. Pairs w₁∘b, w₂∘b of equal shift, and (u∘v)∘d with (v∘u)∘d; (b·b)∘b = b∘b although b·b ≠ b |
| 12, 24 | `GeminiRecoverAppCompFullDichotomy` | as stated. Pairs g·a, h∘a, where h is g with further words composed; contains the five kinds of pairs of `…AppCompDominance` that had conditions, now without |
| 12, 24 | `GeminiRecoverZeroBitCoinc` | as stated. Left powers of w against composed copies of w, by the binary digits of the number; contains the cases m = 6, 10, 12, 13, 14 of `…LeftPowCompBounds` |
| 12 | `GeminiRecoverActiveLowerLift` | as stated; header corrected; for finite numbers of points it goes further than `…PassiveLowerLift` in what the lower words may do |

`GeminiRecoverStabCommutator` was filed before (N:integrate-gemini-11). Copies of the memos: `memos/`. The files in the inbox are unchanged (`scratch/sha-inbox.txt`).

## 5. Where headers say too much

Corrected in the filed copies only; no statement or proof was changed.

* PatOrdLSRIncomplete: title "Incompleteness of", "settles the open question", "counterexample pair". Further down the same header says that one half is open. The name of the module was kept, since memo and claim use it.
* SeedJ11J13Order and RightCompSep: names of theorems that are not in the file (one; five, which exist under other names).
* ActiveLowerLift: "unconditionally", without the condition on the pattern.

## 6. Builds and texts

* Seven modules built in the library with `tools/build.sh`, exit 0. No `sorry`, no `native_decide`, no axiom of their own; axioms at most propext, Classical.choice, Quot.sound (`scratch/axioms.txt`).
* Name clashes: none (`scratch/clash.log`; the count there includes the file that was not filed). The modules are in no root file.
* `texts.py`: OPEN-TARGETS, ROADMAP-DETAILS, blocked list (rows 11, 12, 24, 35), N:pattern-order, the brief for row 12; key `modules`: MODULES.md, section 5.12, with the groups of today that were missing there. Beyond the list in the task these were also missing: `RoadPatMatAdd{Chain, Gen, Mono, One, Sup, Two}`, `RoadCompens`, `RoadStrength`, `RoadStrengthGap`, `RoadWallsDef`, `RoadRowCrossing`, `RoadPatOrdNotCN`, `RoadEmptyHypotheses`, `GeminiWallsCrossingGeTwo`, `GeminiTrackAInvPullback`, and Gemini's modules of today. The line on `RoadWalls3*` still said that the converse for n = 3 is open; corrected. Log paragraph: `LOGTEXT`.
