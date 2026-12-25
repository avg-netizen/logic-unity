# integrate-gemini-9: results of Gemini and Dot since 24 December, 23:04 (without RECOVER and WALLS3)

25 December 2026, Claude (Opus 5.6), lane B. Method as in `integrate-gemini-7`: the end theorems and their definitions were compared with the memo and with the target; the proofs were not read, Lean checks them. One reading. The files are filed byte for byte.

## Missing

* **No main target is settled.** Section 1 says for each what changes.
* `GeminiMeasTwoMoversComplete` (row 21, two moving maps with sums): claim still CLAIMED, no memo. Only copied to `drafts/`, not read, not built.
* *Added later on 25 December: verified on the T14 and filed, N:zfc-d-lower, section 6.* **`GeminiTrackAInvPullback` is not verified here and not filed.** The official build stopped it at 6 GB; Lean alone, once with two threads and once with one, was stopped at the limit of 16 GB (16.3 GB). Its statements agree with the memo, but the only run that finished is Gemini's own. Copy in `drafts/`. To do: a run with more memory (the 19 GB of the T14 are shared with lane C), or a smaller table in the file.
* Two filed modules have a finished memo, but their claim files still say CLAIMED: `GeminiCrossRootThirdCallFifteen` and `GeminiCrossRootCovECovADisagree`.
* One step in the refutation of C_N is by hand, not in Lean: that the rules D and W can be done last (N:pattern-order, 6.2(a)).
* The private lemmas and side theorems that no memo names were not compared.
* `_Inbox/chatgpt` is empty; there was nothing to take from it.

## 1. What changes for each main target

| Target | Change |
|---|---|
| Patterns, comparison by rules (rows 33, 35) | **C_N is false for every N ≥ 3.** The rules D, W, R, T⁺ leave a pair undecided, and the two values of this pair are equal. The same holds for all four pairs that were open for N = 3, so e(P) = e(A) in section 8 of N:pattern-order. There is a new sound rule. Open: whether the rules with it are complete; a program that compares values for N ≥ 3; H_N. This refutes a set of rules, not that the order can be computed |
| WITNESSES (F) | the first open case d = 4, n = 32 is settled, for every q, and so is d = 4 with q + n < 2^2059. First open cases now: d = 8, n = 65; d = 16, n = 64; and d = 4, n ≥ 33 only with q + n ≥ 2^2059. (F) stays open |
| CLOSURE on I | part 2 (a last cut, S no positive core), in the case that the point b is a positive core with a pin from the last cut: three possibilities are left, each stated exactly. None is excluded. S = K stays open |
| CROSS-ROOT | four side questions answered: the bound for one call at L = 15; `covE` and `covA` differ on `OrdA`; the ranks with 0, 1, 2 copies do not fix the rank of a limit tape; the rank of the pointer over D₃. With the table `tabU` a term and a name can always be compared. `MainQuestion`, `NamesC`, `NamesA` stay as they were |
| MIXED-MINIMA | named upper bounds for the sixth number v, now under total F only. The way to a negative answer through `Returns` needs a number of at least 2^(2^2059). None of the five questions on the seed is decided |
| One measure (b) | one theorem for any finite list of functions κⁿ → κ in L_δ[V], for patterns in which every point is named by a term (row 22). No programs. Two moving maps: nothing |
| Track A | a general law on where the words that could settle a pair can send a number. (0, 7) and `Limit.Exact` stay open. That more words are excluded for (0, 7) is reported by Gemini, not verified here |
| RANK, CLOSURE on E | nothing |

## 2. Filed as checked

| Row | Module | What is proved | Compared: holds |
|---|---|---|---|
| 33, 35 | `GeminiPatOrdRefuteAllCN` | for every N ≥ 3 a pair (Q_N, B_N) with equal values that D, W, R, T⁺ leave undecided; the sound rule `limit_source_reflection_tower` | as stated |
| 35 | `GeminiPatOrdFourPairs` | none of the four open pairs of order 3 is decided by the rules; relations after a step satisfy the laws, for all N and all sizes | as stated |
| 35 | `GeminiPatOrdPairPA` | the four pairs have equal values, for all rows m ≥ 3 in place of 3, pure or additive; the new rule for ≤₁ | as stated |
| 35 | `GeminiPatOrdHigherLSR` | the rule for higher rows, with a chain condition; a pair for N = 4 | as stated; `…RefuteAllCN` proves all of it again, apart from special cases of the rule |
| 35 | `GeminiPatOrdLimitClosureThreshold` | limits β of ≤ₘ-successors δ of a with δ ≤ᵣ β are ≤ₘ-successors of a exactly for m ≤ r+2; the same if β has a ≤ₘ-successor | as stated |
| 2, 8, 27 | `GeminiWitnessForwardD4ThirtyTwo` | (F) for d = 4, n ≤ 32; no triple for n < 36, for n < 64 if 32 divides q | as stated; the part on (F) under total F |
| 2, 8, 27 | `GeminiWitnessForwardD4Tower2059` | the same for all n with q + n < 2^2059, so for all n if q < 2^2058 | as stated. The module before is still needed for n ≤ 32 and larger q |
| 4 | `DotIClosureCorePredecessor{RelativeBare, ImmediateRoof}` | the first true roof of a row without requests is the point after its last entry | as stated |
| 4 | `DotIClosureCorePredecessor{FiniteFan, FiniteMinimum}` | `exact_finite_gap_roof`: if the gap of the requests is finite and not empty and the step at least 3, a row that has a roof has a least one, the point after the least last reply | as stated |
| 4 | `DotIClosureCorePredecessor{BandRestore, BandBarrier, FiniteOlder, WideRestore, WideBarrier}` | `core_predecessor_wide_barrier`: the three possibilities of section 1 | as stated, for a pin from the last cut to b |
| 4 | `DotIClosureCorePredecessor{PinObstruction, DisplacedRoot}` | `nonpin_core_long_gap`: why a positive core b has no pin to a later point t | as stated |
| 7 | `GeminiCrossRootD3ExactRank` | the pointer over D₃ is the tape `Floor.F`, its rank is ν, the rank of `gainLimit` | as stated, no hypotheses |
| 15 | `GeminiCrossRootThirdCallFifteen` | the bound (L+16)/3 for one call for all L ≥ 14 | as stated |
| 17 | `GeminiCrossRootCmpCTabU` | `cmpC` with `tabU` answers exactly if both tapes have a name, and every tape of `OrdP` has one; silent on `badC` | as stated |
| 18 | `GeminiCrossRootCovECovADisagree` | `covA` yes and `covE` no for a pair in `OrdA` with 7 and 9 rows | as stated, no hypotheses |
| 32 | `GeminiCrossRootOneCopyTriple` | the ranks with 0, 1, 2 copies do not fix the rank of a limit tape; infinitely many such pairs | as stated, no hypotheses |
| 20, 28 | `GeminiTrackAInvBandExclusion` | a word in `Inv i` moves no number to a new place from κᵢ on and below κᵢ₊₁ | as stated, no hypotheses; for any algebra of embeddings over ℕ |
| 22 | `GeminiMeasTermCalculus` | occurrence, least copies, comparison, recovery for patterns in which every point is named by a term; a counterexample without this condition | as stated |
| 11 | `GeminiMixedSeedUpperJ13J14` | v is at most the numbers to which j₍₁₃₎ sends 16 and j₍₁₁₎ sends 4; a chart with ten entries | as stated, under total F |
| 11, 30 | `GeminiMixedReturnsBarrier` | `Returns y 1` exactly for y = 2^(2^k) | as stated, no hypotheses |
| 11, 30 | `GeminiMixedReturns{65536, TwoBarrier, FourFar, FullBandFar}` | for 2 ≤ r < 256 no y with 256 < y < 2^(2^2059) and `Returns y r`; below that bound `Returns y 2` for y = 3, 4, 256 only | as stated, no hypotheses; the last module contains the lower bounds of the others at 256 |
| 11, 30 | `GeminiMixedReturns{ThreeLtTower, FourLtTower, FiveToFifteen, 256Lt16}` | the same lists for r = 3 (4, 256), r = 4 (5, 6, 8, 16, 256) and r = 5 to 15 | as stated, no hypotheses |
| 11, 30 | `GeminiMixedDescentThreshold`, `GeminiMixedPairWordFourMinima` | least places to which a word 4 ↦ 256 can send 8 and 16: 512 and 65536; which words cannot lead to a smaller chart | as stated, no hypotheses |
| 30 | `GeminiMixedTripleCompose`, `GeminiMixedTripleNonMono` | if c ↦ i ↦ e and i ↦ e ↦ t, then c ↦ e ↦ t; a larger middle number can allow a smaller last one | as stated, no hypotheses. The failures found are not at 4, 256 |

**Rules of the patterns, compared.** `Pat` has the laws of patterns (reflexive, transitive, respect), relations as largest row numbers up to N. `StepData` has a ≤ₖ c with k ≥ 1, a ≤ₕ d with h ≥ 2 or d = a, and Y in [a, c) not empty. `stepRel` agrees with 6.1 (1) to (5) of N:pattern-order clause by clause; R is the case d = a, T is T⁺ with fewer relations. `Covered` is P ⊢ Q for one stage, `StrictCovered` and `CoveredBelowTop` are P ⊢ Q⊕•. `patternQ`, `patternB` are coded by the same functions `valQ`, `valB` as `QPat`, `BPat`. The tables of the four pairs in `…PairPA` and `…FourPairs` are the matrices of section 7. The values are `canonicalValue`, by `valueIs` of the library of patterns. For N = 3 the pair (Q₃, B₃) is the second of the four.

## 3. Not filed

| File | Why |
|---|---|
| `GeminiPatOrdLimitThree` | contained in `…LimitThreeAdditive` (filed before) and `…LimitClosureThreshold`. Copy in `not-filed/` |
| `DotWitnessForkRecordFourfold`, `DotWitnessForkRecordEightEvery` | contained in `…BoundaryEvery`; left out already by N:integrate-dot-2, copies there |
| `GeminiTrackAInvPullback`, `GeminiMeasTwoMoversComplete` | see Missing; copies in `drafts/` |

## 4. Where memos say too much

* 0412 (one copy): "extending the earlier (x₀, x₁) refutation of `GeminiCrossRootOneCopy.lean`". That file does not compile (N:integrate-gemini-7). The new file does not use it, and its theorem contains the older claim.
* 0413 (four pairs) says that the pairs may be "strict inequalities that require a new sound rule"; 0415 shows equality.
* 0419 (terms): "unified calculus" is for patterns in which every point is named by a term from the marked points. The memo says so further down.
* 0427, 0438 (Dot): "covers the positive-core branch" is meant with a pin from the last cut; b = a and b without such a pin are left, as the memos say.
* 0702: the heading "raised-family closure" is for d = 4 and q + n < 2^2059 only; the memo says so.
* 1135: "refutation of C_N" is right for the rules D, W, R, T⁺. It says nothing on whether the order of the values can be decided.

## 5. Builds and texts

* `scratch/b-allcn.log`: `GeminiPatOrdRefuteAllCN`, official build, exit 0. `scratch/b-all.log`: the other 42 modules in one official build; 41 compiled, `GeminiTrackAInvPullback` was stopped at 6 GB, so this build ended with exit 1. Of the 41, three were then set aside as contained in others (section 3). **39 modules are filed.** The two logs are not committed (5.5 MB).
* Axioms: every `#print axioms` line of the filed modules shows at most propext, Classical.choice and Quot.sound. `GeminiMeasTermCalculus` prints none itself; its nine end theorems were printed by `scratch/Ax.lean`, the same three. No `sorry`, `native_decide` or new axiom in the files.
* `scratch/big.sh`, `big1.sh`: the two runs of `GeminiTrackAInvPullback`.

* Names: `scratch/clash.py` finds no full name defined twice.
* Memo against file: `scratch/cmpstat.py` looks up each quoted statement in the Lean file. 206 of 241 are there literally; for the other 35, `cmpstat2.py` compares name, hypotheses and conclusion. They agree; they differ only in variables that the file declares once for a section, in open namespaces and in abbreviations. Dot's memos quote no statements; there the theorems were read in the files.
* `texts.py`: 41 texts, keys `po`, `rows3335`, `rd-pat`, `pg`, `ot`, `rm`, `rd`, `cr`, `bl`; every old text occurs exactly once. Not applied.
* End modules for the root files (nothing imports them; no root file was changed): all of section 2 but `DotIClosureCorePredecessor{RelativeBare, ImmediateRoof, FiniteFan, BandRestore, BandBarrier, FiniteOlder, WideRestore, WideBarrier, PinObstruction}`, which later ones import.
