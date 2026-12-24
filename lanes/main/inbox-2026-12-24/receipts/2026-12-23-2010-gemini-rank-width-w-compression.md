## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# RANK (W): Depth-Profile Transfer, `lam` Depth Shift, and `PaidSim` Completeness

- **Date**: 2026-12-23
- **Target**: `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active Target 1 — **RANK `(W)`**, fixed row width (components 4, 6, 8)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-2010-gemini-rank-width-w-compression.md`
- **Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthWCompression.lean` (module `LogicUnity.CrossRepo.GeminiRankWidthWCompression`)
- **Status**: **Partial progress (open)**. Full RANK `(W)` (`∃ n, Reaches n` vs. `∀ n, ¬ Reaches n`) is **not** decided here. All results below are new relative to `GeminiRankWidthW`, `BOPathProjectionUniform`, `ClaudeRank2Linked`, `DotRankWidthCompressionPaidSim`, and `DotRankWidthCompressionCriterion`, and compile cleanly with zero `sorry`, zero `native_decide`, and only `[propext, Classical.choice, Quot.sound]`.

---

## Plain-Spoken Scope & Limitations

- **What is NOT proved**: This work does not decide whether fixed row width reaches `stableSup` (`Reaches n` / `StableReaches n`) or whether `linkedTop = linkedSup 6`.
- **Where results are weaker than they may look**:
  1. **`PaidSim` completeness (`rank_le_iff_exists_paidSim`, `paidCompression_iff_linkedTop_eq`, etc.)**: The converse direction is proved via the canonical semantic order relation `rankLeRel P C := ∃ a b, HasRankRaw P a ∧ HasRankRaw C b ∧ a ≤ b`. This proves that `PaidSim` (and even `StrictPaidSim`, with no post-paid `Reaches K D` cleanup) loses zero generality as an abstraction for RANK `(W)`, and removes the `LinkedRanked` hypothesis at the `linkedTop` level. It does **not** construct a syntactic simulation for a concrete `n` — proving `PaidCompression n` still requires either exhibiting a witnessing `PaidSim` or proving `linkedTop = linkedSup n` directly.
  2. **Conditional results**: `profileSup_le_linkedProfileSup` is conditional on linked rank existence at profile `(d + 3, n)`; Section 4 (`allProfileSup_le_bare_width`, `profileSup_lt_stableSup_of_calibrated`, `not_saturated_of_calibrated`) is conditional on `t : Bare.Available`. Everything else in Sections 1–3 is **unconditional in ZFC**.
  3. **Numerical values below $\varepsilon_0$**: No ordinal calculations below $\varepsilon_0$ are asserted; the only small natural numbers appearing are tape-shape thresholds (`d < 2`, `n < 4`, `p ≤ 3`, `6 ≤ n`, `4 * d`, `n + 4 * d`), all proved directly in Lean.

---

## Summary of Graded Results

### 1. Depth-Profile Hierarchy & Unstable-to-Stable Transfer (Unconditional in ZFC)

We define the ancestry-depth and joint `(depth, width)` suprema `depthSup d`, `allDepthSup d`, `profileSup d n`, and `allProfileSup d n` (using `BOPath.Projection.depth` and `Profile P d n`).

| Claim | Grade | Lean Identifier |
|---|---|---|
| Every valid tape satisfies `Profile P (maxDepth P) (maxWidth P)` and `depth P 2 = 2`. | **Lean-checked** | `profile_max`, `depth_two_of_valid` |
| Empty base cases: `allDepthRanks d = ∅` and `depthRanks d = ∅` for `d < 2`; `allProfileRanks d n = ∅` for `d < 2 ∨ n < 4`. | **Lean-checked** | `allDepthRanks_lt_two_empty`, `depthRanks_lt_two_empty`, `allProfileRanks_empty_of_lt` |
| Unconditional exhaustion: `stableSup = ⨆ d, depthSup d`, `allRankSup = ⨆ d, allDepthSup d`, `depthSup d = ⨆ n, profileSup d n`, `narrowSup n = ⨆ d, profileSup d n`, and the unrestricted counterparts. | **Lean-checked** | `stableSup_eq_iSup_depthSup`, `allRankSup_eq_iSup_allDepthSup`, `depthSup_eq_iSup_profileSup`, `narrowSup_eq_iSup_profileSup`, `allDepthSup_eq_iSup_allProfileSup`, `allNarrowSup_eq_iSup_allProfileSup` |
| **Unstable-to-stable profile transfer**: `allProfileSup d n ≤ profileSup (4 * d) (n + 4 * d) + ε₀` (and `≤ narrowSup (n + 4 * d) + ε₀`), with strict bound `a < profileSup (4 * d) (n + 4 * d) + ε₀` for every valid ranked tape of profile `(d, n)`. | **Lean-checked** | `allProfile_lt_profileSup_add_eps`, `allProfileSup_le_profileSup_add_eps`, `allProfileSup_le_narrowSup_add_eps` |
| **Width-independent depth transfer**: `allDepthSup d ≤ depthSup (4 * d) + ε₀`, with strict bound `a < depthSup (4 * d) + ε₀` for every valid ranked tape of depth `≤ d`, regardless of row width. | **Lean-checked** | `allDepth_lt_depthSup_add_eps`, `allDepthSup_le_depthSup_add_eps` |
| Exact characterization `Saturated d n ↔ profileSup d n = stableSup`. | **Lean-checked** | `saturated_iff_profileSup_eq` |
| Gap transfer: `stableSup < allProfileSup d n → Saturated (4 * d) (n + 4 * d)`, `stableSup < allDepthSup d → depthSup (4 * d) = stableSup`, and `(∀ d, depthSup d < stableSup) → allRankSup = stableSup`. | **Lean-checked** | `stableSup_lt_allProfileSup_imp_saturated`, `stableSup_lt_allDepthSup_imp_depthSup_eq`, `allRankSup_eq_stableSup_of_depthSup_lt`, `stableSup_lt_allRankSup_imp_exists_depthSup_eq` |

**Structural takeaway (hand proof / commentary)**: This sharpens the asymmetry between width and ancestry depth on unstable tapes. A single `FirstMExit` from a width-`n` tape can inflate width by `4 * d` (unbounded in `n`, as witnessed by `DotRankWidthCompressionNecessary.necessary_spike`), so `allNarrowSup n` has no direct `FirstMExit` bound in terms of `narrowSup (f n)`. By contrast, `FirstMExit` multiplies ancestry depth by at most `4` independently of width, yielding the unconditional bound `allDepthSup d ≤ depthSup (4 * d) + ε₀`.

### 2. Exact `lam` Depth Shift & Profile Preservation (Unconditional in ZFC)

| Claim | Grade | Lean Identifier |
|---|---|---|
| On the 3-row stem of `lam P`, `depth (lam P) p = p` for `p ≤ 3`. | **Lean-checked** | `depth_lam_stem` |
| **Exact `lam` depth shift**: for every valid `P` and `x ≤ P.length`, `depth (lam P) (x + 3) = depth P x + 3`. | **Lean-checked** | `depth_lam_shift` |
| Profile preservation: `Profile P d n → 6 ≤ n → Profile (lam P) (d + 3) n`. | **Lean-checked** | `lam_depth_bound`, `lam_profile` |
| Conditional linked profile reduction: if linked tapes of profile `(d + 3, n)` (`6 ≤ n`) are ranked, then `profileSup d n ≤ linkedProfileSup (d + 3) n`. | **Lean-checked** | `profileSup_le_linkedProfileSup` |

### 3. Soundness & Completeness of `PaidSim` and Unconditional `PaidCompression` Equivalences

| Claim | Grade | Lean Identifier |
|---|---|---|
| `rankLeRel` is a `StrictPaidSim` (no `Reaches K D` cleanup step needed) and hence a `PaidSim`. | **Lean-checked** | `rankLeRel_strictPaidSim`, `rankLeRel_paidSim` |
| **Exact soundness & completeness of `PaidSim` and `StrictPaidSim`**: for ranked `P, C`, `a ≤ b ↔ ∃ S, PaidSim S ∧ S P C` and `a ≤ b ↔ ∃ S, StrictPaidSim S ∧ S P C`. | **Lean-checked** | `rank_le_iff_exists_paidSim`, `rank_le_iff_exists_strictPaidSim` |
| **Unconditional `PaidCompression` equivalence** (removing `LinkedRanked` from `DotRankWidthCompressionPaidSim` at the `linkedTop` level): `PaidCompression n ↔ linkedTop = linkedSup n`. | **Lean-checked** | `paidCompression_imp_linkedTop_eq`, `tape_lt_linkedTop`, `paidCompression_iff_linkedTop_eq` |
| Unconditional `Compression n` consequence (`6 ≤ n`): `DotRankWidthCompressionCriterion.Compression n → linkedTop = linkedSup n` (without `LinkedRanked`). | **Lean-checked** | `compression_imp_linkedTop_eq` |
| Exact `PaidSim` equivalences for stable, mixed, unrestricted, and profile cofinality: `StablePaidCompression n ↔ StableReaches n`, `StableToAllPaidCompression n ↔ Reaches n`, `AllPaidCompression n ↔ allNarrowSup n = allRankSup`, and `ProfilePaidCompression d n ↔ Saturated d n`. | **Lean-checked** | `stablePaidCompression_iff_stableReaches`, `stableToAllPaidCompression_iff_reaches`, `allPaidCompression_iff_allNarrowSup_eq`, `profilePaidCompression_iff_saturated` |

### 4. Display Calibration Consequences (Conditional on `t : Bare.Available`)

| Claim | Grade | Lean Identifier |
|---|---|---|
| For `2 ≤ n`, `allProfileSup d n ≤ Bare.width t n`. | **Lean-checked** | `allProfileSup_le_bare_width` |
| If `allRankSup = Bare.stage t`, then `profileSup d n < stableSup` and `¬ Saturated d n` for all `d, n`. | **Lean-checked** | `profileSup_lt_stableSup_of_calibrated`, `not_saturated_of_calibrated` |

---

## Verification & Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthWCompression.lean
```

Exit status: `0` (0 errors, 0 warnings). Verbatim stdout:
```text
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.depthSup_eq_iSup_profileSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.narrowSup_eq_iSup_profileSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableSup_eq_iSup_depthSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allRankSup_eq_iSup_allDepthSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allDepthRanks_lt_two_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allProfile_lt_profileSup_add_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allProfileSup_le_profileSup_add_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allDepth_lt_depthSup_add_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allDepthSup_le_depthSup_add_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.saturated_iff_profileSup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableSup_lt_allProfileSup_imp_saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableSup_lt_allDepthSup_imp_depthSup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allRankSup_eq_stableSup_of_depthSup_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.depth_lam_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.lam_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.profileSup_le_linkedProfileSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.rankLeRel_strictPaidSim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.rank_le_iff_exists_paidSim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.rank_le_iff_exists_strictPaidSim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.paidCompression_iff_linkedTop_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.compression_imp_linkedTop_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.stablePaidCompression_iff_stableReaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableToAllPaidCompression_iff_reaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.allPaidCompression_iff_allNarrowSup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.profilePaidCompression_iff_saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWCompression.not_saturated_of_calibrated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
