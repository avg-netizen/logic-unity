# RANK (W): Width-Suprema Hierarchy, Unconditional `linkedTop` Closure, Stabilization Equivalences, and Display Calibration Refinement

- **Date:** 2026-12-23 (15:18 CST)
- **Target:** `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active Target 1 — **RANK `(W)`, fixed row width** (components 4, 6, 8)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1518-gemini-rank-width-w.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthW.lean` (`LogicUnity.CrossRepo.GeminiRankWidthW`)
- **Disposition:** **Partial / structural progress — full `(W)` remains OPEN.**

## Plain-Language Scope & Honest Limitations

This note and its companion Lean module do **not** decide RANK `(W)` (`∃ n, RoadRankB.Reaches n` vs. `∀ n, ¬ RoadRankB.Reaches n`) for widths `n ≥ 5`. Specifically:
- We do **not** prove or refute `Reaches n` or `StableReaches n` for any `n ≥ 5` (widths `≤ 5` are already handled in the repo by `RankWidthFive.lean` and `RoadRankBDecide.lean`).
- We do **not** prove `LinkedRankedAt n` (`n ≥ 6`), `LinkedRanked`, or construct an inhabitant of `Bare.Available`.
- All theorems in **Sections 1–4** below are **unconditional in ZFC** (no `LinkedRanked`, no `Bare.Available`, no large-cardinal hypothesis). Theorems in **Section 2** (`width_collapse_of_linkedRankedAt`), **Section 3** (`linkedTop_eq_stableSup_of_linkedRanked`), and **Section 5** (`allNarrowSup_le_bare_width`, `allNarrowSup_le_bare_start`, `calibrated_iff_bare_width_lt_stableSup`, `not_calibrated_iff_exists_stableSup_le_bare_width`) are explicitly **conditional** on the hypothesis named in their type signatures.

What this work *does* settle (all **Lean-checked**) is:
1. Unconditional exhaustion of `stableSup`, `allRankSup`, and `linkedTop` by their finite-width suprema, and the unconditional 6-level width chain at every `n ≥ 6`.
2. Unconditional ZFC closure of the global linked supremum `linkedTop := ⨆ n, linkedSup n` (fixed point of `ε_`, membership in `Set.range (hierarchy linkedTop)`, closure under `nextOf (hierarchy α) z`, and additive principality) — removing any dependence on `LinkedRanked` for closure of the linked tier itself.
3. Exact unconditional equivalences and stabilization dichotomies for `(W)` and `StableReaches`, including a strict strengthening of `RoadRankB.never_reaches`: `∀ n, narrowSup n < stableSup` already forces `allRankSup = stableSup` (no assumption on unstable tapes needed).
4. A clean simplification of `ClaudeRank2Sum.calibrated_iff_stable`: for any `t : Bare.Available`, `allRankSup = Bare.stage t ↔ ∀ k, Bare.width t k < stableSup` (eliminating the redundant `allRankSup = stableSup` conjunct).

---

## Graded Claims & Verified Theorems

Every numbered item below is **Lean-checked** in `LogicUnity.CrossRepo.GeminiRankWidthW` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthW.lean`).

### 1. Definitions, Monotonicity, and Unconditional Exhaustion (ZFC)

We introduce the unrestricted width supremum `allNarrowSup n := sSup (allNarrowRanks n)` (valid tapes of width `≤ n`, without assuming `Stable`), the stable counterpart `StableReaches n` of `RoadRankB.Reaches n`, and `linkedTop := ⨆ n : ℕ, linkedSup n`.

- **[Lean-checked]** `narrowSup_mono`, `allNarrowSup_mono`, `linkedSup_mono`, `isoSup_mono`, `blockSup_mono`: all five width-bounded suprema are monotone in `n : ℕ`.
- **[Lean-checked]** `stableSup_eq_iSup_narrowSup : stableSup = ⨆ n : ℕ, narrowSup n`.
- **[Lean-checked]** `allRankSup_eq_iSup_allNarrowSup : allRankSup = ⨆ n : ℕ, allNarrowSup n`.
- **[Lean-checked]** `linkedTop_eq_sSup_linkedRanks : linkedTop = sSup linkedRanks`.

### 2. Unconditional 6-Level Width Chain & Conditional Collapse

- **[Lean-checked, unconditional ZFC]** `blockSup_le_linkedSup (n : ℕ) : blockSup n ≤ linkedSup n`.
- **[Lean-checked, unconditional ZFC]** `width_chain (h : 6 ≤ n)`:
  ```lean
  blockSup n ≤ linkedSup n ∧
  linkedSup n ≤ isoSup n ∧
  isoSup n ≤ narrowSup n ∧
  narrowSup n ≤ allNarrowSup n ∧
  allNarrowSup n ≤ allRankSup
  ```
- **[Lean-checked, conditional on `LinkedRankedAt n`]** `width_collapse_of_linkedRankedAt (h : 6 ≤ n) (r : LinkedRankedAt n) : linkedSup n = isoSup n ∧ isoSup n = narrowSup n`.
  - *Note on strength:* This simply sandwiches `isoSup n` between `linkedSup n` and `narrowSup n` using `RankLinked.narrow_eq`; the hard work remains proving `LinkedRankedAt n` (or refuting it).

### 3. Unconditional ZFC Closure of `linkedTop`

Because `RankLinked.epsilon_fixed`, `RankLinked.linked_iter`, and `RankLinked.linked_iter_closed` hold unconditionally at every width `n ≥ 6`, taking the countable supremum `linkedTop = ⨆ n, linkedSup (n + 6)` lifts all of these closure properties unconditionally to `linkedTop` (with `linkedTop ≤ isoTop ≤ stableSup`):

- **[Lean-checked, unconditional ZFC]** `epsilon_fixed_linkedTop : ε_ linkedTop = linkedTop`.
- **[Lean-checked, unconditional ZFC]** `linkedTop_iter : linkedTop ∈ Set.range (RankLinked.hierarchy linkedTop)`.
- **[Lean-checked, unconditional ZFC]** `linkedTop_iter_closed (l : α < linkedTop) (a : z < linkedTop) : nextOf (RankLinked.hierarchy α) z < linkedTop`.
- **[Lean-checked, unconditional ZFC]** `linkedTop_principal : IsPrincipal (· + ·) linkedTop`.
- **[Lean-checked, conditional on `LinkedRanked`]** `linkedTop_eq_stableSup_of_linkedRanked (H : LinkedRanked) : linkedTop = stableSup`.

### 4. Exact Equivalences and Stabilization Dichotomies for `(W)` (Unconditional ZFC)

- **[Lean-checked]** `reaches_iff_stableSup_le_allNarrowSup : Reaches n ↔ stableSup ≤ allNarrowSup n`.
- **[Lean-checked]** `stableReaches_iff_narrowSup_eq : StableReaches n ↔ narrowSup n = stableSup`.
- **[Lean-checked]** `stableReaches_iff_eventually_const : StableReaches n ↔ ∀ m, n ≤ m → narrowSup m = narrowSup n`.
- **[Lean-checked]** `exists_stableReaches_iff_stabilizes : (∃ n, StableReaches n) ↔ ∃ n, ∀ m, n ≤ m → narrowSup m = narrowSup n`.
- **[Lean-checked]** `not_exists_stableReaches_iff_cofinal_growth : (∀ n, ¬ StableReaches n) ↔ ∀ n, ∃ m, n < m ∧ narrowSup n < narrowSup m`.
- **[Lean-checked]** `allNarrowSup_eq_allRankSup_iff_eventually_const : allNarrowSup n = allRankSup ↔ ∀ m, n ≤ m → allNarrowSup m = allNarrowSup n`.
- **[Lean-checked]** `stableSup_lt_allRankSup_imp_exists_stableReaches : stableSup < allRankSup → ∃ k, StableReaches (5 * k + 2)` (via `BOPath.Projection.bounded_if_gap`).
- **[Lean-checked]** `allRankSup_eq_stableSup_of_narrowSup_lt : (∀ n, narrowSup n < stableSup) → allRankSup = stableSup`.
  - *Significance:* Strictly strengthens `RoadRankB.never_reaches : (∀ n, ¬ Reaches n) → allRankSup = stableSup`. To collapse `allRankSup = stableSup`, it suffices that the *stable* width suprema `narrowSup n` never reach `stableSup`, without bounding unstable tapes of width `n`.
- **[Lean-checked]** `reaches_iff_allNarrowSup_eq_of_eq : allRankSup = stableSup → (Reaches n ↔ allNarrowSup n = allRankSup)`.

### 5. Display Calibration Refinement (Conditional on `t : Bare.Available`)

- **[Lean-checked, conditional on `Bare.Available`]** `allNarrowSup_le_bare_width (t : Bare.Available) (hn : 2 ≤ n) : allNarrowSup n ≤ Bare.width t n`.
- **[Lean-checked, conditional on `Bare.Available`]** `allNarrowSup_le_bare_start (t : Bare.Available) (hn : 2 ≤ n) : allNarrowSup n ≤ Bare.start t (n + 1)`.
- **[Lean-checked, unconditional ZFC]** `allNarrowRanks_lt_four_empty (hn : n < 4) : allNarrowRanks n = ∅` (since every valid tape begins with `base`, which contains `([0, 1, 2, 3], 1)` of length 4).
- **[Lean-checked, conditional on `Bare.Available`]** `calibrated_iff_bare_width_lt_stableSup (t : Bare.Available) : allRankSup = Bare.stage t ↔ ∀ k, Bare.width t k < stableSup`.
  - *Significance:* Removes the redundant `allRankSup = stableSup` conjunct from `ClaudeRank2Sum.calibrated_iff_stable`: if `∀ k, Bare.width t k < stableSup`, then `∀ k, ¬ Reaches k` follows automatically (using `Reaches.width` for `k ≥ 2` and `allNarrowRanks_lt_four_empty` + `0 < stableSup` for `k < 2`), which gives `allRankSup = stableSup` via `RoadRankB.never_reaches`.
- **[Lean-checked, conditional on `Bare.Available`]** `not_calibrated_iff_exists_stableSup_le_bare_width (t : Bare.Available) : allRankSup < Bare.stage t ↔ ∃ k, stableSup ≤ Bare.width t k`.

---

## Remaining Open Core for RANK `(W)`

- **[Conjecture / Open]** Deciding whether `∃ n, narrowSup n = stableSup` (equivalently `∃ n, StableReaches n`, i.e., `narrowSup` eventually stabilizes) or `∀ n, ∃ m > n, narrowSup n < narrowSup m` (strictly cofinal growth in width).
  - By `allRankSup_eq_stableSup_of_narrowSup_lt`, proving cofinal growth of `narrowSup` immediately settles `allRankSup = stableSup`, and reduces `(W)` to whether any `allNarrowSup n` equals `allRankSup`.
  - Conversely, proving `∃ n, Reaches n` (for instance via a fixed-width compression/encoding of arbitrary-width tapes into width `n`, or proving `narrowSup n = stableSup` for some `n ≥ 6`) would refute calibration (`allRankSup < Bare.stage t` for every `t : Bare.Available`, via `RoadRankB.Reaches.refutes`).

---

## Verification & `#print axioms` Output

Build command executed via Desktop Commander:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthW.lean; echo "EXIT=$?"
```

Verbatim output (zero errors, zero warnings, `EXIT=0`, standard axioms only):
```text
'LogicUnity.CrossRepo.GeminiRankWidthW.stableSup_eq_iSup_narrowSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.allRankSup_eq_iSup_allNarrowSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_eq_sSup_linkedRanks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.width_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.width_collapse_of_linkedRankedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.epsilon_fixed_linkedTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_iter_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_eq_stableSup_of_linkedRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.reaches_iff_stableSup_le_allNarrowSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.stableReaches_iff_narrowSup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.stableReaches_iff_eventually_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.not_exists_stableReaches_iff_cofinal_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.allRankSup_eq_stableSup_of_narrowSup_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.stableSup_lt_allRankSup_imp_exists_stableReaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.calibrated_iff_bare_width_lt_stableSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthW.not_calibrated_iff_exists_stableSup_le_bare_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
```
