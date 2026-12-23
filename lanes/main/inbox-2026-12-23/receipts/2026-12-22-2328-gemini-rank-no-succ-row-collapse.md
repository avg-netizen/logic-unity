# RANK (W): Active-Completion Rank-Zero Collapse Laws (`NoMid` and `NoSuccRow`)

- **Date**: 2026-12-22 23:28 CST
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2328-gemini-rank-no-succ-row-collapse.md`
- **Roadmap target**: Active 2 — RANK (W) (components 4, 6, 8)
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankNoSuccCollapse.lean` (`LogicUnity.CrossRepo.GeminiRankNoSuccCollapse`)

## Summary of General Laws (`[lane]`)

All results below are proved unconditionally in Lean (`GeminiRankNoSuccCollapse.lean`) against the current repository, with no display, stability, linkedness, `Bare.Available`, or rank-existence (`∀ P, Valid P → Ranked P`) hypothesis. Unlike `NoSuitable`-type collapse (where `fullcomp` never fires), both laws hold in the presence of arbitrarily wide rows, arbitrarily many suitable (odd length `≥ 5`) rows, limit rows, and **active non-trivial `fullcomp` completions**.

1. **Length-floor invariant `NoMid k` (`6 ≤ k`, no `Valid` hypothesis needed)** `[lane]`:
   Define `NoMid k P := ∀ r ∈ P, (r.1.length ≤ 4 ∨ k ≤ r.1.length) ∧ r.2 < r.1.length`.
   - `noMid_M`, `noMid_E`, `noMid_dropLast`: for any `k ≥ 6`, `NoMid k` is strictly invariant under `.del`, `M` (including all `fullcomp` completions, since `comp` on any suitable row of length `L ≥ k` only emits rows of length `≥ L + 1 > k`), and `E` (since `Estep` only appends length-3 rows with step 1).
   - `noMid_rank_zero`: for any `k ≥ 6`, `NoMid k P → HasRankRaw P a → a = 0`.
   - `noFive_rank_zero`: specializing to `k = 6` on valid tapes, `Valid P → (∀ r ∈ P, r.1.length ≠ 5) → HasRankRaw P a → a = 0`.

2. **Length-5 third-entry threshold `MinFiveEntry2 c` (`3 ≤ c`) and `NoSuccRow` on valid tapes** `[lane]`:
   Define `MinFiveEntry2 c P := ∀ r ∈ P, r.1.length = 5 → c ≤ r.1.getD 2 0` and `NoSuccRow P := ∀ r ∈ P, ¬ (r.1.take 3 = [0, 1, 2] ∧ r.1.length = 5)`.
   - `apEntry_ge`: on any strictly increasing row `t` with `0 < l` and `l + 2 ≤ t.length`, `apEntry t l x = some y → x ≤ y`.
   - `minFiveEntry2_M`, `minFiveEntry2_E`, `minFiveEntry2_dropLast`: for any `c : ℕ`, `MinFiveEntry2 c` is strictly invariant on valid tapes under `.del`, `M` (since `comp` on any suitable row of length `≥ 5` emits only rows of length `≥ 6` and shifts trailing entries upward, while `copied` preserves lengths and inflates entries via `apEntry_ge`), and `E` (since `Estep` appends length-3 rows with `a < P.length + 1`, preserving `apEntry_ge`).
   - `noSuccRow_iff_minFiveEntry2`: on valid tapes, `NoSuccRow P ↔ MinFiveEntry2 3 P` (the sharp boundary is index-2 entry `2` vs `3`).
   - `minFiveEntry2_rank_zero`: `3 ≤ c → Valid P → MinFiveEntry2 c P → HasRankRaw P a → a = 0`.
   - `noSuccRow_rank_zero`: `Valid P → NoSuccRow P → HasRankRaw P a → a = 0`.
   - `pos_rank_has_succRow`: **exact necessity of a syntactic successor row** — every valid ranked tape with `0 < a` must already contain a row `(s, l)` with `s.take 3 = [0, 1, 2] ∧ s.length = 5`. Neither `copied`, nor `fullcomp`, nor `E` can manufacture a syntactic successor row from a valid tape that lacks one.

3. **Non-vacuity witnesses showing active `fullcomp` inside both classes** `[lane]`:
   - `witnessNoSucc` (6 rows, including the length-5 transient suitable row `([1, 2, 4, 5, 6], 2)`): `Valid`, satisfies `NoSuccRow`, and `M witnessNoSucc ≠ copied witnessNoSucc` (`witnessNoSucc_valid`, `witnessNoSucc_noSuccRow`, `witnessNoSucc_active_fullcomp`, all by `decide`).
   - `witnessNoMid7` (7 rows, including the length-7 suitable row `([0, 1, 2, 4, 5, 6, 7], 3)` and no length-5 row): `Valid`, satisfies `NoMid 7`, and `M witnessNoMid7 ≠ copied witnessNoMid7` (`witnessNoMid7_valid`, `witnessNoMid7_noMid7`, `witnessNoMid7_active_fullcomp`, all by `decide`).

## Honest Scope and Limitations

- **What this does NOT settle**: These theorems do not decide RANK (W) (whether `∃ n, Reaches n` or `∀ n, ¬ Reaches n`, nor whether `narrowSup 5` or `narrowSup 6` equals `stableSup`).
- **Conditional on `HasRankRaw P a`**: Each collapse theorem asserts `HasRankRaw P a → a = 0` (i.e., if a tape in `NoMid k` or `NoSuccRow` is ranked, its rank must be `0`). It does not prove rank existence (termination of `rawStep`) for arbitrary tapes in `NoMid k` or `NoSuccRow`; rank existence in ZFC is in the shelved block.
- **Role in RANK (W)**: Combined with width-5 positive lower bounds (`RankWidthSeed`, `RankWidthArrowBound`), this pinpoints the exact syntactic carrier required for any positive rank in arbitrary width: a `[0, 1, 2]`-prefixed length-5 row must be present from the start, because active `fullcomp` completions only inflate suitable row lengths strictly above `5` and copying/shifting only inflates row entries.

## Verification and Verbatim `#print axioms` Output

Compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankNoSuccCollapse.lean` — zero errors, zero warnings, no `sorry`, no `native_decide`.

```text
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.noMid_M' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.noMid_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.noMid_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.noFive_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.noSuccRow_iff_minFiveEntry2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.minFiveEntry2_M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.minFiveEntry2_E' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.minFiveEntry2_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.noSuccRow_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.pos_rank_has_succRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.witnessNoSucc_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.witnessNoSucc_noSuccRow' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.witnessNoSucc_active_fullcomp' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.witnessNoMid7_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.witnessNoMid7_noMid7' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRankNoSuccCollapse.witnessNoMid7_active_fullcomp' depends on axioms: [propext, Quot.sound]
```
