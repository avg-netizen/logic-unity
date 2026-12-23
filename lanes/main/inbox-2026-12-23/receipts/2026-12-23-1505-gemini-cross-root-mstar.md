# CROSS-ROOT: Exact Rank of `mstar = omegaPointer mrows` and `base ++ copies 3 mrows k`

- **Date**: 2026-12-23
- **Target**: Item #7 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`CROSS-ROOT`: exact rank of `mstar = omegaPointer mrows` over the stable non-isolated body `mrows` in `RoadCrossRootIncOmega.lean`, and exact rank formula for `base ++ RawTransientClosure.copies 3 mrows k` for all `k : ℕ`).
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1505-gemini-cross-root-mstar.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootMstar.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootMstar`)
- **Build command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootMstar.lean` (exit code 0, zero warnings, zero errors)

## Summary of Results

All claims below are **Lean-checked** against the repository as it stands, with zero `sorry`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **General `GoodBase` recursion (`copiesAt_rankNoDel`) — [Lean-checked]**:
   For any prefix `U : Pat` satisfying `GoodBase U b` (`U.length = b + 2`, `NoComp U`, and `AnchorChain U b`) and `RankNoDel U α`, appending `k` shifted copies of `mrows` anchored at `b` (`copiesAt b k`) gives exact rank `α + 3 * (2 ^ k - 1)` with no deletion anywhere in its cone:
   ```lean
   theorem copiesAt_rankNoDel : ∀ (k : ℕ) {U : Pat} {b : ℕ} {α : O},
       GoodBase U b → RankNoDel U α →
       RankNoDel (U ++ copiesAt b k) (α + ((3 * (2 ^ k - 1) : ℕ) : O))
   ```

2. **Exact rank of `k` copies of `mrows` (`mrows_copies_rank`) — [Lean-checked]**:
   Specializing to `U = base`, `b = 0`, `α = 0` yields for every `k : ℕ`:
   ```lean
   theorem mrows_copies_rank (k : ℕ) :
       HasRankRaw (base ++ RawTransientClosure.copies 3 mrows k) ((3 * (2 ^ k - 1) : ℕ) : O) ∧
       ∀ Q, Reaches (base ++ RawTransientClosure.copies 3 mrows k) Q → Raw.case Q ≠ .del
   ```
   This recovers the repo's previously checked finite values `k = 2 ↦ 9` (`mstar_first`) and `k = 4 ↦ 45` (`mstar_second`) and proves the closed form `3 * (2^k - 1)` for all `k : ℕ` (`0, 3, 9, 21, 45, 93, ...`).

3. **Exact rank of `mstar` (`mstar_rank`) — [Lean-checked]**:
   Applying `RoadCrossRootIncOmega.omega_sup` to `mrows_copies_rank (2 ^ (m + 1))` and evaluating `⨆ m : ℕ, (3 * (2 ^ (2 ^ (m + 1)) - 1) : O) = ω`:
   ```lean
   theorem mstar_rank : HasRankRaw mstar ω
   ```

4. **Deletion-freedom, stability, and root witness (`mstar_no_del`, `mstar_stable`, `mstar_root`) — [Lean-checked]**:
   Combining `mstar_valid`, `mstar_stable` (`stableOK mstar = true`), `mstar_no_del`, `mstar_rank`, and the repo's `mstar_times`:
   ```lean
   theorem mstar_root :
       Root mstar ∧
       HasRankRaw mstar ω ∧
       ∀ D, Isolated D → omegaPointer D ≠ mstar
   ```
   This unconditionally settles that `mstar` is a deletion-free root tape of rank `ω` outside the `Isolated` ω-pointer family.

## Proof Mechanism

- **`fullcomp` is a complete no-op (`NoComp`)**: Along every tape arising during the reduction of `U ++ copiesAt b k`, every `suitable` row at index `i` has `x = cur.getD l 0` and `lo = cur.getD (l - 1) 0` such that row `x - 1` satisfies `fromEnd (P.getD (x - 1) ([], 0)).1 (l' + 1) ≤ lo`. Consequently `compAt P i = none` for every `i`, so `fullcomp P = P` and `M P = copied P` at every `M`-step (`M_eq_copied`).
- **Two-level peeling + doubling recursion**:
  - `AnchorChain V b` tracks the chain of ancestor anchors down to `base[0] = ([0, 1, 2], 1)`. Over any `V` with `NoComp V` and `AnchorChain V b`, peeling a single `leafRow b x` (`b + 2 < x`) reduces via `M`-steps down the anchor chain to `leafRow 0 x`, which is a `.successor` tape, adding exactly `1` to the rank (`peel_leafRow`).
  - Peeling `[leafRow b s, leafRow b (s + 1), capRow s]` over `U ++ copiesAt b k` reduces `capRow s` in one `M`-step to `leafRow b (s + 2)` and then peels three leaf rows, adding `3` to the rank (`peel_capRow`).
  - For `k + 1` copies, the final `closeRow b s` (`s = b + 3 + 3 * k`) executes a single `M`-step (`copied_copiesAt_succ`) shifting `capRow b :: copiesAt b k` by `+(s - b)` to yield `U' ++ copiesAt s k`, where `U' = U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1), capRow s]` satisfies `GoodBase U' s` (`goodBase_next`).
  - By induction on `k`, the rank obeys `f(0) = 0`, `f(k + 1) = f(k) + 3 + f(k) = 2 * f(k) + 3`, giving `f(k) = 3 * (2 ^ k - 1)`.

## Scope & Limitations

- This result is unconditional for `mstar = omegaPointer mrows` and for arbitrary `GoodBase U b` contexts with `copiesAt b k`.
- It proves the exact rank `ω` and `Root` membership for this specific non-isolated body `mrows`; it does **not** establish a general rank formula or classification for arbitrary non-isolated bodies `B`.

## Axiom Verification (`#print axioms`)

Verbatim output of `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootMstar.lean`:

```text
'LogicUnity.CrossRepo.GeminiCrossRootMstar.copiesAt_rankNoDel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootMstar.mrows_copies_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootMstar.mstar_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootMstar.mstar_no_del' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootMstar.mstar_root' depends on axioms: [propext, Classical.choice, Quot.sound]
```
