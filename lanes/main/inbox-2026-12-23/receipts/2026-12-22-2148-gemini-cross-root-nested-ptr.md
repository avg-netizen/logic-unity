# CROSS-ROOT: nested interior pointers (`nestedPtrRows`)

- **Date:** 2026-12-22
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2148-gemini-cross-root-nested-ptr.md`
- **Target:** `ROADMAP.md` (`CROSS-ROOT`: "Pointers into closed rows nested inside the last closed word are not covered") and `lanes/main/agents-2026-12-22/cross-root-deep/NOTE.md`.
- **Lean file:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNestedPtr.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootNestedPtr`, 563 lines).
- **Compiler check:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNestedPtr.lean` exited cleanly with **zero errors, zero warnings, no `sorry`, no `native_decide`**.

## Summary of results

For moving segments `S₁, A, B, S₂` with move functions `f₁, fA, fB, f₂` over a base `U` (`0 < U.length`, `Block U r`, `(ω:O)^r = r`), let:
- `j₀ := slot U`, `U₁ := U ++ S₁ j₀`, `j₁ := slot U₁`, `U₂ := U₁ ++ A j₁`, `j₂ := slot U₂`,
- `fP := limF (fB ∘ fA)`, `g₀ := f₂ ∘ fP ∘ f₁`,
- `innerF f r := ⨆ n : ℕ, (limF^[2^(n+1)] f) r` (the exact rank operator of `opRows .inn` and unnested `ptrRows`).

Define `nestedPtrRows U S₁ A B S₂ := closeAt U₂ (nestedTail U S₁ A B S₂)` where:
`nestedTail U S₁ A B S₂ := B j₂ ++ [nodeRow j₁ j₃] ++ S₂ (j₃ + 1) ++ [nodeRow j₀ (slot body)]`.
So `nestedPtrRows` closes over `U ++ S₁ ++ closeAt U₁ (A ++ B) ++ S₂` and then appends a pointer row pointing strictly inside the nested closed row to the cut `j₂` between `A` and `B`.

### Graded claims

1. **Copy 0 exact structure and rank** (`nestedBase_eq`, `nestedBase_block`) — **Lean-checked**:
   Copy 0 (`sequence U₂ (nestedTail ...) 1`) is literally `closeAt U (S₁ ⬝ capStep (two A B) ⬝ S₂)` and has exact rank `limF g₀ r` (with `(ω:O)^(limF g₀ r) = limF g₀ r`).
2. **Interleaved crossing recurrence for all copies** (`nestedTail_lift`, `nested_seq_step`) — **Lean-checked**:
   Under `liftAt j₂ d`, `nestedTail` fixes **both** `j₀ = slot U` and `j₁ = slot U₁`, shifting `B`, `j₃`, `S₂`, and `j₄` by `d`. Thus for every `n`, copy `n + 1` appends `B`, a `nodeRow j₁ _` crossing back over all previous `nodeRow j₀ _` rows, `S₂`, and a `nodeRow j₀ _` back to `j₀`.
3. **Copy 1 inner closure exact rank** (`nestedCopy1_seq`, `itNF_ge`, `itNF_le`, `itNF_iSup_eq`, `nestedCopy1_mid_block`) — **Lean-checked**:
   The prefix of Copy 1 ending at the second `nodeRow j₁ _` row is `closeAt U₁ (nestedCopy1Tail U S₁ A B S₂)`, whose `m + 1`-th repeat equals `U ++ itNW S₁ P S₂ B m j₀`. Bounding `itNF` between `limF^[m+1] g₀` and `limF^[2*m+2] g₀` gives its exact rank:
   `innerF g₀ r = ⨆ n, (limF^[2^(n+1)] g₀) r` — matching the unnested `opRows .inn` / `ptrRows` rank law.
4. **Copy 1 full exact rank** (`nestedCopy1Seg_isSeg`, `nestedCopy1Seg_moves`, `nestedCopy1_eq`, `nestedCopy1_block`, `nestedCopy1_rank_eq`) — **Lean-checked**:
   Copy 1 (`sequence U₂ (nestedTail ...) 2`) is literally `closeAt U (nestedCopy1Seg S₁ A B S₂ (slot U))`, where `nestedCopy1Seg` is a valid `Segment` with `Moves _ (f₂ ∘ innerF g₀)`. Therefore Copy 1 has exact rank:
   `limF (f₂ ∘ innerF g₀) r = limF (innerF g₀) r`.
5. **Consequence for the unnested `ptrRows` law** — **hand proof (directly from 3–4)**:
   Unlike unnested `ptrRows U S S'` (whose full closure equals `innerF (g ∘ f) r`), `nestedPtrRows` does **not** collapse to `innerF g₀ r`: its **Copy 1 alone** already reaches `limF (innerF g₀) r` (strictly above `innerF g₀ r` whenever `innerF g₀ r` is not already a fixed point of `innerF g₀`).
6. **Conjecture on the full outer closure of `nestedPtrRows`** — **conjecture**:
   Higher copies `W_k` (`k ≥ 2`) iterate `innerF` across the crossing pair, suggesting the full rank of `nestedPtrRows U S₁ A B S₂` is at the `⨆ n, (innerF^[2^(n+1)] g₀) r` level (one full `innerF` closure above unnested `ptrRows`).

## Honest scope note

This result is **weaker than a full rank law for `nestedPtrRows`**: it proves the exact recurrence for all copies (`nested_seq_step`), the exact rank of Copy 0 (`limF g₀ r`), the exact rank of Copy 1's inner closure (`innerF g₀ r`), and the exact rank of Copy 1 (`limF (innerF g₀) r`). It does **not** yet close the outer `closeAt U₂ (nestedTail ...)` over all `2^(n+1)` copies. No numerical values below `ε₀` or Wilken paper values are used.

## Verbatim `#print axioms` output

```
'LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedBase_eq' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedBase_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedTail_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nested_seq_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedCopy1_mid_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedCopy1_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedCopy1_rank_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
