# Memo: Row 32 (`CROSS-ROOT`, `N:one-copy`) — Refutation of `(x₀, x₁, x₂)` Determining `rank P`

## Main Theorem Statements (Verbatim from `LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple`)

```lean
theorem refute_one_copy_triple :
    ¬ ∃ f : O → O → O → O,
      ∀ (P U D : Pat) (b : ℕ) (x x0 x1 x2 : O),
        Valid P → Raw.case P = .limit →
        P = U ++ D ++ [nodeRow b (b + D.length)] →
        b = U.length + 1 →
        HasRankRaw (U ++ copies b D 0) x0 →
        HasRankRaw (U ++ copies b D 1) x1 →
        HasRankRaw (U ++ copies b D 2) x2 →
        HasRankRaw P x → x = f x0 x1 x2
```

```lean
theorem refute_one_copy_triple_family (k : ℕ) (hk : 1 ≤ k) :
    ∃ (P1 U1 D1 P2 U2 D2 : Pat) (b1 b2 : ℕ) (r1 r2 : O),
      Valid P1 ∧ Raw.case P1 = .limit ∧
      P1 = U1 ++ D1 ++ [nodeRow b1 (b1 + D1.length)] ∧ b1 = U1.length + 1 ∧
      Valid P2 ∧ Raw.case P2 = .limit ∧
      P2 = U2 ++ D2 ++ [nodeRow b2 (b2 + D2.length)] ∧ b2 = U2.length + 1 ∧
      HasRankRaw (U1 ++ RawTransientClosure.copies b1 D1 0) ((ω : O) ^ ((2 ^ k : ℕ) : O)) ∧
      HasRankRaw (U2 ++ RawTransientClosure.copies b2 D2 0) ((ω : O) ^ ((2 ^ k : ℕ) : O)) ∧
      HasRankRaw (U1 ++ RawTransientClosure.copies b1 D1 1) ((ω : O) ^ (ω : O)) ∧
      HasRankRaw (U2 ++ RawTransientClosure.copies b2 D2 1) ((ω : O) ^ (ω : O)) ∧
      HasRankRaw (U1 ++ RawTransientClosure.copies b1 D1 2) ((ω : O) ^ ((ω : O) ^ (ω : O))) ∧
      HasRankRaw (U2 ++ RawTransientClosure.copies b2 D2 2) ((ω : O) ^ ((ω : O) ^ (ω : O))) ∧
      HasRankRaw P1 r1 ∧ HasRankRaw P2 r2 ∧ r2 < r1
```

**Verdict:** This completely settles the narrow question of whether the copy-rank triple `(x₀, x₁, x₂)` of a valid limit tape determines `rank P` in the negative (extending the earlier `(x₀, x₁)` refutation of `GeminiCrossRootOneCopy.lean` by one copy), and settles that part of `N:one-copy` in `lanes/main/agents-2026-12-23/one-copy/NOTE.md` [Lean].

## What Is Still Open
- Whether any fixed finite prefix `(x₀, x₁, …, x_N)` of copy ranks determines `rank P` across all valid limit tapes (in particular, whether a counterexample exists for `N = 3`, or for arbitrary `N`) [conj].
- What structural invariant of `(U, D)` beyond finite prefixes of copy ranks—such as the growth-type or operator class of `D`—determines `rank P` for Row 32 (`CROSS-ROOT`, `N:one-copy`) [source].

## `#print axioms` Output (Verbatim)
Checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootOneCopyTriple.lean` (exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, no import of `RoadFiniteProofOrder`):
```text
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.Q1_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.Q2_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.Q1_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.Q2_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.Q2_x3_lt_Q1_x3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.refute_one_copy_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.Q1Fam_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.Q2Fam_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOneCopyTriple.refute_one_copy_triple_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Construction & Proof Mechanism
1. **Explicit 7-row vs 7-row witness (`Q1`, `Q2`)** [Lean]:
   - `Q1 = stem ++ [nodeRow 3 4, nodeRow 3 5, ([3, 5, 6, 7], 1), nodeRow 6 7]` (`U1 = stem ++ product oneRow oneRow`, `D1 = [([3, 5, 6, 7], 1)]`, `b = 6`). By left-multiplying the self-exponentiation cap `oneRow ++ cap stub 5` (rank `ε₀`) by `oneRow` (rank `ω`), its copy ranks are `x₀ = ω²`, `x₁ = ω^ω`, `x₂ = ω^(ω^ω)`, `x₃ = ω^(ω^(ω^ω))`, and `rank Q1 = ω · ε₀ = ε₀` (`Q1_rank`, `Q1_copies`) [Lean].
   - `Q2 = stem ++ [nodeRow 3 4, ([4, 5, 6], 1), nodeRow 5 6, nodeRow 6 7]` (`U2 = stem ++ oneRow ++ [sqRow 5]`, `D2 = [nodeRow 5 6]`, `b = 6`), which is `stem ++ (oneRow ++ lap sqRow 5)`. Developing a self-contained `SqBlock` / `SqLaw` layer for squaring rows `sqRow j = ([4, j, j + 1], 1)` (`x ↦ x * x`), we prove `lim (sq^[k]) x = ω^(ω · α)` when `x = ω^α` (`lim_sqRun`) and `(lim^[m + 1] (sq^[k])) ω = ω^(ω^(ω^m))` (`sqRun_caps`), yielding `x₀ = ω²`, `x₁ = ω^ω`, `x₂ = ω^(ω^ω)`, `x₃ = ω^(ω^(ω²))`, and `rank Q2 = Lim sq ω = ω^(ω^(ω^ω)) < ε₀` (`Q2_rank`, `Q2_copies`, `sq_lap_lt_eps0`) [Lean].
   - `Q1` and `Q2` first separate at `m = 3`: `x₃(Q2) = ω^(ω^(ω²)) < ω^(ω^(ω^ω)) = x₃(Q1)` (`Q2_x3_lt_Q1_x3`) [Lean].
2. **Infinite family (`Q1Fam k`, `Q2Fam k`, `k ≥ 1`)** [Lean]:
   - Left-multiplying the self-exponentiation cap by `omegaPowPat (2^k - 2)` (rank `ω^(2^k - 1)`) gives `Q1Fam k` with copy triple `(ω^(2^k), ω^ω, ω^(ω^ω))` and `rank (Q1Fam k) = ε₀` (`Q1Fam_spec`) [Lean].
   - Applying `lap` to a run of `k` squaring rows `sqRun k` on `oneRow` gives `Q2Fam k` with the exact same copy triple `(ω^(2^k), ω^ω, ω^(ω^ω))` and `rank (Q2Fam k) = ω^(ω^(ω^ω)) < ε₀` (`Q2Fam_spec`) [Lean].
   - Why this works conceptually: for `m = 1, 2`, the squaring-row `lap` tower `ω^(ω^(ω^(m - 1)))` agrees with the tetration tower `ω ↑↑ (m + 1)` because `ω^0 = 1` and `ω^1 = ω`, while the base `x₀ = ω^(2^k)` is absorbed on the left by `ω^ω` in `Q1Fam k` and squaring-iterated to `ω^ω` in `Q2Fam k`; they only diverge at `m = 3`, where `2 < ω` separates `ω^(ω^(ω²))` from `ω^(ω^(ω^ω))` [hand].

## Files Delivered
- `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootOneCopyTriple.lean`
- `/srv/vault/_Inbox/gemini/logic-unity/2026-12-25-0412-gemini-cross-root-one-copy-triple.md`
- `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0412-gemini-cross-root-one-copy-triple.md` (`Status: DONE`)
