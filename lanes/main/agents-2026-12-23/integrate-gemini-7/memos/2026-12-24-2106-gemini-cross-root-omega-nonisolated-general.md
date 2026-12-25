# CROSS-ROOT: Counterexample to `HasRankRaw (omegaPointer D) (a * ω)` for General Stable Non-Isolated Bodies (Row 7)

- **Date**: 2026-12-24
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2106-gemini-cross-root-omega-nonisolated-general.md`
- **Target**: Row 7 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (Queue target `CROSS-ROOT` in `ROADMAP.md`) — the general open question left after `GeminiCrossRootOmegaNonIsolated`: does `HasRankRaw (omegaPointer D) (a * ω)` hold for every valid, stable, non-isolated body `D` with `0 < D.length` and `HasRankRaw (base ++ D) a`?
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootOmegaNonIsolatedGeneral.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral`, compiled against the unmodified repo via `/srv/vault/projects/gemini-mcp/bin/lean -j2` with exit code `0`, zero warnings, zero `sorry`, zero `native_decide`).

---

## 1. Main Result

The general `a * ω` law for `omegaPointer D` over valid, stable, non-isolated bodies is **false** (**Lean-checked**).

A 2-row counterexample is
```lean
def D₃ : Pat := [([0, 1, 2, 3, 4], 2), ([2, 3, 4, 5], 1)]
```
Its key properties (all **Lean-checked** in `LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral`):

1. **Hypotheses hold**: `0 < D₃.length` (`D₃_pos`), `Valid (base ++ D₃)` (`D₃_valid`), `Stable (base ++ D₃)` (`D₃_stable`), `¬ Isolated D₃` (`D₃_not_isolated`), and even `Valid (omegaPointer D₃)` (`omegaPointer_D₃_valid`) and `Stable (omegaPointer D₃)` (`omegaPointer_D₃_stable`).
2. **Exact base rank**: `HasRankRaw (base ++ D₃) (ω ^ ω)` (`D₃_rank`), proved via 3 transient steps `moves 3 (base ++ D₃) = some (pat chain3)` (`D₃_moves_chain3`) and `AstraA2.raw_theorem_O chain3`. Thus `a * ω = (ω ^ ω) * ω = ω ^ (ω + 1)`.
3. **First dyadic child already jumps past `siblingOrdinal * ω`**:
   - `E (omegaPointer D₃) 1 = some (base ++ RawTransientClosure.copies 3 D₃ 2)` (`omegaPointer_D₃_child0`).
   - In 6 transient steps, `base ++ copies 3 D₃ 2` reduces to `inflate (base ++ D₃) W₃` (`copies2_moves`), where
     ```lean
     def W₃ : Pat :=
       [ ([0, 1, 2, 3, 4], 2),
         ([0, 1, 2, 3, 4, 5], 3),
         ([3, 4, 5, 6], 1),
         ([3, 4, 5, 6, 7], 2),
         ([3, 4, 5, 6, 7, 8], 3),
         ([0, 1, 2, 7, 8, 9], 3) ]
     ```
   - `W₃` is **isolated** (`W₃_isolated`), `Valid (base ++ W₃)` (`W₃_valid`), and `base ++ W₃ = copyWithChild` (`base_W₃_eq_copyWithChild`), the `AstraA` boundary tape whose rank satisfies `siblingOrdinal * ω ≤ r` (`AstraA2.child_lower_mul`).
   - Whenever `HasRankRaw (base ++ copies 3 D₃ 2) y`, suffix erasure (`RawFrozenSuffixCopy.erase_ranked`) yields `r` with `HasRankRaw (base ++ W₃) r`, isolated addition (`RawIsolatedProduct.add_isolated`) yields `HasRankRaw (inflate (base ++ D₃) W₃) (ω ^ ω + r)`, and uniqueness (`hasRankRaw_unique`) forces `ω ^ ω + siblingOrdinal * ω ≤ y` (`copies2_rank_lower`).
4. **Unconditional ZFC lower bound and refutation**:
   - `omegaPointer_D₃_rank_lower`: `∀ {x}, HasRankRaw (omegaPointer D₃) x → ω ^ ω + siblingOrdinal * ω ≤ x`.
   - `omega_pow_omega_mul_omega_lt_sibling`: `(ω ^ ω) * ω < siblingOrdinal` (from `sibling_least.1 0 : ω ^ siblingOrdinal = siblingOrdinal`).
   - `omegaPointer_D₃_rank_gt`: `∀ {x}, HasRankRaw (omegaPointer D₃) x → (ω ^ ω) * ω < x`.
   - `omegaPointer_D₃_not_mul_omega`: `¬ HasRankRaw (omegaPointer D₃) ((ω ^ ω) * ω)`.
   - `not_forall_omegaPointer_mul_omega` and `not_forall_nonisolated_omegaPointer_mul_omega`: refute the universal `HasRankRaw (omegaPointer D) (a * ω)` claim over valid, stable, non-empty (and non-isolated) bodies `D`, even if `Valid (omegaPointer D)` and `Stable (omegaPointer D)` are also assumed.
5. **Conditional strict-inequality witness**:
   - `omegaPointer_D₃_strict_of_ranked`: `(∃ b, HasRankRaw (omegaPointer D₃) b) → ∃ b, HasRankRaw (omegaPointer D₃) b ∧ (ω ^ ω) * ω < b`.

---

## 2. Mechanism & Honesty / Scope Notes

- **Why the `a * ω` law fails outside `Isolated` and `closeRow` (hand proof / intuition)**: In `D₃`, the second row `([2, 3, 4, 5], 1)` crosses below the cut `3` (it contains `2`, so it is non-isolated). At `n = 1` (`base ++ D₃`), its completion stays inside the ordinary `ω ^ ω` chain `pat chain3`. When `omegaPointer D₃` lays down `n = 2` affine copies (`copies 3 D₃ 2`), the second copy's crossing row `([2, 5, 6, 7], 1)` interacts with the first copy to trigger 6 transient steps that synthesize a complete isolated `copyWithChild` block on top of `base ++ D₃`, jumping immediately past `siblingOrdinal * ω` (far above `Γ₁`, let alone `ω ^ (ω + 1)`).
- **What is unconditional vs. conditional (plain statement)**:
  - The **refutation** `¬ HasRankRaw (omegaPointer D₃) ((ω ^ ω) * ω)` and the universal negations `not_forall_omegaPointer_mul_omega` / `not_forall_nonisolated_omegaPointer_mul_omega` are **unconditional in ZFC** (**Lean-checked**).
  - The statement that `omegaPointer D₃` *has* a rank `b` with `(ω ^ ω) * ω < b` (`omegaPointer_D₃_strict_of_ranked`) is **conditional on `∃ b, HasRankRaw (omegaPointer D₃) b`** (`Ranked (omegaPointer D₃)`). We do **not** prove `Ranked (omegaPointer D₃)` in ZFC (in fact `base ++ W₃ = copyWithChild` already lies at the `AstraA` / `AstraA2` boundary where ZFC rank-existence is nontrivial).
- **Implication for Row 7**: The positive direction of Row 7 (`RawIsolatedProduct.omega_pointer_rank` extended to all valid, stable, non-isolated bodies) is **closed negatively**. Any further positive extension beyond `Isolated` + `GeminiCrossRootOmegaNonIsolated`'s `closeRow` monoid must impose an additional structural hypothesis excluding crossing interactions like `([2, 3, 4, 5], 1)`.

---

## 3. Claim Grading Table

| Claim | Grade | Source |
|---|---|---|
| `D₃` is non-empty, valid, stable, non-isolated; `omegaPointer D₃` is valid and stable | **Lean-checked** | `D₃_pos`, `D₃_valid`, `D₃_stable`, `D₃_not_isolated`, `omegaPointer_D₃_valid`, `omegaPointer_D₃_stable` |
| `HasRankRaw (base ++ D₃) (ω ^ ω)` | **Lean-checked** | `D₃_moves_chain3`, `D₃_rank` |
| `base ++ copies 3 D₃ 2` reduces in 6 moves to `inflate (base ++ D₃) W₃` with `W₃` isolated and `base ++ W₃ = copyWithChild` | **Lean-checked** | `copies2_moves`, `W₃_isolated`, `base_W₃_eq_copyWithChild` |
| `∀ x, HasRankRaw (omegaPointer D₃) x → ω ^ ω + siblingOrdinal * ω ≤ x` and `(ω ^ ω) * ω < x` | **Lean-checked** | `omegaPointer_D₃_rank_lower`, `omegaPointer_D₃_rank_gt` |
| `¬ HasRankRaw (omegaPointer D₃) ((ω ^ ω) * ω)` and universal refutations | **Lean-checked** | `omegaPointer_D₃_not_mul_omega`, `not_forall_omegaPointer_mul_omega`, `not_forall_nonisolated_omegaPointer_mul_omega` |
| Conditional strict witness `Ranked (omegaPointer D₃) → ∃ b, HasRankRaw (omegaPointer D₃) b ∧ (ω ^ ω) * ω < b` | **Lean-checked** (conditional) | `omegaPointer_D₃_strict_of_ranked` |
| `Ranked (omegaPointer D₃)` holds in ZFC | **Conjecture** (not proved here) | Open; `copyWithChild` is already at the `AstraA2` boundary |

---

## 4. Verification & `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootOmegaNonIsolatedGeneral.lean && echo "EXIT_OK"
```

Verbatim output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.D₃_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.copies2_rank_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_rank_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_rank_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_not_mul_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.not_forall_omegaPointer_mul_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.not_forall_nonisolated_omegaPointer_mul_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral.omegaPointer_D₃_strict_of_ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT_OK
```
