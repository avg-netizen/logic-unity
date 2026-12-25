# Memo: Lean Formalization of Decidable Smaller Classes Along ω (Row 21 / `ONE MEASURE (b)`)

- **Date**: 2026-12-24 16:47 CST
- **Target**: Row 21 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`ONE MEASURE (b)` in `ROADMAP.md`, `N:measure-small-class` Missing #1: *"Nothing here is in Lean"*)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1529-gemini-meas-small-class-lean.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasSmallClassLean.lean` (`LogicUnity.CrossRepo.GeminiMeasSmallClassLean`, 5,057 lines)
- **Build command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasSmallClassLean.lean` (exit code `0`, 0 errors, 0 `sorry`, 0 `native_decide`, 0 custom axioms)

---

## 1. Summary & Honest Grading

This work formalizes in Lean the structural core (Steps 1–3) of the `N:measure-small-class` decision-procedure reduction on `MainMeasBoth.JPat` / `JCop` along `ℕ` (`ω`), for both:
1. arbitrary-mover patterns whose movers act on single (`Ind`) terms (`SingleTermMovers P`), and
2. arbitrary one-mover patterns (`P.movs.length ≤ 1`, covering both 0-mover and 1-mover patterns).

### Claim-by-claim grading

| Claim | Grade | Lean theorem / notes |
|---|---|---|
| Letter-multiplicity (`LFun := Let →₀ ℕ`) semantics of `JPat` facts and mover shifts (`renLet σ`) along `ℕ` | **Lean-checked** | `ext_pt_ofFun`, `pt_ofFun_eq_iff`, `pt_ofFun_le_of_pointwise_le` |
| Step 1: Negative-fact elimination to a positive-op extension `Q : JPat m` (`m ≤ n + negCount P`) preserving `movs.length` and `SingleTermMovers` | **Lean-checked** | `exists_posOps_extension` |
| Step 1: Special-letter extraction with explicit bound `≤ m² + 2m`, and restriction preserving `Cop` while shrinking pointwise | **Lean-checked** | `specialLetters_card_le`, `restrictF_preserves_cop` |
| Single-term movers: every copy shrinks pointwise to one supported on `≤ (n + negCount P)² + 2(n + negCount P)` letters; strict-mono seed-map extension characterized by linear inequalities | **Lean-checked** | `singleTerm_shrink_to_special`, `exists_strictMono_extending_iff` |
| One-mover Step 2: idle-orbit elimination compresses any copy to orbits of special letters (either fixed with all seeds `< m² + 2m`, or moving tail `f_start ≤ m² + 2m` with non-decreasing domain widths in `[1, m² + 2m]`) | **Lean-checked** | `oneMover_step2` |
| One-mover Step 3: finite-relation pigeonhole (`partRel_shorten`), quiet-run shortening (`oneMover_quiet_run_shorten`, `oneMover_step3_loop`), and 0-mover compression (`zeroMover_compress`) | **Lean-checked** | `partRel_shorten`, `oneMover_quiet_run_shorten`, `oneMover_step3_loop`, `zeroMover_compress` |
| One-mover bounded-seed shrink theorem: every copy `x` of `P` (`P.movs.length ≤ 1`) shrinks to a copy `x' ≤ x` with all seeds `< oneMoverSeedBound P` and exponents in a finite set `E` of cardinality `≤ (n + negCount P)² + 2(n + negCount P)` | **Lean-checked** | `oneMover_shrink_bounded_seeds` |
| One-mover minimal-copy boundedness: every pointwise-minimal copy `x` of `P` (`P.movs.length ≤ 1`) has a canonical `LFun` representation within the same computable seed and exponent-set bounds | **Lean-checked** | `oneMover_minimal_copy_bounded` |
| Step 4: Decidability of occurrence (`∃ x, JCop r h P x`) and enumeration of minimal copies along `ω` via Presburger arithmetic | **Hand proof / quoted external theorem** | Quotes Presburger's theorem (decidability of `Th(ℕ, +, <, 0, 1)`) at the meta-level; no Presburger decision procedure or `Decidable` instance is formalized in Lean |

### Plain statement of limitations (where the result is weaker than it looks)

1. **No Lean-formalized Presburger solver**: `GeminiMeasSmallClassLean.lean` proves the complete finite-shape / bounded-seed reduction (`oneMover_shrink_bounded_seeds`, `oneMover_minimal_copy_bounded`, `singleTerm_shrink_to_special`, `exists_strictMono_extending_iff`), which reduces occurrence and minimal copies to a finite disjunction of bounded Presburger formulas. Concluding algorithmic decidability from that reduction still quotes Presburger's theorem outside Lean.
2. **Scope of the small class**: The Lean theorems cover `P.movs.length ≤ 1` (and arbitrary movers under `SingleTermMovers`) along `ℕ` (`ω`). Two general movers (`P.movs.length ≥ 2` without `SingleTermMovers`) and longer well-orders `α > ω` remain open, exactly as recorded in `N:measure-small-class`.

---

## 2. Computable Bounds & Proof Architecture

All bounds are explicit computable functions of the pattern `P : JPat n`:

- **Special-letter bound**: For any positive-op `P : JPat m`, `(specialLetters f).card ≤ m * m + 2 * m` (`specialLetters_card_le`).
- **Relation-composition pigeonhole bound**: `partRelBound m := 2 ^ ((2 * m + 1) ^ 2)`. For any `T : PartRel m` and `L > partRelBound m`, there exists `L' ∈ [1, L)` with `iterComp T L' = iterComp T L` (`partRel_shorten`).
- **Positive one-mover seed bound**: Setting `N := m * m + 2 * m`,
  $$\text{posOneMoverSeedBound}(m) := N + (2 N + 2) \cdot (\text{partRelBound}(m) + 2) \cdot N.$$
- **General one-mover seed bound**:
  $$\text{oneMoverSeedBound}(P) := \text{posOneMoverSeedBound}(n + \text{negCount}(P)).$$

### Architectural notes

1. **Positive-op extension (`exists_posOps_extension`)**: Negative facts (`lt`, `mul` with `false`, etc.) are eliminated by introducing witness coordinates so that all remaining facts in `Q : JPat m` are positive (`PosOps Q`), with `m ≤ n + negCount P` and `Q.movs.length = P.movs.length`.
2. **Orbit compression (`oneMover_step2`)**: For a positive-op 1-mover copy `(f, σ)`, seeds outside the orbits of `specialLetters f` are dropped and the remaining seeds are order-collapsed via `exists_strictMono_extending_iff`. Either every surviving seed is fixed by `σ` (giving all seeds `< m² + 2m`), or `σ` fixes `[0, f_start)` and strictly increases on `[f_start, ∞)` with `f_start ≤ m² + 2m` and non-decreasing fundamental-domain widths `w_k = σ^[k+1] f_start - σ^[k] f_start ∈ [1, m² + 2m]`.
3. **Quiet-run shortening (`oneMover_quiet_run_shorten`, `oneMover_step3_loop`)**: Since domain widths `w_k ∈ [1, N]` are non-decreasing, they change at most `N - 1` times, and `specialLetters f` hits at most `N` domains. If `K_max ≥ (2N + 2) · (partRelBound m + 2)`, pigeonhole yields a quiet run of `partRelBound m + 2` consecutive domains of constant width `d` containing no special letter. On that run, the single relation `T := stepRel f l L_lo L_end` (`withinRel` for zero/equality constraints within each domain combined with `movRel` for the mover equations across consecutive domains) satisfies `iterComp T L' = iterComp T (partRelBound m + 1)` for some `1 ≤ L' < partRelBound m + 1`. Replacing the middle `partRelBound m + 1` domains by the `L'`-step witness sequence preserves `Cop`, the mover equations, exponent membership in `E`, and pointwise `≤`, while strictly decreasing `K_max`. Strong induction (`oneMover_step3_loop`) terminates with `K_max < (2N + 2) · (partRelBound m + 2)`, yielding the seed bound `posOneMoverSeedBound m`.

---

## 3. Verbatim `#print axioms` Output

From `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasSmallClassLean.lean` (exit code `0`):

```text
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.exists_posOps_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.restrictF_preserves_cop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.singleTerm_shrink_to_special' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.exists_strictMono_extending_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.partRel_shorten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.oneMover_step2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.oneMover_shrink_bounded_seeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasSmallClassLean.oneMover_minimal_copy_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
