# Bounded-Mover Undecidability for `OneMeas`: 3 Movers Suffice (`K ≤ 3`)

- **Date**: 2026-12-24 15:33 CST
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1458-gemini-meas-three-movers.md`
- **Target**: Bounded-mover undecidability threshold sub-item of **Row 21** of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`ONE MEASURE (b)` in `ROADMAP.md`, `N:measure-small-class` §1/§3): determine the smallest `K` such that `JPat` occurrence (and minimal-copy listing / candidate-space bounding) along `ω` for patterns with `movs.length ≤ K` is undecidable (reduces `DiophSys.HasPosSol`, Hilbert's 10th Problem).
- **Lean Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasThreeMovers.lean` (`LogicUnity.CrossRepo.GeminiMeasThreeMovers`, 2,548 lines; compiles cleanly against the repo with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code `0`, zero warnings, zero `sorry`, zero `native_decide`).

## Summary of Result and Plain Scope Statement

We construct a uniform many-one reduction `compile3 : DiophSys → Σ n, JPat n` using **exactly 3 movers** (`movSigma`, `movTau`, `movMu`), **no `Fx.mul`**, and **no negative mover facts**, and prove in Lean 4 that for every Diophantine system `S : DiophSys`, `S.HasPosSol` holds iff `compilePat3 S` has a `JCop` along `ℕ` (and iff it has a `JCop` along `Set.Iio α` for every infinite ordinal `α ≥ ω`).

Consequently, deciding occurrence, listing minimal copies, or bounding candidate copies for 3-mover patterns (`P.movs.length ≤ 3`) along `ω` all decide `DiophSys.HasPosSol`, pinning the undecidability threshold to **`K ≤ 3`**.

**Plain limitation / what remains open**:
- This settles **`K ≤ 3`** (improving the unbounded-mover reduction `compile` in `GeminiMeasBothOmega.lean`, where `movs.length` grows linearly with `S.vars` and `S.eqs.length`).
- **The 2-mover case (`movs.length ≤ 2`) remains open.** In our multiplication gadget `mul i j k`, both `σ` (step 1 on `Y_e`) and `τ` (step `v_j` on `Y_e`) are occupied on the product orbit `Y_e` to enforce `|Y_e| = |Z_e| · |W_e|`. Reading out `|Y_e|` to a second bank to equate `|Y_e| = v_k` without colliding with `σ` or `τ` uses the third mover `μ`. Settling `K = 2` (either decidability or a 2-mover H10 reduction) requires a genuinely different multiplication encoding or a decidability proof for 2-mover systems.
- As in the repo's H10 reductions, the Lean theorem states the explicit reduction to `DiophSys.HasPosSol` (decidability of 3-mover `JCop` yields `∀ S : DiophSys, Decidable S.HasPosSol`); undecidability of `DiophSys.HasPosSol` itself is the external Matiyasevich–Robinson–Davis–Putnam theorem (not formalized in the repo).

## Graded Claims

| Claim | Grade | Lean Theorem / Reference |
|---|---|---|
| Uniform 3-mover compiler `compile3 : DiophSys → Σ n, JPat n` satisfies `(compile3 S).2.movs.length = 3` | **Lean-checked** | `compile3_movs_length` |
| `compilePat3 S` uses no `Fx.mul` facts (and `JPat` carries no negative mover facts) | **Lean-checked** | `compile3_no_mul_no_neg_mov` |
| Soundness over any well-founded linear order `[LinearOrder I] [WellFoundedLT I]`: `JCop r h (compilePat3 S) x → S.HasPosSol` | **Lean-checked** | `compile3_sound` |
| Completeness along `ℕ`: `S.HasPosSol → ∃ x, JCop r h (compilePat3 S) x` | **Lean-checked** | `compile3_complete_nat` |
| Exact equivalence along `ω` (`ℕ`): `S.HasPosSol ↔ ∃ x, JCop r h (compilePat3 S) x` | **Lean-checked** | `compile3_iff_nat` |
| Exact equivalence along `Set.Iio α` for every infinite ordinal `α ≥ ω` | **Lean-checked** | `compile3_iff_ord` |
| Deciding occurrence for `P.movs.length ≤ 3` along `ω` decides `DiophSys.HasPosSol` | **Lean-checked** | `decidable_three_movers_occ_implies_h10` |
| Listing minimal copies for `P.movs.length ≤ 3` along `ω` decides `DiophSys.HasPosSol` | **Lean-checked** | `min_list_three_movers_implies_h10` |
| Bounding candidate copies for `P.movs.length ≤ 3` along `ω` decides `DiophSys.HasPosSol` | **Lean-checked** | `candidate_space_three_movers_implies_h10` |
| Undecidability threshold `K = 2` vs `K = 3` (whether `movs.length ≤ 2` is decidable or undecidable) | **Open** | Not resolved; obstruction for our `mul` gadget noted above |

## Construction Overview

### 1. Pattern Layout (`Compiler3`)

For a Diophantine system `S` with `V = S.vars` variables and `E = S.eqs.length` equations (`DiophEq.one i`, `add i j k`, `mul i j k`), `compilePat3 S` allocates `comp3Size S = (3*E + 1)*V*5 + (2*E + 3)*V*5 + 21*E` points and exactly 3 movers `[movSigma, movTau, movMu]` (`σ`, `τ`, `μ`):

- **Pre-bank** `P(d, r)` (`d : Fin (3*E + 1)`, `r : Fin V`): 5-point `σ`-orbits `(a, b, x, y, w)` enforcing `x` is a non-empty `σ`-orbit of some positive length `v(r)` (with `τ` chaining `P(d, r).x ↦ P(d+1, r).x` so every slice `d` carries the same lengths `v(r)`).
- **Post-bank** `Q(d, r)` (`d : Fin (2*E + 3)`, `r : Fin V`): 5-point `σ`-orbits chained by `μ` starting from `P(3*E, r).x ↦ Q(0, r).x`, so every post-bank cell `Q(d, r)` also has length `v(r)`.
- **Equation `one i`**: `Fx.ind (P(0, i).x)` forces `v(i) = 1`.
- **Equation `add i j k`**: Three contiguous `σ`-orbits `A_e, B_e, C_e` with sum `sAB = xB + xA`. Mover `μ` maps `P(3*e, i).x ↦ xA`, `P(3*e+1, j).x ↦ xB`, `P(3*e+2, k).x ↦ xC`; mover `τ` maps `sAB ↦ xC`, forcing `|A_e| + |B_e| = |sAB| = |C_e|`, i.e., `v(i) + v(j) = v(k)`.
- **Equation `mul i j k`**: Three `σ`-orbits `Y_e, X_e, W_e`, one `τ`-orbit `Z_e` (starting at `aY`), shifted `tY = τ(xY)`, common sum `sMul = xX + xY = tY + xW`, and three transport points `xY', xW', xU`:
  - `μ` maps `P(3*e, i).x ↦ xZ`, `P(3*e+1, j).x ↦ xX`, and shifts `xY ↦ xY'`, `xW ↦ xW'`, `xW' ↦ xU`.
  - `τ` maps `xY ↦ tY`, `xZ ↦ yZ`, and transports `xY' ↦ Q(2 + e, k).x`, `xU ↦ Q(3 + E + e, j).x`.
  - In any `JCop`, `|X_e| = |W_e| = v(j)` (`X_e` via `μ` from `P`, `W_e` via `μ²` then `τ` to `Q`), `|Y_e| = v(k)` (via `μ` then `τ` to `Q`), and `|Z_e| = v(i)`. The orbit identity `xX + xY = tY + xW` with `tY = τ(xY)` and `Z_e` a `τ`-orbit yields `v(i) · v(j) = v(k)` (via the repo's `mul_orbit_card`).

### 2. Completeness Layout along `ℕ` (`Completeness3`, `PiecewiseMono`)

Every mover `σ, τ, μ` is realized as `evalSegs 0 0 segs` for a finite list of strictly increasing, non-overlapping affine segments `Seg = ⟨s, e, t, d⟩` (`x ↦ t + (x - s) * d` on `[s, e)`), verified by the generic invariant `SegsOk` (`evalSegs_strictMono`, `evalSegs_mem`):

- Set `B = 1 + ∑ v`, `C = 4*B`, `S_slice = (V + 1)*C`, `W1 = (3*E + 1)*S_slice`.
- Equation `e` lives in `[eqBase e, eqBase e + 4*B*step e)` with geometric step `step e = (2*S_slice + 1) * (2*B)^e`, spacing `K2 = W1 + 4*B*step E`, `eqBase e = W1 + e*K2`.
- Post-bank starts at `q0Base = eqBase E + W1` with slice width `S_Q = S_slice * step E` and shift `D_mu = q0Base + S_Q`, ending at `qEnd = q0Base + (2*E + 3)*D_mu + S_Q`.
- `μ` is a single unit-slope translation `x ↦ x + D_mu` on `[W1, qEnd)`, cleanly transporting `xY ↦ xY'` into Region 3 (`+ D_mu`) and `xW ↦ xW' ↦ xU` into Region 4 (`+ 2*D_mu`) without colliding with Region 2 (`[W1, q0Base)`) or with the post-bank `Q` slices (`q0Base + (2+e)*D_mu`, `q0Base + (3+E+e)*D_mu`), where `τ` scales by `(2*B)^(E - e)` to match `step E`.

## Verbatim `#print axioms` Output

Run command:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasThreeMovers.lean
```

Output (`EXIT_CODE=0`, no warnings, no errors):
```text
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.compile3_movs_length' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.compile3_no_mul_no_neg_mov' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.compile3_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.compile3_complete_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.compile3_iff_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.compile3_iff_ord' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.decidable_three_movers_occ_implies_h10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.min_list_three_movers_implies_h10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasThreeMovers.candidate_space_three_movers_implies_h10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
