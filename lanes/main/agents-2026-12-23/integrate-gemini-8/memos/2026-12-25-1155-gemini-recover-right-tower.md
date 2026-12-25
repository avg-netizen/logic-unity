# RECOVER (Row 12 / Row 24): Exact Right-Nested Tower Laws and Unconditional All-`n` `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverRightTower` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightTower.lean`)
**Check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightTower.lean` — compiled with 0 errors, 0 warnings, no `sorry`, no `native_decide`.

## Exact Main Theorem Statements [Lean]

```lean
def rightSelfIter (w : Code) : ℕ → Code
  | 0 => w
  | k + 1 => .app w (rightSelfIter w k)

theorem two_invariant_rightSelfIter_tower
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    (w : Code) (W : Set Code) (hW : W ⊆ Set.range (rightSelfIter w))
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P
```

Supporting universal laws proved for every limit rank `o`, every strong mover `g : Self ho`, and `tower g 0 = g`, `tower g (k + 1) = (universeAlgebra ho).app g (tower g k)` [Lean]:

```lean
theorem app_tower_of_le (g : Self ho) :
    ∀ {j k : ℕ}, j ≤ k → (Alg).app (tower g j) (tower g k) = tower g (k + 1)

theorem mem_range_tower_and_iff (g : Self ho) {j k : ℕ} (hjk : j < k) (x : Set.Iio o) :
    (x ∈ Set.range ((Alg).act (tower g j)) ∧ x ∈ Set.range ((Alg).act (tower g k))) ↔
      ∃ u : Set.Iio o, (Alg).act (tower g j) ((Alg).act (tower g (k - 1)) u) = x

theorem tower_lt_tower_iff_adj (g : Self ho) {j k : ℕ} (hjk : j < k)
    {x : Set.Iio o} (hx : x ∉ Set.range ((Alg).act (tower g j))) (u : Set.Iio o) :
    (Alg).act (tower g j) u < (Alg).act (tower g k) x ↔
      adj (tower g (k - 1)) u < adj (tower g j) x

theorem act_tower_eq_iff_mem_range_iter (g : Self ho) :
    ∀ (d j : ℕ) (x : Set.Iio o),
      (Alg).act (tower g (j + d)) x = (Alg).act (tower g j) x ↔
        x ∈ Set.range (((Alg).act (tower g j))^[d])

theorem tower_move_contiguous (g : Self ho) {j k m : ℕ}
    (hjk : j ≤ k) (hkm : k ≤ m) {x y : Set.Iio o}
    (hj : (Alg).act (tower g j) x = y) (hm : (Alg).act (tower g m) x = y) :
    (Alg).act (tower g k) x = y
```

## Scope Verdict

This settles **part of** Row 12 (`RECOVER`, `lanes/main/agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md`) [source]: it proves the exact universal algebraic, adjoint, coincidence, and contiguity laws for the entire infinite right-nested self-application tower `{w, w · w, w · (w · w), ...}` and establishes unconditional (no `Leveled`, no stage bound) all-`n` two-point (`Fin 2`) pattern invariance across arbitrary limit ranks and unrelated strong movers for every `W ⊆ Set.range (rightSelfIter w)` [Lean], while leaving multi-point (`|ι| ≥ 3`) tower patterns and arbitrary code sets `W` (including full `Atlas z n = Atlas z' n` for `n ≥ 6`) open.

## What Is Still Open

- **Multi-point (`|ι| ≥ 3`) invariance on the right-nested tower** `W ⊆ Set.range (rightSelfIter w)` [hand]: for `Fin 2`, every move-index set `{k | tower g k x = y}` is a single contiguous interval `[j, m] ⊆ [0, rk g x]` realizable by a 3-term ordinal sum `κ'_r + κ'_m + κ'_{j-1}` [Lean]; extending to arbitrary finite `ι` requires coordinating order and adjoint-pullback constraints (`tower_lt_tower_iff_adj`) across multiple simultaneous tower levels `k`.
- **Full `RECOVER` (`Observes` for arbitrary finite `W : Set Code` and arbitrary finite `ι`) and `Atlas z n = Atlas z' n` for `n ≥ 6`** [source]: arbitrary non-tower code families (e.g., left-nested products and mixed numerals in `A_n` for `n ≥ 6`) are not covered here.

## Axioms (`#print axioms`) [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverRightTower.app_tower_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTower.mem_range_tower_and_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTower.tower_lt_tower_iff_adj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTower.act_tower_eq_iff_mem_range_iter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTower.tower_move_contiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTower.fin2_transfer_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTower.two_invariant_rightSelfIter_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Summary

1. **Tower algebra & critical sequence** [Lean]: By left-distributivity `(Alg).ld`, `(tower g j) · (tower g k) = tower g (k + 1)` for all `j ≤ k` (`app_tower_of_le`), so `crit (tower g k) = κ_k` and `(tower g k)(κ_i) = κ_i` if `i < k`, else `κ_{i+1}` (`act_tower_kappa`).
2. **Adjoint & coincidence laws** [Lean]: Instantiating `act_app_eq_act_iff`, `act_lt_act_app_iff`, and `self_app_le` (`GeminiRecoverUnrelatedMovers2`) at `a = tower g j, b = tower g (k - 1)` yields exact range intersection (`mem_range_tower_and_iff`), adjoint pullback (`tower_lt_tower_iff_adj`), antitone index ordering (`act_tower_antitone`), exact coincidence `(tower g (j + d))(x) = (tower g j)(x) ↔ x ∈ ran((tower g j)^[d])` (`act_tower_eq_iff_mem_range_iter`), and contiguity of `{k | (tower g k)(x) = y}` (`tower_move_contiguous`).
3. **Simultaneous all-`k` `Fin 2` realization** [Lean]: Given `x₀ < x₁`, either some `k` maps `x₀ ↦ x₁`—in which case `rk g x₁ = rk g x₀ + 1` and `{k | (tower g k)(x₀) = x₁} = [j, m] ⊆ [0, r]`, realized in any `g'` by `κ'_r`, `κ'_r + κ'_m`, `κ'_r + κ'_{j-1}`, or `(κ'_r + κ'_m) + κ'_{j-1}` via `add_lt_crit` and `act_add`—or no `k` maps `x₀ ↦ x₁`, realized by `(0, 1)`, `(0, κ'_q)`, or `(κ'_p, κ'_q + 1)` (where `κ'_{p+1} ≠ κ'_q + 1` follows from additive closure of `κ'_{p+1}`).
