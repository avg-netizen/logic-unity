# RECOVER (Row 12 / Row 24): Universal Simplicial & Power-Coincidence Laws for Composition Powers of the Right-Nested Tower, and Unconditional All-`n` `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightTowerPowers.lean`)
**Check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightTowerPowers.lean` — compiled with 0 errors, 0 warnings, no `sorry`, no `native_decide`, no import of `RoadFiniteProofOrder` [Lean].

## Main Theorem (Exact Lean Statement, All Hypotheses) [Lean]

```lean
def rightSelfIter (w : Code) : ℕ → Code
  | 0 => w
  | k + 1 => .app w (rightSelfIter w k)

inductive IsCompPower (w : Code) : Code → ℕ → Prop
  | base : IsCompPower w w 1
  | comp {u₁ u₂ : Code} {d₁ d₂ : ℕ} :
      IsCompPower w u₁ d₁ → IsCompPower w u₂ d₂ → IsCompPower w (.comp u₁ u₂) (d₁ + d₂)

theorem two_invariant_rightSelfIter_powers
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    (w : Code) (W : Set Code)
    (hW : ∀ u ∈ W, ∃ k d : ℕ, IsCompPower (rightSelfIter w k) u d)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P
```

Supporting universal laws in `TowerStructure` (`{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `Alg := universeAlgebra ho`, `tower g 0 = g`, `tower g (k + 1) = (Alg).app g (tower g k)`) [Lean]:

```lean
theorem comp_tower_of_le (g : Self ho) {j k : ℕ} (hjk : j ≤ k) (x : Set.Iio o) :
    (Alg).act (tower g (k + 1)) ((Alg).act (tower g j) x) =
      (Alg).act (tower g j) ((Alg).act (tower g k) x)

theorem act_tower_iterate_eq_iff (g : Self ho) {d : ℕ} (hd : 1 ≤ d) (s j : ℕ) (x : Set.Iio o) :
    ((Alg).act (tower g (j + s)))^[d] x = ((Alg).act (tower g j))^[d] x ↔
      x ∈ Set.range (((Alg).act (tower g j))^[s])

theorem tower_iterate_move_contiguous (g : Self ho) {j k m d : ℕ}
    (hjk : j ≤ k) (hkm : k ≤ m) {x y : Set.Iio o}
    (hj : ((Alg).act (tower g j))^[d] x = y) (hm : ((Alg).act (tower g m))^[d] x = y) :
    ((Alg).act (tower g k))^[d] x = y

theorem fin2_transfer_tower_powers {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (g : Self ho) (g' : Self ho') (x : Fin 2 → Set.Iio o) :
    ∃ y : Fin 2 → Set.Iio o',
      (∀ i l : Fin 2, x i < x l ↔ y i < y l) ∧
      (∀ (k d : ℕ), 1 ≤ d → ∀ i l : Fin 2,
        ((Alg).act (tower g k))^[d] (x i) = x l ↔
          ((universeAlgebra ho').act (tower g' k))^[d] (y i) = y l)
```

## Scope Verdict

This settles **part of** Row 12 / Row 24 (`RECOVER`, `lanes/main/agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md`) [source]: it proves the universal simplicial law, the exact `d`-independent power-coincidence law, and unconditional all-`n` `Fin 2` invariance for the full two-parameter infinite family of arbitrarily bracketed composition powers of all right-nested self-iterations of any code `w` (simultaneously generalizing pure tower invariance `d = 1` and single-code composition-power `Fin 2` invariance `k = 0`) [Lean], while leaving mixed tower compositions, multi-point (`|I| ≥ 3`) tower patterns, and full `RECOVER` open.

## What Is Still Open

- **Mixed compositions of distinct tower levels** (`tower g k₁ ∘ ... ∘ tower g k_d`): by `comp_tower_of_le` every such word normalizes to non-decreasing indices `k₁ ≤ ... ≤ k_d` [hand], but two-point realization of arbitrary mixed-word move sets is not proved here.
- **Multi-point (`|I| ≥ 3`) invariance on the right-nested tower** `W ⊆ Set.range (rightSelfIter w)` or its composition powers [source][hand].
- **Full `RECOVER`** (`Atlas z n = Atlas z' n` for arbitrary `n ≥ 7` and arbitrary finite code sets `W`) [source].

## `#print axioms` Output (Verbatim) [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.app_tower_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.comp_tower_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.act_tower_iterate_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.rk_act_tower_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.act_tower_iterate_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.act_tower_iterate_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.tower_iterate_move_contiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.fin2_transfer_tower_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightTowerPowers.two_invariant_rightSelfIter_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Summary [Lean]

1. **Simplicial & iterated rank laws**: `(tower g j) · (tower g k) = tower g (k + 1)` (`app_tower_of_le`) immediately yields the cosimplicial identity `tower g (k + 1) ∘ tower g j = tower g j ∘ tower g k` (`comp_tower_of_le`), `(tower g k)^[d](κ_i) = κ_i` for `i < k` and `κ_{i+d}` for `k ≤ i` (`act_tower_iterate_kappa`), and `rk g ((tower g k)^[d] x) = rk g x + d` for `k ≤ rk g x` (`rk_act_tower_iterate`).
2. **Power-coincidence & contiguity**: Antitonicity `act_tower_iterate_antitone` combined with strict monotonicity of `(tower g j)^[d']` forces `(tower g (j + s))^[d] x = (tower g j)^[d] x` (`d ≥ 1`) to hold iff it holds at `d = 1`, i.e., iff `x ∈ Set.range ((tower g j)^[s])` (`act_tower_iterate_eq_iff`). Sandwiching yields `tower_iterate_move_contiguous`.
3. **Simultaneous all-`(k, d)` `Fin 2` transfer**: For `x₀ < x₁`, if any `(k, d)` (`d ≥ 1`) maps `x₀ ↦ x₁`, rank uniqueness fixes `d = rk g x₁ - rk g x₀` uniquely and contiguity gives a single interval `[j, m] ⊆ [0, r]` realized in any `g'` via `κ'_r`, `κ'_r + κ'_m`, `κ'_r + κ'_{j-1}`, or `(κ'_r + κ'_m) + κ'_{j-1}` (with `y'` shifted by `+ d` on the moved summands, using `act_iterate_add`); if no `(k, d)` moves `x₀ ↦ x₁`, `(0, 1)`, `(0, κ'_q)`, or `(κ'_p, κ'_q + 1)` realizes all `(k, d)` simultaneously.
