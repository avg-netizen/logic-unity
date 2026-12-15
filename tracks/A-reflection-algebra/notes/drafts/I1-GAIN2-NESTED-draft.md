# I1 gain 2: the depth of a copy head lifts the level index; gain 2 ≥ Γ over F (draft)

2026-12-14 · Claude subagent (Lean), lane "gain 2 lower bound, nested lists below `block`".
Continues A-R1018 (`TransfiniteClosedTypesGain`) and answers its open "levels n ≥ 2"
question on the lower side. Positioned against the level-reach lane (`LevelReach*`,
`I1-LEVEL-REACH-draft.md`). New files only:

* `lean/LogicUnity/CrossRepo/Gain2NestedLevels.lean` (347 lines)
* `lean/LogicUnity/CrossRepo/Gain2NestedDiag.lean` (267 lines)
* `lean/LogicUnity/CrossRepo/Gain2NestedPosition.lean` (78 lines; imports `LevelReach`)

`lake build LogicUnity.CrossRepo.Gain2NestedPosition`: 4,085 jobs, OK. There is no `sorry`,
no `native_decide` and no `decide`. Every reported theorem depends only on
`propext, Classical.choice, Quot.sound`. No existing file was edited.

Grades:
* PROVED means kernel-checked here.
* CONJECTURE means a paper argument, not checked.

Notation:
* f0 α = F_α(0), the closed types of A-R1018.
* vW_f = Mathlib's `veblenWith f`, the Veblen hierarchy over a normal f.

## Outcome against the lane's targets

1. **A lower bound strictly above sup_n Lv_n(0): PROVED.**

       sup_n Lv_n(0) < Γ(f0) ≤ gain 2

   Γ(f0) is the least w with vW_f0(w, 0) = w. The witness is the existing
   Step0-descendant `d 2` of `block`. No new descent was needed. The reason is that
   A-R1018's head chains were **under-counted**, not that a new descendant was found.

2. **General n: PROVED.**

       Gm n 0 ≤ ev(d (n+1)) ≤ gain 2,   sup_n Gm n 0 ≤ gain 2

   Here Gm 0 = id, and Gm (n+1) enumerates the Γ-points over f0 ∘ Gm n.

3. **Position: PROVED for Γ(f0)** (`Gain2NestedPosition.gain2_nested_position`):

       Λ 1 0 < Γ(f0) ≤ Λ 2 0 ≤ towerMinimum 2 < howardThreshold,   Γ(f0) ≤ gain 2

   Λ n 0 is the least epsilon reaching x^(x+n) (level-reach lane, `Λ_isLeast`). So the new
   bound lies between reach levels 1 and 2. CONJECTURE: the whole family, sup_n Gm n 0,
   stays at most the first point closed over Λ 1, which is below Λ 2 0 (§4).

4. **Nested-list descendants:** none was constructed. §3 explains why list nesting is not
   the lever the bound needs (CONJECTURE).

## 1. What A-R1018 left on the table (PROVED)

A copy head with list increment δ at the point x has the stem
`deepStem (δ x) S 0`. A-R1018's `level` used only its depth-0 part, `cp`. That part gives
one Veblen level per head, which is how sup_n Lv_n(0) arose. The depth δ(x) ≥ x
(`δ_ge`) was discarded.

`Gain2NestedLevels` contains the following general laws, for any normal base L0.

* `Lw L0 α`: equal to L0 at α = 0, and to vW_(f0∘L0)(α) otherwise.
* `deriv_Lw`: deriv (f0 ∘ Lw L0 α) = Lw L0 (α+1).
* `Lifts U L`: U lifts type 0 to type L 0, and type L γ to type L(γ+1).
* `lifts_next`: A-R1018's level step, abstracted. Any transformer that dominates the
  (β+1)-fold iterates at points above β is a lifter along deriv (f0 ∘ L).
* `lifts_limit`: at a limit level l, a transformer that dominates one head over each
  member of a cofinal family of lifters is a lifter along Lw L0 l.
  * It rests on `lt_Lw_limit_succ`: vW_l(γ+1) is approached by the vW_α(vW_l(γ)+1),
    for α < l.
* **`deep_lifts`**: if S lifts along Lw L0 α, then deepStem a S 0 lifts along
  Lw L0 (α + ω^a).
  * The proof is by induction on a.
  * At a successor depth, the chain climbs ω^b per head (`chain`).
  * At a limit depth, the sup is approached.
  * `head_le_deep` supplies the domination in both cases.

## 2. The diagonal (PROVED, `Gain2NestedDiag`)

* `Dg L0 = deriv (o ↦ vW_(f0∘L0)(o, 0))` enumerates the Γ-points over f0 ∘ L0.
* **`lifts_diag`**: suppose U lifts along L0, and H h x ≥ X₀(deepStem β U 0 h) x whenever
  β < x. Then H lifts along Dg L0.

  Proof sketch:
  * The iterate sup w of H h is closed over every type Lw L0 (ω^β) 0 with β < w
    (`diag_closed`, via `closedOver_tail` with threshold β).
  * So vW(β, 0) < w for all β < w, and hence vW(w, 0) = w (`diag_point`).
  * For the lift step, τ = Dg γ is fixed by level 1, so one depth-0 head pushes w past τ.
* **`X_lifts`**: X n lifts along Gm n. The hypothesis of `lifts_diag` is exactly
  δ(x) ≥ x > β (`head_le_deep`, `δ_ge`).
* `Gm_le_y`: f0(Gm n 0) ≤ y(n+1). **`Gm_le_ev`**: f0(Gm n 0) ≤ ev(d (n+1)).
  **`Gm_lt_gain`**, `sup_Gm_le_gain`.
* `GammaF0 = Gm 1 0`. Two facts identify it:
  * `GammaF0_fixed`: vW_f0(Γ, 0) = Γ;
  * `GammaF0_least`: Γ is the least such fixed point.
* `Lv_eq_Lw`: A-R1018's Lv n = Lw id n.
* **`sup_Lv_lt_GammaF0`**, which gives **`gain_two_gt_sup_Lv`**.

Corrected table (A-R1018 §3):

| chain | proved here | A-R1018 |
|---|---|---|
| X 0 | type +1 | type +1 |
| X 1 | Γ-points over f0 | Lv 1 |
| X n | Gm n, the n-th iterated Γ | Lv n |

So **A-R1018's CONJECTURE that this family tops out at sup_n Lv_n(0) is refuted.**

## 3. Nested lists (CONJECTURE)

`lifts_diag` needs only δ(x) > β for β < x. So any list increment δ ≥ id already gives
the full diagonal.

A list whose increment is much larger, say δ(x) ≥ Dg(x+1), only adds closure of w under δ.
That is roughly one more Veblen level over the current Gm, and one more *stem* head
(X(n+1)) dominates it.

So nesting units and requests inside a copy head's list, which raises δ, is subsumed by
nesting heads in the stem. The lever beyond sup_n Gm n 0 would be a stem whose *number* of
point-dependent heads depends on the point. No Step0-descendant of `block` with that
property is known. Finding one, or proving that none exists, is the next lower-side
question.

## 4. Position

The level-reach lane proved that A-R1018's level reading is false for n ≥ 2
(`Lv_not_reach`, `Lv_lt_Λ`). The correct reach levels are Λ n (`level_iff`, `Λ_isLeast`),
with sup_n Λ n 0 ≤ towerMinimum 2 < howardThreshold. My earlier row-one reading of Γ(f0)
as "x^(x·2)" rested on the false Lv reading and is **withdrawn**.

PROVED (`Gain2NestedPosition`):
* `vW_deriv_range`: range vW_(deriv f)(o) ⊆ range vW_f(o) for every o. Hence
  vW_f(o) ≤ vW_(deriv f)(o) pointwise (`le_of_range_sub`).
* `gamma_of_closed`: a point w closed over Λ 1 = deriv f0 has D 0 Λ₁ w = vW_(Λ₁)(w, 0) = w,
  hence vW_f0(w, 0) = w. So it is a Γ-point over f0.
* **`GammaF0_le_Λ2`**: Λ 2 0 is closed over Λ 1 (`lift_sub_nextType`), so Γ(f0) ≤ Λ 2 0.
* `Λ1_lt_GammaF0` and **`gain2_nested_position`**.

Reading: Γ(f0) uses only the D 0 (diagonal) component of closure over Λ 1. It sits in
[x^(x+1), x^(x+2)) of the reach test. CONJECTURE: it is at most the least x reaching
x^(x+1) + x^x.

CONJECTURE (agrees with the level-reach lane's §4): every Gm n 0, and so every y(n+1), is
at most nextType(Λ 1)(0) < Λ 2 0.

The reason is the axis of growth:
* `X_lifts` moves types only along TF, the closure types over F₀, at higher and higher
  indices.
* The point-dependent depth adds Veblen and Γ diagonals over f0.
* Closure over Λ 1 needs D i Λ₁ fixed for every i < w. The chains supply only D 0.

**Blocking lemma for the upper placement:** for w closed over Λ 1, w ∈ range Gm n for all
n. This needs D (i+1) = Sx (D i) compared with the iterated Γ enumerations, the same
range-inclusion pattern as `vW_deriv_range` one level up. It was not attempted.

**Nesting and closure over Λ 1 (CONJECTURE).** Nesting inside a copy head's list raises the
increment δ. By §3 that changes only the TF index or Veblen index the chain reaches, not
the base F₀ of the depth hierarchy that X 0 = `deepStem δ Delta 0` draws on through
`lit_delta` and `step_le`.

To reach Λ 2 0, a descendant would need a copy head whose base operator is itself an
enumeration of Λ 1, i.e. a fresh depth hierarchy started over a level-1 point. The `om`/`kf`
moves restart the base at `action 0`, i.e. over F₀, not over the current level. So I
expect no Step0 family built from the c12 chain to pass Λ 2 0. Passing sup_n Λ n 0 or
towerMinimum 2 would need such a base change at every level.

gain 2 vs Λ 2 0, sup_n Λ n 0 and BHO stays open in both directions.
