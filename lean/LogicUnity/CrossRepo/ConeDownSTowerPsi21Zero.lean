import LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Transfinite Base-`Ω₁` `GenHull` Digit Bound,
# Higher-Order `.ask 0` Diagonal Tower, and Unconditional `psiN 2 1 0` (`ε_{Ω₁+1}`)
# Realization in `sValAt p`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStartAt r₀`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero`:

- **Section 1 (Transfinite Base-`Ω₁` Digit Bound, Nested `Ω₁`-Power `GenHull` Modulo Bound,
  and `floorJoin` Diagonalization Below `psiN 2 1 0 = ε_{Ω₁+1}`):**
  Generalizes `ConeDownSTowerAskDiagonal`'s finite-`n` digit bound to all ordinals `β < psiN 2 1 0`
  and all finite nested `ΩN 1`-exponent towers `nestPow bs x`:
  - `mod_omegaN_opow_div_lt`: for every `β < psiN 2 1 0`, epsilon `a < ΩN 1`, and
    `y ∈ GenHull [baseN 2] (fsN 2 0) a`, `(y % ΩN 1 ^ (β + 1)) / ΩN 1 ^ β < a`.
  - `add_omegaN_opow_le_floorJoin`: successor `ΩN 1`-power diagonalization for `floorJoin 2 0 p`
    at every `β < psiN 2 1 0`.
  - `mod_nestPow_lt` & `add_nestPow_le_floorJoin`: for every `bs : List O` and `δ : O` with
    `nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`, `y % nestPow bs (ΩN 1 ^ (δ + 1)) < nestPow bs (ΩN 1 ^ δ * a)`,
    giving nested `ΩN 1`-tower diagonalization in `floorJoin 2 0 p`.
  - `towerΩ` (`towerΩ 0 = ΩN 1`, `towerΩ (k + 1) = ΩN 1 ^ towerΩ k`) with
    `iSup_towerΩ_eq_psiN_two_one_zero : (⨆ k : ℕ, towerΩ k) = psiN 2 1 0`.
- **Section 2 (Higher-Order `.ask 0` Combinator Hierarchy `Op k`, `FamJump k`, and
  Unconditional `ΩN 1 ^ β`, `ΩN 1 ^ ΩN 1`, `towerΩ k`, and `psiN 2 1 0` Lower Bounds in `sValAt p`):**
  Constructs the uniform higher-order operator hierarchy `Op : ℕ → Type` (`Op 0 = Tree (sig 1)`,
  `Op (k + 1) = Op k → Op k`), the `OpLe` pointwise order, transfinite iteration `iterOpN`,
  and `.ask (newSlot (sig 0))` diagonalizer `diagOpN`, proving unconditionally at **every** floor `p : O`:
  - `omegaN_one_opow_le_sValAt`: `ΩN 1 + ΩN 1 ^ β ≤ sValAt p (powTree β)` for every `β < ΩN 1`.
  - `omegaN_one_opow_omegaN_one_le_sValAt`: `ΩN 1 ^ ΩN 1 ≤ sValAt p (towerStep 1 .z)`.
  - `towerΩ_le_sValAt`: `towerΩ k ≤ sValAt p (towerStep k .z)` for every `k : ℕ`.
  - `psiN_two_one_zero_le_sValAt`: `psiN 2 1 0 ≤ sValAt p diagPsi21Zero` for every `p : O`.
  - `aboveSAt_psiN_two_one_zero_nonempty` and `aboveSAt_lt_psiN_two_one_zero_nonempty`:
    breaks the entire `[1, psiN 2 1 0)` eliminated band of `ConeDownSTowerBandElimination` /
    `ConeDownSTowerFloorBypass` with a single explicit `.ask 0` level-1 tree at every floor `p : O`.
- **Section 3 (`R1Calculator` `< ε₀` Kernel Verification & `#print axioms`).**

Honest scope: this module does NOT prove `SStart`, `SStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. Reaching `psiN 2 1 0 = ε_{Ω₁+1}` in `sValAt p` breaks the entire `[1, psiN 2 1 0)`
band, but `psiN 2 1 0` is still strictly below `psiN 2 1 1` and `ΩN 2`, and `SNodesBAt r₀` /
`SNodesTAt r₀` above `psiN 2 1 0` remain open.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMTest
open LogicUnity.CrossRepo.ConeDownLaneSTower
open LogicUnity.CrossRepo.ConeDownSTowerAskObstructions
open LogicUnity.CrossRepo.ConeDownSTowerBandElimination
open LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed
open LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
open LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

/-! ### Section 1: Transfinite Base-`Ω₁` Digit Bound, `nestPow` Modulo Bound, and `towerΩ` -/

section TransfiniteGenHullBounds

private theorem one_le_of_pos {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

private theorem omegaN_one_lt_psiN_two_one_zero : ΩN 1 < psiN 2 1 0 := by
  simpa [baseN] using (psiN_spec 2 1 0).1

private theorem psiN_two_one_zero_E : E (psiN 2 1 0) :=
  psiN_E 2 1 0

private theorem psiN_two_one_zero_lt_omegaN_two : psiN 2 1 0 < ΩN 2 :=
  (psiN_spec 2 1 0).2.1

private theorem omegaN_one_opow_eq (β : O) : ΩN 1 ^ β = ω ^ (ΩN 1 * β) := by
  conv_lhs => rw [← omegaN_succ_E 0]
  rw [← Ordinal.opow_mul]

private theorem omegaN_one_opow_pos (β : O) : (0 : O) < ΩN 1 ^ β := by
  rw [omegaN_one_opow_eq]
  exact opow_pos _ omega0_pos

private theorem omegaN_one_opow_succ (β : O) : ΩN 1 ^ (β + 1) = ΩN 1 ^ β * ΩN 1 := by
  rw [Ordinal.opow_add, Ordinal.opow_one]

private theorem omegaN_one_mul_lt_of_E_gt {b β : O} (hb : E b) (hgt : ΩN 1 < b) (hβ : β < b) :
    ΩN 1 * β < b := by
  have h1 : ΩN 1 ≤ ω ^ ΩN 1 := Ordinal.right_le_opow (ΩN 1) one_lt_omega0
  have h2 : β ≤ ω ^ β := Ordinal.right_le_opow β one_lt_omega0
  calc ΩN 1 * β
      ≤ ω ^ ΩN 1 * ω ^ β := mul_le_mul' h1 h2
    _ = ω ^ (ΩN 1 + β) := (Ordinal.opow_add ..).symm
    _ < b := pow hb (plus hb hgt hβ)

private theorem omegaN_one_opow_lt_of_E_gt {b β : O} (hb : E b) (hgt : ΩN 1 < b) (hβ : β < b) :
    ΩN 1 ^ β < b := by
  rw [omegaN_one_opow_eq]
  exact pow hb (omegaN_one_mul_lt_of_E_gt hb hgt hβ)

private theorem omegaN_one_opow_dvd_of_E_gt {b β : O} (hb : E b) (hgt : ΩN 1 < b) (hβ : β < b) :
    ΩN 1 ^ β ∣ b := by
  have hle : ΩN 1 * β ≤ b := (omegaN_one_mul_lt_of_E_gt hb hgt hβ).le
  refine ⟨ω ^ (b - ΩN 1 * β), ?_⟩
  calc b = ω ^ b := hb.symm
    _ = ω ^ (ΩN 1 * β + (b - ΩN 1 * β)) := by rw [Ordinal.add_sub_cancel_of_le hle]
    _ = ω ^ (ΩN 1 * β) * ω ^ (b - ΩN 1 * β) := Ordinal.opow_add ..
    _ = ΩN 1 ^ β * ω ^ (b - ΩN 1 * β) := by rw [← omegaN_one_opow_eq]

private theorem add_omegaN_one_opow_eq (β : O) {x : O} (hx : x < ΩN 1 ^ β) :
    x + ΩN 1 ^ β = ΩN 1 ^ β := by
  rw [omegaN_one_opow_eq] at hx ⊢
  exact add_omega0_opow hx

private theorem add_lt_omegaN_one_opow (β : O) {x y : O}
    (hx : x < ΩN 1 ^ β) (hy : y < ΩN 1 ^ β) :
    x + y < ΩN 1 ^ β := by
  rw [omegaN_one_opow_eq] at hx hy ⊢
  exact Ordinal.isPrincipal_add_omega0_opow (ΩN 1 * β) hx hy

private theorem add_mod_omegaN_one_opow (β : O) (x y : O) :
    (x + y) % ΩN 1 ^ β =
      if y / ΩN 1 ^ β = 0 then x % ΩN 1 ^ β + y % ΩN 1 ^ β
      else y % ΩN 1 ^ β := by
  set M : O := ΩN 1 ^ β
  have hMpos : (0 : O) < M := omegaN_one_opow_pos β
  have hx_eq : x = M * (x / M) + x % M := (Ordinal.div_add_mod ..).symm
  have hy_eq : y = M * (y / M) + y % M := (Ordinal.div_add_mod ..).symm
  split_ifs with hq0
  · have hyr : y = y % M := by conv_lhs => rw [hy_eq, hq0, mul_zero, zero_add]
    have hsum : x % M + y % M < M :=
      add_lt_omegaN_one_opow β (Ordinal.mod_lt x hMpos.ne') (Ordinal.mod_lt y hMpos.ne')
    have hxy : x + y = M * (x / M) + (x % M + y % M) := by
      conv_lhs => rw [hx_eq, hyr, add_assoc]
    rw [hxy, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hsum]
  · have hqpos : 0 < y / M := pos_iff_ne_zero.mpr hq0
    have hq1 : (1 : O) ≤ y / M := one_le_of_pos hqpos
    have hM_add : x % M + M * (y / M) = M * (y / M) := by
      calc x % M + M * (y / M)
          = x % M + M * (1 + (y / M - 1)) := by rw [Ordinal.add_sub_cancel_of_le hq1]
        _ = (x % M + M) + M * (y / M - 1) := by rw [mul_add, mul_one, add_assoc]
        _ = M + M * (y / M - 1) := by rw [add_omegaN_one_opow_eq β (Ordinal.mod_lt x hMpos.ne')]
        _ = M * (1 + (y / M - 1)) := by rw [mul_add, mul_one]
        _ = M * (y / M) := by rw [Ordinal.add_sub_cancel_of_le hq1]
    have hxy : x + y = M * (x / M + y / M) + y % M := by
      calc x + y
          = M * (x / M) + ((x % M + M * (y / M)) + y % M) := by
            conv_lhs => rw [hx_eq, hy_eq]
            rw [add_assoc, add_assoc, ← add_assoc (x % M)]
        _ = M * (x / M) + (M * (y / M) + y % M) := by rw [hM_add]
        _ = M * (x / M + y / M) + y % M := by rw [mul_add, add_assoc]
    rw [hxy, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.mod_lt y hMpos.ne')]

private theorem add_div_omegaN_one_opow (β : O) (x y : O) :
    (x + y) / ΩN 1 ^ β =
      if y / ΩN 1 ^ β = 0 then x / ΩN 1 ^ β
      else x / ΩN 1 ^ β + y / ΩN 1 ^ β := by
  set M : O := ΩN 1 ^ β
  have hMpos : (0 : O) < M := omegaN_one_opow_pos β
  have hx_eq : x = M * (x / M) + x % M := (Ordinal.div_add_mod ..).symm
  have hy_eq : y = M * (y / M) + y % M := (Ordinal.div_add_mod ..).symm
  split_ifs with hq0
  · have hyr : y = y % M := by conv_lhs => rw [hy_eq, hq0, mul_zero, zero_add]
    have hsum : x % M + y % M < M :=
      add_lt_omegaN_one_opow β (Ordinal.mod_lt x hMpos.ne') (Ordinal.mod_lt y hMpos.ne')
    have hxy : x + y = M * (x / M) + (x % M + y % M) := by
      conv_lhs => rw [hx_eq, hyr, add_assoc]
    rw [hxy, Ordinal.mul_add_div _ hMpos.ne', Ordinal.div_eq_zero_of_lt hsum, add_zero]
  · have hqpos : 0 < y / M := pos_iff_ne_zero.mpr hq0
    have hq1 : (1 : O) ≤ y / M := one_le_of_pos hqpos
    have hM_add : x % M + M * (y / M) = M * (y / M) := by
      calc x % M + M * (y / M)
          = x % M + M * (1 + (y / M - 1)) := by rw [Ordinal.add_sub_cancel_of_le hq1]
        _ = (x % M + M) + M * (y / M - 1) := by rw [mul_add, mul_one, add_assoc]
        _ = M + M * (y / M - 1) := by rw [add_omegaN_one_opow_eq β (Ordinal.mod_lt x hMpos.ne')]
        _ = M * (1 + (y / M - 1)) := by rw [mul_add, mul_one]
        _ = M * (y / M) := by rw [Ordinal.add_sub_cancel_of_le hq1]
    have hxy : x + y = M * (x / M + y / M) + y % M := by
      calc x + y
          = M * (x / M) + ((x % M + M * (y / M)) + y % M) := by
            conv_lhs => rw [hx_eq, hy_eq]
            rw [add_assoc, add_assoc, ← add_assoc (x % M)]
        _ = M * (x / M) + (M * (y / M) + y % M) := by rw [hM_add]
        _ = M * (x / M + y / M) + y % M := by rw [mul_add, add_assoc]
    rw [hxy, Ordinal.mul_add_div _ hMpos.ne',
      Ordinal.div_eq_zero_of_lt (Ordinal.mod_lt y hMpos.ne'), add_zero]

private theorem le_add_mod_omegaN_one_opow (β : O) {D z : O}
    (hz : z < D + ΩN 1 ^ β) :
    z ≤ D + z % ΩN 1 ^ β := by
  set M : O := ΩN 1 ^ β
  have hMpos : (0 : O) < M := omegaN_one_opow_pos β
  have hD_eq : D = M * (D / M) + D % M := (Ordinal.div_add_mod ..).symm
  have hDM : D + M = M * (D / M + 1) := by
    calc D + M = M * (D / M) + (D % M + M) := by conv_lhs => rw [hD_eq, add_assoc]
      _ = M * (D / M) + M := by rw [add_omegaN_one_opow_eq β (Ordinal.mod_lt D hMpos.ne')]
      _ = M * (D / M + 1) := by rw [mul_add, mul_one]
  have hz_div : z / M ≤ D / M := by
    by_contra h
    push Not at h
    have h1 : D / M + 1 ≤ z / M := Order.add_one_le_of_lt h
    have h2 : D + M ≤ z := by
      calc D + M = M * (D / M + 1) := hDM
        _ ≤ M * (z / M) := mul_le_mul_right h1 M
        _ ≤ M * (z / M) + z % M := le_self_add
        _ = z := Ordinal.div_add_mod ..
    exact hz.not_ge h2
  calc z = M * (z / M) + z % M := (Ordinal.div_add_mod ..).symm
    _ ≤ M * (D / M) + z % M := add_le_add (mul_le_mul_right hz_div M) le_rfl
    _ ≤ (M * (D / M) + D % M) + z % M := add_le_add le_self_add le_rfl
    _ = D + z % M := by rw [← hD_eq]

/-- **Transfinite base-`Ω₁` digit bound in `GenHull [baseN 2] (fsN 2 0) a`:**
for every ordinal `β < psiN 2 1 0`, every epsilon `a < ΩN 1`, and every
`y ∈ GenHull [baseN 2] (fsN 2 0) a`, the `β`-th base-`Ω₁` digit
`(y % ΩN 1 ^ (β + 1)) / ΩN 1 ^ β` is strictly below `a`. -/
theorem mod_omegaN_opow_div_lt {β a y : O} (hβ : β < psiN 2 1 0)
    (ha : E a) (ha_lt : a < ΩN 1) (hy : GenHull [baseN 2] (fsN 2 0) a y) :
    (y % ΩN 1 ^ (β + 1)) / ΩN 1 ^ β < a := by
  set M : O := ΩN 1 ^ (β + 1)
  set B : O := ΩN 1 ^ β
  have hBpos : (0 : O) < B := omegaN_one_opow_pos β
  have hβ1_lt : β + 1 < psiN 2 1 0 := plus psiN_two_one_zero_E hβ (big psiN_two_one_zero_E)
  induction hy with
  | @old z hz =>
    have h1_le : (1 : O) ≤ β + 1 := one_le_of_pos (Order.lt_add_one_iff.mpr (zero_le (a := β)))
    have hzM : z < M := by
      calc z < a := hz
        _ < ΩN 1 := ha_lt
        _ = ΩN 1 ^ (1 : O) := by rw [Ordinal.opow_one]
        _ ≤ M := Ordinal.opow_le_opow_right (omegaN_pos 1) h1_le
    rw [Ordinal.mod_eq_of_lt hzM]
    rcases eq_zero_or_pos β with rfl | hβpos
    · simpa [B] using hz
    · have hzB : z < B := by
        calc z < a := hz
          _ < ΩN 1 := ha_lt
          _ = ΩN 1 ^ (1 : O) := by rw [Ordinal.opow_one]
          _ ≤ B := Ordinal.opow_le_opow_right (omegaN_pos 1) (one_le_of_pos hβpos)
      rw [Ordinal.div_eq_zero_of_lt hzB]
      exact ep ha
  | @c c hc =>
    have hc_eq : c = ΩN 2 := by
      simp only [List.mem_singleton, baseN] at hc
      exact hc
    have hβ1_lt2 : β + 1 < ΩN 2 := hβ1_lt.trans psiN_two_one_zero_lt_omegaN_two
    rw [hc_eq, Ordinal.mod_eq_zero_of_dvd
      (omegaN_one_opow_dvd_of_E_gt (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2)) hβ1_lt2),
      Ordinal.zero_div]
    exact ep ha
  | @app f x hf _ _ =>
    have hf_eq : f = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hf
      exact hf
    have hE : E (f x) := (fsN_E_and_ge (N := 2) (k := 0) (by omega) hf x).1
    have hgt : ΩN 1 < f x := by
      rw [hf_eq]
      exact (psiN_spec 2 1 x).1
    have hβ1_ltf : β + 1 < f x :=
      hβ1_lt.trans_le (psiN_two_one_zero_le_of_E_gt_omegaN_one hE hgt)
    rw [Ordinal.mod_eq_zero_of_dvd (omegaN_one_opow_dvd_of_E_gt hE hgt hβ1_ltf), Ordinal.zero_div]
    exact ep ha
  | @exp x hx _ =>
    rcases le_or_gt (ΩN 1 * (β + 1)) x with hge | hlt
    · have hdiv : M ∣ ω ^ x := by
        refine ⟨ω ^ (x - ΩN 1 * (β + 1)), ?_⟩
        calc ω ^ x = ω ^ (ΩN 1 * (β + 1) + (x - ΩN 1 * (β + 1))) := by
              rw [Ordinal.add_sub_cancel_of_le hge]
          _ = ω ^ (ΩN 1 * (β + 1)) * ω ^ (x - ΩN 1 * (β + 1)) := Ordinal.opow_add ..
          _ = M * ω ^ (x - ΩN 1 * (β + 1)) := by rw [← omegaN_one_opow_eq]
      rw [Ordinal.mod_eq_zero_of_dvd hdiv, Ordinal.zero_div]
      exact ep ha
    · rcases lt_or_ge x (ΩN 1 * β) with hltB | hgeB
      · have hxB : ω ^ x < B := by
          rw [show B = ω ^ (ΩN 1 * β) from omegaN_one_opow_eq β]
          exact (isNormal_opow one_lt_omega0).strictMono hltB
        have hxM : ω ^ x < M := by
          rw [show M = ω ^ (ΩN 1 * (β + 1)) from omegaN_one_opow_eq (β + 1)]
          exact (isNormal_opow one_lt_omega0).strictMono hlt
        rw [Ordinal.mod_eq_of_lt hxM, Ordinal.div_eq_zero_of_lt hxB]
        exact ep ha
      · set r : O := x - ΩN 1 * β
        have hx_eq : x = ΩN 1 * β + r := (Ordinal.add_sub_cancel_of_le hgeB).symm
        have hr_lt_Ω1 : r < ΩN 1 := by
          by_contra h
          push Not at h
          have h1 : ΩN 1 * (β + 1) ≤ x := by
            rw [mul_add, mul_one, hx_eq]
            exact add_le_add le_rfl h
          exact hlt.not_ge h1
        have hr_mod : r = x % ΩN 1 := by
          rw [hx_eq, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr_lt_Ω1]
        have hr_lt_a : r < a := by
          rw [hr_mod]
          exact mod_omegaN_lt (N := 2) (k := 0) (by omega) ha ha_lt hx
        have hpow_a : ω ^ r < a := pow ha hr_lt_a
        have hωx_eq : ω ^ x = B * ω ^ r := by
          rw [hx_eq, Ordinal.opow_add, ← omegaN_one_opow_eq β]
        have hωx_lt_M : ω ^ x < M := by
          rw [hωx_eq, show M = B * ΩN 1 from omegaN_one_opow_succ β]
          exact (isNormal_mul_right hBpos).strictMono (hpow_a.trans ha_lt)
        rw [Ordinal.mod_eq_of_lt hωx_lt_M, hωx_eq, Ordinal.mul_div_cancel _ hBpos.ne']
        exact hpow_a
  | @add x y _ _ ihx ihy =>
    rw [add_mod_omegaN_one_opow (β + 1) x y]
    split_ifs with hq0
    · rw [add_div_omegaN_one_opow β (x % M) (y % M)]
      split_ifs
      · exact ihx
      · exact plus ha ihx ihy
    · exact ihy

/-- **Transfinite successor `ΩN 1`-power diagonalization for `floorJoin 2 0 p`:**
for every `β < psiN 2 1 0`, if `D + ΩN 1 ^ (β + 1) < ΩN 2` and
`∀ q, p ≤ q → q < ΩN 1 → D + ΩN 1 ^ β * q ≤ f q`, then
`D + ΩN 1 ^ (β + 1) ≤ floorJoin 2 0 p f`. -/
theorem add_omegaN_opow_le_floorJoin {β p D : O} {f : O → O}
    (hβ : β < psiN 2 1 0) (hD : D + ΩN 1 ^ (β + 1) < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 → D + ΩN 1 ^ β * q ≤ f q) :
    D + ΩN 1 ^ (β + 1) ≤ floorJoin 2 0 p f := by
  set M : O := ΩN 1 ^ (β + 1)
  set B : O := ΩN 1 ^ β
  have hBpos : (0 : O) < B := omegaN_one_opow_pos β
  refine le_floorJoin ⟨hD, fun a ea pa ha_lt z hz hc => ?_⟩
  rcases lt_or_ge z D with hzD | _
  · refine ⟨p, pa, ?_⟩
    calc z < D := hzD
      _ ≤ D + B * p := le_self_add
      _ ≤ f p := hf p le_rfl (pa.trans ha_lt)
  · have hdig : (z % M) / B < a := mod_omegaN_opow_div_lt hβ ea ha_lt hc
    have hq0_lt_a : (z % M) / B + 1 < a := plus ea hdig (big ea)
    let q : O := max p ((z % M) / B + 1)
    have hq_lt_a : q < a := max_lt pa hq0_lt_a
    have hq_lt_Ω1 : q < ΩN 1 := hq_lt_a.trans ha_lt
    refine ⟨q, hq_lt_a, ?_⟩
    have hzm_lt : z % M < B * q := by
      calc z % M = B * ((z % M) / B) + (z % M) % B := (Ordinal.div_add_mod ..).symm
        _ < B * ((z % M) / B) + B :=
          (isNormal_add_right (B * ((z % M) / B))).strictMono (Ordinal.mod_lt _ hBpos.ne')
        _ = B * ((z % M) / B + 1) := by rw [mul_add, mul_one]
        _ ≤ B * q := mul_le_mul_right (le_max_right _ _) B
    have hle : z ≤ D + z % M := le_add_mod_omegaN_one_opow (β + 1) hz
    calc z ≤ D + z % M := hle
      _ < D + B * q := (isNormal_add_right D).strictMono hzm_lt
      _ ≤ f q := hf q (le_max_left _ _) hq_lt_Ω1

/-- Nested `ΩN 1`-exponentiation along a list of base shifts `bs : List O`:
`nestPow [] x = x`, `nestPow (β :: bs) x = ΩN 1 ^ (β + nestPow bs x)`. -/
noncomputable def nestPow : List O → O → O
  | [], x => x
  | β :: bs, x => ΩN 1 ^ (β + nestPow bs x)

private theorem nestPow_strictMono (bs : List O) : StrictMono (nestPow bs) := by
  induction bs with
  | nil => exact fun _ _ h => h
  | cons β bs ih =>
    intro x y hxy
    exact (isNormal_opow (big (omegaN_succ_E 0))).strictMono
      ((isNormal_add_right β).strictMono (ih hxy))

private theorem nestPow_isNormal (bs : List O) : Order.IsNormal (nestPow bs) := by
  induction bs with
  | nil =>
    exact Order.IsNormal.id
  | cons β bs ih =>
    exact ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp ih

private theorem nestPow_eq_opow (bs : List O) (x : O) (hx : ∃ γ : O, x = ΩN 1 ^ γ) :
    ∃ γ : O, nestPow bs x = ΩN 1 ^ γ := by
  cases bs with
  | nil => exact hx
  | cons β bs => exact ⟨β + nestPow bs x, rfl⟩

private theorem nestPow_pos (bs : List O) {x : O} (hx : 0 < x) : 0 < nestPow bs x := by
  cases bs with
  | nil => exact hx
  | cons β bs => exact omegaN_one_opow_pos _

private theorem le_nestPow (bs : List O) (x : O) : x ≤ nestPow bs x := by
  induction bs with
  | nil => exact le_rfl
  | cons β bs ih =>
    exact ih.trans (le_add_self.trans (Ordinal.right_le_opow _ (big (omegaN_succ_E 0))))

private theorem omegaN_one_mul_nestPow (bs : List O) (δ : O) :
    ∃ bs' : List O, ∃ δ' : O,
      bs'.length = bs.length ∧
      (∀ x, ΩN 1 * nestPow bs (ΩN 1 ^ δ * x) = nestPow bs' (ΩN 1 ^ δ' * x)) ∧
      ΩN 1 * nestPow bs (ΩN 1 ^ (δ + 1)) = nestPow bs' (ΩN 1 ^ (δ' + 1)) := by
  cases bs with
  | nil =>
    refine ⟨[], 1 + δ, rfl, fun x => ?_, ?_⟩
    · simp only [nestPow]
      rw [← mul_assoc]
      congr 1
      calc ΩN 1 * ΩN 1 ^ δ = ΩN 1 ^ (1 : O) * ΩN 1 ^ δ := by rw [Ordinal.opow_one]
        _ = ΩN 1 ^ (1 + δ) := (Ordinal.opow_add ..).symm
    · simp only [nestPow]
      calc ΩN 1 * ΩN 1 ^ (δ + 1) = ΩN 1 ^ (1 : O) * ΩN 1 ^ (δ + 1) := by rw [Ordinal.opow_one]
        _ = ΩN 1 ^ (1 + (δ + 1)) := (Ordinal.opow_add ..).symm
        _ = ΩN 1 ^ (1 + δ + 1) := by rw [add_assoc]
  | cons β bs =>
    refine ⟨(1 + β) :: bs, δ, rfl, fun x => ?_, ?_⟩
    · simp only [nestPow]
      calc ΩN 1 * ΩN 1 ^ (β + nestPow bs (ΩN 1 ^ δ * x))
          = ΩN 1 ^ (1 : O) * ΩN 1 ^ (β + nestPow bs (ΩN 1 ^ δ * x)) := by rw [Ordinal.opow_one]
        _ = ΩN 1 ^ (1 + (β + nestPow bs (ΩN 1 ^ δ * x))) := (Ordinal.opow_add ..).symm
        _ = ΩN 1 ^ (1 + β + nestPow bs (ΩN 1 ^ δ * x)) := by rw [add_assoc]
    · simp only [nestPow]
      calc ΩN 1 * ΩN 1 ^ (β + nestPow bs (ΩN 1 ^ (δ + 1)))
          = ΩN 1 ^ (1 : O) * ΩN 1 ^ (β + nestPow bs (ΩN 1 ^ (δ + 1))) := by rw [Ordinal.opow_one]
        _ = ΩN 1 ^ (1 + (β + nestPow bs (ΩN 1 ^ (δ + 1)))) := (Ordinal.opow_add ..).symm
        _ = ΩN 1 ^ (1 + β + nestPow bs (ΩN 1 ^ (δ + 1))) := by rw [add_assoc]

/-- **Nested `ΩN 1`-power modulo bound in `GenHull [baseN 2] (fsN 2 0) a`:**
for every `bs : List O`, `δ : O` with `nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`,
every epsilon `a < ΩN 1`, and every `y ∈ GenHull [baseN 2] (fsN 2 0) a`,
`y % nestPow bs (ΩN 1 ^ (δ + 1)) < nestPow bs (ΩN 1 ^ δ * a)`. -/
theorem mod_nestPow_lt :
    ∀ (bs : List O) {δ a y : O},
      nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 →
      E a → a < ΩN 1 →
      GenHull [baseN 2] (fsN 2 0) a y →
      y % nestPow bs (ΩN 1 ^ (δ + 1)) < nestPow bs (ΩN 1 ^ δ * a) := by
  intro bs
  -- Induct on bs.length so we can apply IH to shifted bs' of the same length
  suffices ∀ n (bs : List O), bs.length = n → ∀ {δ a y : O},
      nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 →
      E a → a < ΩN 1 →
      GenHull [baseN 2] (fsN 2 0) a y →
      y % nestPow bs (ΩN 1 ^ (δ + 1)) < nestPow bs (ΩN 1 ^ δ * a) from
    fun {δ a y} hlt ha ha_lt hy => this bs.length bs rfl hlt ha ha_lt hy
  intro n
  induction n with
  | zero =>
    intro bs hlen δ a y hlt ha ha_lt hy
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hbs
    simp only [nestPow] at hlt ⊢
    have hδ_lt : δ < psiN 2 1 0 :=
      (lt_add_one δ).trans ((Ordinal.right_le_opow (δ + 1) (big (omegaN_succ_E 0))).trans_lt hlt)
    have hdig := mod_omegaN_opow_div_lt hδ_lt ha ha_lt hy
    have hBpos : (0 : O) < ΩN 1 ^ δ := omegaN_one_opow_pos δ
    calc y % ΩN 1 ^ (δ + 1)
        = ΩN 1 ^ δ * ((y % ΩN 1 ^ (δ + 1)) / ΩN 1 ^ δ) + (y % ΩN 1 ^ (δ + 1)) % ΩN 1 ^ δ :=
          (Ordinal.div_add_mod ..).symm
      _ < ΩN 1 ^ δ * ((y % ΩN 1 ^ (δ + 1)) / ΩN 1 ^ δ) + ΩN 1 ^ δ :=
          (isNormal_add_right _).strictMono (Ordinal.mod_lt _ hBpos.ne')
      _ = ΩN 1 ^ δ * ((y % ΩN 1 ^ (δ + 1)) / ΩN 1 ^ δ + 1) := by rw [mul_add, mul_one]
      _ < ΩN 1 ^ δ * a := (isNormal_mul_right hBpos).strictMono (plus ha hdig (big ha))
  | succ n ih =>
    intro bs hlen δ a y hlt ha ha_lt hy
    cases bs with
    | nil => simp at hlen
    | cons β bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      set γM : O := β + nestPow bs (ΩN 1 ^ (δ + 1))
      set γA : O := β + nestPow bs (ΩN 1 ^ δ * a)
      set M : O := ΩN 1 ^ γM
      set A : O := ΩN 1 ^ γA
      have hM_eq : nestPow (β :: bs) (ΩN 1 ^ (δ + 1)) = M := rfl
      have hA_eq : nestPow (β :: bs) (ΩN 1 ^ δ * a) = A := rfl
      rw [hM_eq, hA_eq]
      have hA_lt_M : A < M := by
        apply nestPow_strictMono (β :: bs)
        rw [omegaN_one_opow_succ]
        exact (isNormal_mul_right (omegaN_one_opow_pos δ)).strictMono ha_lt
      have hγM_lt : γM < psiN 2 1 0 :=
        (Ordinal.right_le_opow γM (big (omegaN_succ_E 0))).trans_lt hlt
      have hγA_pos : (0 : O) < γA := by
        have h1 : 0 < ΩN 1 ^ δ * a := mul_pos (omegaN_one_opow_pos δ) (ep ha)
        exact (nestPow_pos bs h1).trans_le le_add_self
      obtain ⟨bs', δ', hbs'_len, hbs'_x, hbs'_M⟩ := omegaN_one_mul_nestPow bs δ
      have hinner_lt : nestPow bs' (ΩN 1 ^ (δ' + 1)) < psiN 2 1 0 := by
        rw [← hbs'_M]
        exact omegaN_one_mul_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (le_add_self.trans_lt hγM_lt)
      induction hy with
      | @old z hz =>
        have hzA : z < A := by
          calc z < a := hz
            _ < ΩN 1 := ha_lt
            _ = ΩN 1 ^ (1 : O) := by rw [Ordinal.opow_one]
            _ ≤ A := Ordinal.opow_le_opow_right (omegaN_pos 1) (one_le_of_pos hγA_pos)
        rw [Ordinal.mod_eq_of_lt (hzA.trans hA_lt_M)]
        exact hzA
      | @c c hc =>
        have hc_eq : c = ΩN 2 := by
          simp only [List.mem_singleton, baseN] at hc
          exact hc
        rw [hc_eq, Ordinal.mod_eq_zero_of_dvd
          (omegaN_one_opow_dvd_of_E_gt (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2))
            (hγM_lt.trans psiN_two_one_zero_lt_omegaN_two))]
        exact omegaN_one_opow_pos γA
      | @app f x hf _ _ =>
        have hf_eq : f = psiN 2 1 := by
          simp only [fsN, psiStack, List.mem_singleton] at hf
          exact hf
        have hE : E (f x) := (fsN_E_and_ge (N := 2) (k := 0) (by omega) hf x).1
        have hgt : ΩN 1 < f x := by
          rw [hf_eq]
          exact (psiN_spec 2 1 x).1
        have hγM_ltf : γM < f x :=
          hγM_lt.trans_le (psiN_two_one_zero_le_of_E_gt_omegaN_one hE hgt)
        rw [Ordinal.mod_eq_zero_of_dvd (omegaN_one_opow_dvd_of_E_gt hE hgt hγM_ltf)]
        exact omegaN_one_opow_pos γA
      | @exp x hx _ =>
        rcases le_or_gt (ΩN 1 * γM) x with hge | hlt_x
        · have hdiv : M ∣ ω ^ x := by
            refine ⟨ω ^ (x - ΩN 1 * γM), ?_⟩
            calc ω ^ x = ω ^ (ΩN 1 * γM + (x - ΩN 1 * γM)) := by
                  rw [Ordinal.add_sub_cancel_of_le hge]
              _ = ω ^ (ΩN 1 * γM) * ω ^ (x - ΩN 1 * γM) := Ordinal.opow_add ..
              _ = M * ω ^ (x - ΩN 1 * γM) := by rw [← omegaN_one_opow_eq]
          rw [Ordinal.mod_eq_zero_of_dvd hdiv]
          exact omegaN_one_opow_pos γA
        · have hlt_x' : x < ΩN 1 * β + nestPow bs' (ΩN 1 ^ (δ' + 1)) := by
            rw [← hbs'_M, ← mul_add]
            exact hlt_x
          obtain ⟨γ', hγ'⟩ := nestPow_eq_opow bs' (ΩN 1 ^ (δ' + 1)) ⟨δ' + 1, rfl⟩
          have hx_le : x ≤ ΩN 1 * β + x % nestPow bs' (ΩN 1 ^ (δ' + 1)) := by
            rw [hγ'] at hlt_x' ⊢
            exact le_add_mod_omegaN_one_opow γ' hlt_x'
          have hmod_lt : x % nestPow bs' (ΩN 1 ^ (δ' + 1)) < nestPow bs' (ΩN 1 ^ δ' * a) :=
            ih bs' (hbs'_len.trans hlen) hinner_lt ha ha_lt hx
          have hx_lt_A : x < ΩN 1 * γA := by
            calc x ≤ ΩN 1 * β + x % nestPow bs' (ΩN 1 ^ (δ' + 1)) := hx_le
              _ < ΩN 1 * β + nestPow bs' (ΩN 1 ^ δ' * a) :=
                  (isNormal_add_right _).strictMono hmod_lt
              _ = ΩN 1 * β + ΩN 1 * nestPow bs (ΩN 1 ^ δ * a) := by rw [hbs'_x a]
              _ = ΩN 1 * γA := (mul_add ..).symm
          have hωx_lt_A : ω ^ x < A := by
            rw [show A = ω ^ (ΩN 1 * γA) from omegaN_one_opow_eq γA]
            exact (isNormal_opow one_lt_omega0).strictMono hx_lt_A
          rw [Ordinal.mod_eq_of_lt (hωx_lt_A.trans hA_lt_M)]
          exact hωx_lt_A
      | @add x y _ _ ihx ihy =>
        rw [add_mod_omegaN_one_opow γM x y]
        split_ifs
        · exact add_lt_omegaN_one_opow γA ihx ihy
        · exact ihy

/-- **Nested `ΩN 1`-power diagonalization for `floorJoin 2 0 p`:**
for every `bs : List O` and `δ : O` with `nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`,
if `D + nestPow bs (ΩN 1 ^ (δ + 1)) < ΩN 2` and
`∀ q, p ≤ q → q < ΩN 1 → D + nestPow bs (ΩN 1 ^ δ * q) ≤ f q`, then
`D + nestPow bs (ΩN 1 ^ (δ + 1)) ≤ floorJoin 2 0 p f`. -/
theorem add_nestPow_le_floorJoin (bs : List O) {δ p D : O} {f : O → O}
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hD : D + nestPow bs (ΩN 1 ^ (δ + 1)) < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 → D + nestPow bs (ΩN 1 ^ δ * q) ≤ f q) :
    D + nestPow bs (ΩN 1 ^ (δ + 1)) ≤ floorJoin 2 0 p f := by
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  obtain ⟨γM, hγM⟩ := nestPow_eq_opow bs (ΩN 1 ^ (δ + 1)) ⟨δ + 1, rfl⟩
  refine le_floorJoin ⟨hD, fun a ea pa ha_lt z hz hc => ?_⟩
  rcases lt_or_ge z D with hzD | _
  · refine ⟨p, pa, ?_⟩
    calc z < D := hzD
      _ ≤ D + nestPow bs (ΩN 1 ^ δ * p) := le_self_add
      _ ≤ f p := hf p le_rfl (pa.trans ha_lt)
  · have hmod : z % M < nestPow bs (ΩN 1 ^ δ * a) := mod_nestPow_lt bs hM_lt ea ha_lt hc
    have hnorm : Order.IsNormal (fun q => nestPow bs (ΩN 1 ^ δ * q)) :=
      (nestPow_isNormal bs).comp (isNormal_mul_right (omegaN_one_opow_pos δ))
    have hlim_a : Order.IsSuccLimit a := by
      have hpos : 0 < a := ep ea
      refine ⟨not_isMin_of_lt hpos, Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr ?_⟩
      refine ⟨ω ^ (a - 1), ?_⟩
      have h1a : (1 : O) ≤ a := one_le_of_pos hpos
      calc a = ω ^ a := ea.symm
        _ = ω ^ (1 + (a - 1)) := by rw [Ordinal.add_sub_cancel_of_le h1a]
        _ = ω ^ (1 : O) * ω ^ (a - 1) := Ordinal.opow_add ..
        _ = ω * ω ^ (a - 1) := by rw [Ordinal.opow_one]
    obtain ⟨q₀, hq₀_lt, hq₀_gt⟩ := O11Gain2.pre hnorm hlim_a.pos hmod
    let q : O := max p (q₀ + 1)
    have hq_lt_a : q < a := max_lt pa (hlim_a.succ_lt hq₀_lt)
    have hq_lt_Ω1 : q < ΩN 1 := hq_lt_a.trans ha_lt
    refine ⟨q, hq_lt_a, ?_⟩
    have hzm_lt : z % M < nestPow bs (ΩN 1 ^ δ * q) :=
      hq₀_gt q ((lt_add_one q₀).trans_le (le_max_right _ _))
    have hM_eq : M = ΩN 1 ^ γM := hγM
    have hle : z ≤ D + z % M := by
      rw [hM_eq] at hz ⊢
      exact le_add_mod_omegaN_one_opow γM hz
    calc z ≤ D + z % M := hle
      _ < D + nestPow bs (ΩN 1 ^ δ * q) := (isNormal_add_right D).strictMono hzm_lt
      _ ≤ f q := hf q (le_max_left _ _) hq_lt_Ω1

/-- Finite `Ω₁`-exponent tower: `towerΩ 0 = ΩN 1`, `towerΩ (k + 1) = ΩN 1 ^ (towerΩ k)`. -/
noncomputable def towerΩ : ℕ → O
  | 0 => ΩN 1
  | k + 1 => ΩN 1 ^ towerΩ k

theorem towerΩ_lt_psiN_two_one_zero (k : ℕ) : towerΩ k < psiN 2 1 0 := by
  induction k with
  | zero => exact omegaN_one_lt_psiN_two_one_zero
  | succ k ih =>
    exact omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero ih

theorem towerΩ_strictMono : StrictMono towerΩ := by
  have hstep : ∀ k, towerΩ k < towerΩ (k + 1) := by
    intro k
    have h1 : (1 : O) < ΩN 1 := big (omegaN_succ_E 0)
    induction k with
    | zero =>
      simpa [towerΩ] using (isNormal_opow h1).strictMono h1
    | succ k ih =>
      exact (isNormal_opow h1).strictMono ih
  exact strictMono_nat_of_lt_succ hstep

private theorem le_iSup_of_isNormal {g : O → O} (hg : Order.IsNormal g) (u : ℕ → O) :
    g (⨆ n : ℕ, u n) ≤ ⨆ n : ℕ, g (u n) := by
  by_cases h : ∃ n : ℕ, ⨆ k : ℕ, u k ≤ u n
  · obtain ⟨n, hn⟩ := h
    exact (hg.monotone hn).trans (Ordinal.le_iSup (fun k => g (u k)) n)
  · push Not at h
    set L : O := ⨆ k : ℕ, u k
    have hL_pos : 0 < L := (zero_le (a := u 0)).trans_lt (h 0)
    have hL_lim : Order.IsSuccLimit L := by
      refine ⟨not_isMin_of_lt hL_pos, fun b hb => ?_⟩
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hb.1
      exact hb.2 (lt_add_one b) ((Order.add_one_le_of_lt hn).trans_lt (h n))
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy, hby⟩ := O11Gain2.pre hg hL_lim.pos hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
    exact (hby (u n) hn).not_ge (Ordinal.le_iSup (fun k => g (u k)) n)

/-- **Exact identification of `psiN 2 1 0 = ε_{Ω₁+1}` as the supremum of `towerΩ k`.** -/
theorem iSup_towerΩ_eq_psiN_two_one_zero :
    (⨆ k : ℕ, towerΩ k) = psiN 2 1 0 := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun k => (towerΩ_lt_psiN_two_one_zero k).le
  · apply psiN_two_one_zero_le_of_E_gt_omegaN_one
    · -- E (⨆ k, towerΩ k)
      apply le_antisymm
      · calc ω ^ (⨆ k : ℕ, towerΩ k)
            ≤ ⨆ k : ℕ, ω ^ (towerΩ k) := le_iSup_of_isNormal (isNormal_opow one_lt_omega0) towerΩ
          _ ≤ ⨆ k : ℕ, towerΩ (k + 1) := by
              refine Ordinal.iSup_le fun k => ?_
              have hω_le : ω ≤ ΩN 1 := by
                have h := omegaN_succ_E 0
                have h1 : (1 : O) < ΩN 1 := big h
                calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
                  _ ≤ ω ^ ΩN 1 := Ordinal.opow_le_opow_right omega0_pos h1.le
                  _ = ΩN 1 := h
              exact (Ordinal.opow_le_opow_left (towerΩ k) hω_le).trans
                (Ordinal.le_iSup (fun j => towerΩ (j + 1)) k)
          _ ≤ ⨆ k : ℕ, towerΩ k :=
              Ordinal.iSup_le fun k => Ordinal.le_iSup towerΩ (k + 1)
      · exact Ordinal.right_le_opow _ one_lt_omega0
    · exact (towerΩ_strictMono (Nat.zero_lt_one)).trans_le (Ordinal.le_iSup towerΩ 1)

end TransfiniteGenHullBounds

/-! ## Section 2: Uniform Higher-Order `.ask` Operator Hierarchy and `psiN 2 1 0` Diagonalization -/

section HigherOrderAskTower

/-- `k`-th order operator over level-1 trees:
`Op 0 = Tree (sig 1)`, `Op (k + 1) = Op k → Op k`. -/
abbrev Op : ℕ → Type
  | 0 => Tree (sig 1)
  | k + 1 => Op k → Op k

/-- Pointwise binary join in `Op k`. -/
def maxOp : (k : ℕ) → Op k → Op k → Op k
  | 0, T, u => maxTree T u
  | k + 1, f, g => fun x => maxOp k (f x) (g x)

/-- Pointwise countable limit in `Op k`. -/
def limOp : (k : ℕ) → (ℕ → Op k) → Op k
  | 0, f => .lim f
  | k + 1, f => fun x => limOp k (fun n => f n x)

/-- Pointwise `.ask (newSlot (sig 0))` diagonalizer in `Op k`. -/
def askOp : (k : ℕ) → (Tree (sig 0) → Op k) → Op k
  | 0, F => .ask (newSlot (sig 0)) fun w => F (cast (newSlot_get (sig 0)) w)
  | k + 1, F => fun x => askOp k (fun w => F w x)

/-- Pointwise `stageRel 0` preorder on `Op k`. -/
def OpLe : (k : ℕ) → Op k → Op k → Prop
  | 0, T, u => ∀ x : Tree (sig 0), stageRel 0 x T u
  | k + 1, f, g => ∀ a : Op k, OpLe k (f a) (g a)

private theorem opLe_refl : ∀ (k : ℕ) (x : Op k), OpLe k x x
  | 0, _ => fun _ _ _ _ _ _ _ _ => le_rfl
  | k + 1, f => fun a => opLe_refl k (f a)

private theorem opLe_trans : ∀ (k : ℕ) {x y z : Op k}, OpLe k x y → OpLe k y z → OpLe k x z
  | 0, _, _, _, h1, h2 => fun x => stageRel_trans (h1 x) (h2 x)
  | k + 1, _, _, _, h1, h2 => fun a => opLe_trans k (h1 a) (h2 a)

private theorem opLe_maxOp_left : ∀ (k : ℕ) (x y : Op k), OpLe k x (maxOp k x y)
  | 0, T, u => fun x => stageRel_maxTree_left x T u
  | k + 1, f, g => fun a => opLe_maxOp_left k (f a) (g a)

private theorem opLe_maxOp_right : ∀ (k : ℕ) (x y : Op k), OpLe k y (maxOp k x y)
  | 0, T, u => fun x => stageRel_maxTree_right x T u
  | k + 1, f, g => fun a => opLe_maxOp_right k (f a) (g a)

private theorem opLe_limOp : ∀ (k : ℕ) (f : ℕ → Op k) (n : ℕ), OpLe k (f (n + 1)) (limOp k f)
  | 0, f, n => fun x => stageRel_lim_branch x f n
  | k + 1, f, n => fun a => opLe_limOp k (fun j => f j a) n

/-- Structural iteration of a higher-order operator `H : Op (k + 2)` along an ask-free level-1
tree `y`, starting from `base : Op (k + 1)`. -/
def iterOpN (k : ℕ) (H : Op (k + 2)) (base : Op (k + 1)) : Tree (sig 1) → Op (k + 1)
  | .z => base
  | .s y => maxOp (k + 1) base (H (iterOpN k H base y))
  | .lim f => limOp (k + 1) (fun n => iterOpN k H base (f n))
  | .ask _ _ => base

private theorem opLe_base_iterOpN (k : ℕ) (H : Op (k + 2)) (base : Op (k + 1))
    {y : Tree (sig 1)} (hy : AF1 y) :
    OpLe (k + 1) base (iterOpN k H base y) := by
  induction y with
  | z => exact opLe_refl (k + 1) base
  | s y _ => exact opLe_maxOp_left (k + 1) base (H (iterOpN k H base y))
  | lim f ih =>
    exact opLe_trans (k + 1) (ih 1 (hy 1))
      (opLe_limOp (k + 1) (fun n => iterOpN k H base (f n)) 0)
  | ask _ _ => exact False.elim hy

/-- Higher-order `.ask (newSlot (sig 0))` diagonalization combinator `Op (k + 2) → Op (k + 2)`. -/
noncomputable def diagOpN (k : ℕ) (H : Op (k + 2)) : Op (k + 2) :=
  fun base => askOp (k + 1) (fun w => iterOpN k H base (askFreeRep (evalM 0 w)))

/-- Uniform `k`-th order family-jump predicate:
- `k = 0`: `F : Fam (Op 1)` lifts `MultiStrongKF 2 0 _ p D P` to `D + γ` on `{f T | f ∈ F, T ∈ P}`.
- `k + 1`: `H : Fam (Op (k + 2))` maps any `FamJump k (ΩN 1 ^ β) F` (for `β < psiN 2 1 0`)
  to `FamJump k (ΩN 1 ^ (β + γ)) {h f | h ∈ H, f ∈ F}`. -/
def FamJump : (k : ℕ) → O → Fam (Op (k + 1)) → Prop
  | 0, γ, F =>
      ∀ (p D : O) (P : Fam (Tree (sig 1))),
        D + γ < ΩN 2 → MultiStrongKF 2 0 (by omega) p D P →
          MultiStrongKF 2 0 (by omega) p (D + γ) (fun w => ∃ f T, F f ∧ P T ∧ w = f T)
  | k + 1, γ, H =>
      ∀ β < psiN 2 1 0, ∀ F : Fam (Op (k + 1)),
        FamJump k (ΩN 1 ^ β) F →
          FamJump k (ΩN 1 ^ (β + γ)) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)

private theorem famJump_mono_le :
    ∀ {k : ℕ} {γ₁ γ₂ : O} {F : Fam (Op (k + 1))},
      γ₁ ≤ γ₂ → γ₂ < psiN 2 1 0 → FamJump k γ₂ F → FamJump k γ₁ F
  | 0, γ₁, γ₂, F, hle, hγ₂, hF => by
      intro p D P hD hP
      have hD_lt : D < ΩN 2 := le_self_add.trans_lt hD
      have hD₂ : D + γ₂ < ΩN 2 :=
        plus (omegaN_succ_E 1) hD_lt (hγ₂.trans psiN_two_one_zero_lt_omegaN_two)
      exact multiStrongKF_weaken (hF p D P hD₂ hP) le_rfl (add_le_add le_rfl hle)
  | k + 1, γ₁, γ₂, H, hle, hγ₂, hH => by
      intro β hβ F hF
      have hpow : ΩN 1 ^ (β + γ₁) ≤ ΩN 1 ^ (β + γ₂) :=
        Ordinal.opow_le_opow_right (ep (omegaN_succ_E 0)) (add_le_add le_rfl hle)
      have hpow_lt : ΩN 1 ^ (β + γ₂) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hβ hγ₂)
      exact famJump_mono_le hpow hpow_lt (hH β hβ F hF)

private theorem famJump_project :
    ∀ {k : ℕ} {γ : O} {F G : Fam (Op (k + 1))},
      FamJump k γ F →
      (∀ g, G g → ∃ f, F f ∧ OpLe (k + 1) f g) →
      FamJump k γ G
  | 0, γ, F, G, hF, hdom => by
      intro p D P hD hP
      refine multiStrongKF_project (hF p D P hD hP) ?_
      rintro x _ _ ⟨g, T, hg, hT, rfl⟩
      obtain ⟨f, hf, hfg⟩ := hdom g hg
      exact ⟨f T, ⟨f, T, hf, hT, rfl⟩, hfg T x⟩
  | k + 1, γ, F, G, hF, hdom => by
      intro β hβ A hA
      refine famJump_project (hF β hβ A hA) ?_
      rintro _ ⟨g, a, hg, ha, rfl⟩
      obtain ⟨f, hf, hfg⟩ := hdom g hg
      exact ⟨f a, ⟨f, a, hf, ha, rfl⟩, hfg a⟩

private theorem famJump_subset {k : ℕ} {γ : O} {F G : Fam (Op (k + 1))}
    (hF : FamJump k γ F) (hsub : ∀ g, G g → F g) : FamJump k γ G :=
  famJump_project hF fun g hg => ⟨g, hsub g hg, opLe_refl (k + 1) g⟩

private theorem famJump_limit_Iio :
    ∀ (k : ℕ) {q : O}, Order.IsSuccLimit q →
      ∀ {u : O → O}, Order.IsNormal u →
      ∀ {F : Fam (Op (k + 1))},
      u q < psiN 2 1 0 →
      (∀ r < q, FamJump k (u r) F) →
      FamJump k (u q) F
  | 0, q, hlim, u, hu_norm, F, _, hF => by
      intro p D P hD hP
      set Q : Fam (Tree (sig 1)) := fun w => ∃ f T, F f ∧ P T ∧ w = f T
      refine (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hD Q).mpr ?_
      have hnorm : Order.IsNormal (fun r => D + u r) :=
        (isNormal_add_right D).comp hu_norm
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hy, hby⟩ := O11Gain2.pre hnorm hlim.pos hlt
      have hy1 : y + 1 < q := hlim.succ_lt hy
      have hDy1 : D + u (y + 1) < ΩN 2 :=
        (add_le_add le_rfl (hu_norm.monotone hy1.le)).trans_lt hD
      have hle : D + u (y + 1) ≤ strAtF 2 0 (by omega) p Q :=
        (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDy1 Q).mp
          (hF (y + 1) hy1 p D P hDy1 hP)
      exact (hby (y + 1) (lt_add_one y)).not_ge hle
  | k + 1, q, hlim, u, hu_norm, H, huq, hH => by
      intro β hβ F hF
      have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (β + u r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp hu_norm
      have hlt : ΩN 1 ^ (β + u q) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hβ huq)
      exact famJump_limit_Iio k hlim hnorm hlt fun r hr => hH r hr β hβ F hF

/-- Family of `.ask (newSlot (sig 0))`-diagonalized operators `askOp (k + 1) u` for `u ∈ V`. -/
def askOpFam (k : ℕ) (V : Fam (Tree (sig 0) → Op (k + 1))) : Fam (Op (k + 1)) :=
  fun g => ∃ u, V u ∧ g = askOp (k + 1) u

/-- Family of branch operators `u x` for `u ∈ V` and `q ≤ evalM 0 x`. -/
def branchOpFam (k : ℕ) (V : Fam (Tree (sig 0) → Op (k + 1))) (q : O) : Fam (Op (k + 1)) :=
  fun g => ∃ u x, V u ∧ q ≤ evalM 0 x ∧ g = u x

/-- **Uniform higher-order nested `ΩN 1`-power diagonalization for `askOp`:**
by induction on `k`, any `V : Fam (Tree (sig 0) → Op (k + 1))` whose `q`-branches satisfy
`FamJump k (nestPow bs (ΩN 1 ^ δ * q))` lifts to `FamJump k (nestPow bs (ΩN 1 ^ (δ + 1)))`
on `askOpFam k V`. -/
theorem famJump_askOp_nest :
    ∀ (k : ℕ) (bs : List O) {δ : O} (V : Fam (Tree (sig 0) → Op (k + 1))),
      nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 →
      (∀ q < ΩN 1, FamJump k (nestPow bs (ΩN 1 ^ δ * q)) (branchOpFam k V q)) →
      FamJump k (nestPow bs (ΩN 1 ^ (δ + 1))) (askOpFam k V)
  | 0, bs, δ, V, hM_lt, hV => by
      intro p D P hD hP
      let F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
        fun g => ∃ u T, V u ∧ P T ∧ g = fun w => u (cast (newSlot_get (sig 0)) w) T
      have hle : D + nestPow bs (ΩN 1 ^ (δ + 1)) ≤
          floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam F q)) := by
        refine add_nestPow_le_floorJoin bs hM_lt hD fun q hpq hq => ?_
        have hq_lt : ΩN 1 ^ δ * q < ΩN 1 ^ (δ + 1) := by
          rw [omegaN_one_opow_succ]
          exact (isNormal_mul_right (omegaN_one_opow_pos δ)).strictMono hq
        have hDq_lt : D + nestPow bs (ΩN 1 ^ δ * q) < ΩN 2 :=
          (add_le_add le_rfl (nestPow_strictMono bs hq_lt).le).trans_lt hD
        have hPq : MultiStrongKF 2 0 (by omega) q D P := multiStrongKF_weaken hP hpq le_rfl
        have hbrV := hV q hq q D P hDq_lt hPq
        have hbrF : MultiStrongKF 2 0 (by omega) q (D + nestPow bs (ΩN 1 ^ δ * q)) (branchFam F q) := by
          refine multiStrongKF_project hbrV ?_
          rintro x _ v ⟨g, ⟨u, T, hu, hT, rfl⟩, w, hw, rfl⟩
          have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
            cast_cast _ _ w
          refine ⟨u w T, ⟨u w, T, ⟨u, w, hu, hw, rfl⟩, hT, rfl⟩, ?_⟩
          have heq : u (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) T = u w T :=
            congrArg (fun t => u t T) hcast
          change stageRel 0 x (u w T) (u (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) T)
          rw [heq]
          exact (MTest 2 0 (by omega)).refl x (u w T)
        exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDq_lt _).mp hbrF
      have hask : MultiStrongKF 2 0 (by omega) p (D + nestPow bs (ΩN 1 ^ (δ + 1))) (askFam F) :=
        multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p F)
          le_rfl hle
      refine multiStrongKF_project hask ?_
      rintro x _ _ ⟨f, T, ⟨u, hu, rfl⟩, hT, rfl⟩
      exact ⟨askOp 1 u T, ⟨_, ⟨u, T, hu, hT, rfl⟩, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩
  | k + 1, bs, δ, V, hM_lt, hV => by
      intro β hβ F hF
      let V' : Fam (Tree (sig 0) → Op (k + 1)) :=
        fun u' => ∃ u f, V u ∧ F f ∧ u' = fun w => u w f
      have hM'_lt : nestPow (β :: bs) (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hβ hM_lt)
      have hIH : FamJump k (nestPow (β :: bs) (ΩN 1 ^ (δ + 1))) (askOpFam k V') := by
        refine famJump_askOp_nest k (β :: bs) V' hM'_lt fun q hq => ?_
        have hbr := hV q hq β hβ F hF
        refine famJump_subset hbr ?_
        rintro _ ⟨u', x, ⟨u, f, hu, hf, rfl⟩, hx, rfl⟩
        exact ⟨u x, f, ⟨u, x, hu, hx, rfl⟩, hf, rfl⟩
      refine famJump_subset hIH ?_
      rintro _ ⟨h, f, ⟨u, hu, rfl⟩, hf, rfl⟩
      exact ⟨fun w => u w f, ⟨u, f, hu, hf, rfl⟩, rfl⟩

/-- Higher-order transfinite iteration family `IterGeN k H F q`:
all `iterOpN k h base y` with `h ∈ H`, `base ∈ F`, `AF1 y`, and `q ≤ evalM 1 y`. -/
def IterGeN (k : ℕ) (H : Fam (Op (k + 2))) (F : Fam (Op (k + 1))) (q : O) : Fam (Op (k + 1)) :=
  fun g => ∃ h base y, H h ∧ F base ∧ AF1 y ∧ q ≤ evalM 1 y ∧ g = iterOpN k h base y

private theorem iterOpN_step_dom (k : ℕ) {H : Fam (Op (k + 2))} {F : Fam (Op (k + 1))}
    {h : Op (k + 2)} (hh : H h) {base : Op (k + 1)} (hbase : F base)
    {q : O} {y : Tree (sig 1)} (hy : AF1 y) (hq : q + 1 ≤ evalM 1 y) :
    ∃ u, IterGeN k H F q u ∧ OpLe (k + 1) (h u) (iterOpN k h base y) := by
  induction y with
  | z =>
    rw [evalM_zero_tree] at hq
    exact False.elim ((not_lt_of_ge hq) (Order.lt_add_one_iff.mpr (zero_le (a := q))))
  | s y _ =>
    rw [evalM_succ_tree] at hq
    have hqy : q ≤ evalM 1 y := by
      by_contra hlt
      push Not at hlt
      exact (lt_add_one q).not_ge (hq.trans (Order.add_one_le_of_lt hlt))
    exact ⟨iterOpN k h base y, ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩,
      opLe_maxOp_right (k + 1) base (h (iterOpN k h base y))⟩
  | lim f ih =>
    rw [evalM_lim_tree] at hq
    have hq_lt : q < ⨆ n : ℕ, evalM 1 (f (n + 1)) := (lt_add_one q).trans_le hq
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hq_lt
    obtain ⟨u, hu, hrel⟩ := ih (n + 1) (hy (n + 1)) (Order.add_one_le_of_lt hn)
    exact ⟨u, hu, opLe_trans (k + 1) hrel
      (opLe_limOp (k + 1) (fun j => iterOpN k h base (f j)) n)⟩
  | ask _ _ => exact False.elim hy

/-- Transfinite higher-order iteration: if `FamJump (k + 1) γ H` (with `γ < psiN 2 1 0`)
and `FamJump k (ΩN 1 ^ β) F` (with `β < psiN 2 1 0`), then for every `q < ΩN 1`,
`FamJump k (ΩN 1 ^ (β + γ * q)) (IterGeN k H F q)`. -/
theorem famJump_iterGeN (k : ℕ) {γ : O} {H : Fam (Op (k + 2))}
    (hγ : γ < psiN 2 1 0) (hH : FamJump (k + 1) γ H)
    {β : O} (hβ : β < psiN 2 1 0) {F : Fam (Op (k + 1))}
    (hF : FamJump k (ΩN 1 ^ β) F) :
    ∀ q < ΩN 1, FamJump k (ΩN 1 ^ (β + γ * q)) (IterGeN k H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine famJump_project hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN k h base hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
    have hβq_lt : β + γ * q < psiN 2 1 0 := by
      have hγq : γ * q < psiN 2 1 0 := by
        have h1 : γ ≤ ω ^ γ := Ordinal.right_le_opow γ one_lt_omega0
        have h2 : q ≤ ω ^ q := Ordinal.right_le_opow q one_lt_omega0
        calc γ * q ≤ ω ^ γ * ω ^ q := mul_le_mul' h1 h2
          _ = ω ^ (γ + q) := (Ordinal.opow_add ..).symm
          _ < psiN 2 1 0 := pow psiN_two_one_zero_E (plus psiN_two_one_zero_E hγ hq_lt)
      exact plus psiN_two_one_zero_E hβ hγq
    have hstep := hH (β + γ * q) hβq_lt (IterGeN k H F q) (ih hq)
    rw [mul_add, mul_one, ← add_assoc]
    refine famJump_project hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom k hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγ_pos
    · rw [zero_mul]
      have h0 := ih 0 hlim.pos (hlim.pos.trans hq)
      rw [zero_mul] at h0
      exact famJump_subset h0 fun g ⟨h, base, y, hh, hbase, hy, _, hg⟩ =>
        ⟨h, base, y, hh, hbase, hy, zero_le (a := _), hg⟩
    · have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (β + γ * r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp
          (isNormal_mul_right hγ_pos)
      have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
      have hβq_lt : β + γ * q < psiN 2 1 0 := by
        have h1 : γ ≤ ω ^ γ := Ordinal.right_le_opow γ one_lt_omega0
        have h2 : q ≤ ω ^ q := Ordinal.right_le_opow q one_lt_omega0
        have hγq : γ * q < psiN 2 1 0 :=
          calc γ * q ≤ ω ^ γ * ω ^ q := mul_le_mul' h1 h2
            _ = ω ^ (γ + q) := (Ordinal.opow_add ..).symm
            _ < psiN 2 1 0 := pow psiN_two_one_zero_E (plus psiN_two_one_zero_E hγ hq_lt)
        exact plus psiN_two_one_zero_E hβ hγq
      have hlt : ΩN 1 ^ (β + γ * q) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hβq_lt
      refine famJump_limit_Iio k hlim hnorm hlt fun r hr => ?_
      exact famJump_subset (ih r hr (hr.trans hq))
        fun g ⟨h, base, y, hh, hbase, hy, hqy, hg⟩ =>
          ⟨h, base, y, hh, hbase, hy, hr.le.trans hqy, hg⟩

/-- Level-0 family iteration: `FamJump 1 1 (one diagOp)`.
For any `β < psiN 2 1 0` and any `F : Fam (Op 1)` with `FamJump 0 (ΩN 1 ^ β) F`,
`{diagOp f | f ∈ F}` satisfies `FamJump 0 (ΩN 1 ^ (β + 1))`. -/
theorem famJump_diagOp_all : FamJump 1 1 (one diagOp) := by
  intro β hβ F hF p D P hD hP
  let G : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
    fun g => ∃ f T, F f ∧ P T ∧
      g = fun w => iterOp f T (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) w)))
  have hβ1_lt : ΩN 1 ^ (β + 1) < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (plus psiN_two_one_zero_E hβ (big psiN_two_one_zero_E))
  -- Helper: family-level transfinite iteration of `F : Fam (Op 1)`
  let IterF (q : O) : Fam (Tree (sig 1)) :=
    fun v => ∃ f T y, F f ∧ P T ∧ AF1 y ∧ q ≤ evalM 1 y ∧ v = iterOp f T y
  have hD' : D + ΩN 1 ^ β * ΩN 1 < ΩN 2 := by
    rwa [← omegaN_one_opow_succ β]
  have hIter : ∀ q < ΩN 1, MultiStrongKF 2 0 (by omega) p (D + ΩN 1 ^ β * q) (IterF q) := by
    intro q
    induction q using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [mul_zero, add_zero]
      refine multiStrongKF_project hP ?_
      rintro x _ _ ⟨f, T, y, _, hT, hy, _, rfl⟩
      exact ⟨T, hT, stageRel_base_iterOp f x T hy⟩
    | add_one q ih =>
      intro hq1
      have hq : q < ΩN 1 := (lt_add_one q).trans hq1
      have hDq1 : D + ΩN 1 ^ β * q + ΩN 1 ^ β < ΩN 2 := by
        rw [add_assoc, show ΩN 1 ^ β * q + ΩN 1 ^ β = ΩN 1 ^ β * (q + 1) by rw [mul_add, mul_one]]
        exact (add_le_add le_rfl (mul_le_mul_right hq1.le _)).trans_lt hD'
      have hstep := hF p (D + ΩN 1 ^ β * q) (IterF q) hDq1 (ih hq)
      rw [mul_add, mul_one, ← add_assoc]
      refine multiStrongKF_project hstep ?_
      rintro x _ _ ⟨f, T, y, hf, hT, hy, hqy, rfl⟩
      -- Reuse `iterOp_step_dom`? No, prove inline in 10 lines for `IterF`
      have hdom : ∃ u, IterF q u ∧ stageRel 0 x (f u) (iterOp f T y) := by
        clear hstep hDq1 ih hq hq1
        induction y with
        | z =>
          rw [evalM_zero_tree] at hqy
          exact False.elim ((not_lt_of_ge hqy) (Order.lt_add_one_iff.mpr (zero_le (a := q))))
        | s y _ =>
          rw [evalM_succ_tree] at hqy
          have hqle : q ≤ evalM 1 y := by
            by_contra hlt; push Not at hlt
            exact (lt_add_one q).not_ge (hqy.trans (Order.add_one_le_of_lt hlt))
          exact ⟨iterOp f T y, ⟨f, T, y, hf, hT, hy, hqle, rfl⟩, stageRel_maxTree_right x T _⟩
        | lim g ihg =>
          rw [evalM_lim_tree] at hqy
          obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp ((lt_add_one q).trans_le hqy)
          obtain ⟨u, hu, hrel⟩ := ihg (n + 1) (hy (n + 1)) (Order.add_one_le_of_lt hn)
          exact ⟨u, hu, stageRel_trans hrel (stageRel_lim_branch x (fun j => iterOp f T (g j)) n)⟩
        | ask _ _ => exact False.elim hy
      obtain ⟨u, hu, hrel⟩ := hdom
      exact ⟨f u, ⟨f, u, hf, hu, rfl⟩, hrel⟩
    | limit q hlim ih =>
      intro hq
      have hDq : D + ΩN 1 ^ β * q < ΩN 2 :=
        (add_le_add le_rfl (mul_le_mul_right hq.le _)).trans_lt hD'
      refine (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDq (IterF q)).mpr ?_
      have hnorm : Order.IsNormal (fun r => D + ΩN 1 ^ β * r) :=
        (isNormal_add_right D).comp (isNormal_mul_right (omegaN_one_opow_pos β))
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hy, hby⟩ := O11Gain2.pre hnorm hlim.pos hlt
      have hy1 : y + 1 < q := hlim.succ_lt hy
      have hDy1 : D + ΩN 1 ^ β * (y + 1) < ΩN 2 :=
        (add_le_add le_rfl (mul_le_mul_right (hy1.trans hq).le _)).trans_lt hD'
      have hle : D + ΩN 1 ^ β * (y + 1) ≤ strAtF 2 0 (by omega) p (IterF (y + 1)) :=
        (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDy1 _).mp
          (ih (y + 1) hy1 (hy1.trans hq))
      have hsub : strAtF 2 0 (by omega) p (IterF (y + 1)) ≤ strAtF 2 0 (by omega) p (IterF q) :=
        strAtF_antitone (N := 2) (k := 0) (by omega) p
          fun v ⟨f, T, y', hf, hT, hy', hqy', hv⟩ => ⟨f, T, y', hf, hT, hy', hy1.le.trans hqy', hv⟩
      exact (hby (y + 1) (lt_add_one y)).not_ge (hle.trans hsub)
  have hle : D + ΩN 1 ^ (β + 1) ≤
      floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam G q)) := by
    refine add_omegaN_opow_le_floorJoin hβ hD fun q hpq hq => ?_
    have hDq_lt : D + ΩN 1 ^ β * q < ΩN 2 :=
      (add_le_add le_rfl (mul_le_mul_right hq.le _)).trans_lt hD'
    have hq_iter : MultiStrongKF 2 0 (by omega) q (D + ΩN 1 ^ β * q) (IterF q) :=
      multiStrongKF_weaken (hIter q hq) hpq le_rfl
    have hbr : MultiStrongKF 2 0 (by omega) q (D + ΩN 1 ^ β * q) (branchFam G q) := by
      refine multiStrongKF_project hq_iter ?_
      rintro x _ v ⟨g, ⟨f, T, hf, hT, rfl⟩, w, hw, rfl⟩
      have hw_lt : evalM 0 w < ΩN 1 := evalM_lt_omegaN_succ 0 w
      have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
        cast_cast _ _ w
      have hspec := askFreeRep_spec hw_lt
      refine ⟨iterOp f T (askFreeRep (evalM 0 w)),
        ⟨f, T, askFreeRep (evalM 0 w), hf, hT, hspec.1, by rw [hspec.2]; exact hw, rfl⟩, ?_⟩
      have heq : iterOp f T (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)))) =
          iterOp f T (askFreeRep (evalM 0 w)) :=
        congrArg (fun t => iterOp f T (askFreeRep (evalM 0 t))) hcast
      change stageRel 0 x (iterOp f T (askFreeRep (evalM 0 w)))
        (iterOp f T (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)))))
      rw [heq]
      exact (MTest 2 0 (by omega)).refl x _
    exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDq_lt _).mp hbr
  have hask : MultiStrongKF 2 0 (by omega) p (D + ΩN 1 ^ (β + 1)) (askFam G) :=
    multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p G) le_rfl hle
  refine multiStrongKF_project hask ?_
  rintro x _ _ ⟨h, T, ⟨d, f, rfl, hf, rfl⟩, hT, rfl⟩
  exact ⟨diagOp f T, ⟨_, ⟨f, T, hf, hT, rfl⟩, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩

/-- **Higher-order diagonalization combinator jump:**
for every `k : ℕ`, `diagOpN k : Op (k + 3)` satisfies `FamJump (k + 2) 1 (one (diagOpN k))`. -/
theorem famJump_diagOpN (k : ℕ) : FamJump (k + 2) 1 (one (diagOpN k)) := by
  intro δ hδ H hH β hβ F hF
  have hδ_pow_lt : ΩN 1 ^ δ < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ
  have hδ1_lt : δ + 1 < psiN 2 1 0 :=
    plus psiN_two_one_zero_E hδ (big psiN_two_one_zero_E)
  have hM_lt : nestPow [β] (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (plus psiN_two_one_zero_E hβ
        (omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ1_lt))
  let V : Fam (Tree (sig 0) → Op (k + 1)) :=
    fun u => ∃ h f, H h ∧ F f ∧ u = fun w => iterOpN k h f (askFreeRep (evalM 0 w))
  have hask : FamJump k (nestPow [β] (ΩN 1 ^ (δ + 1))) (askOpFam k V) := by
    refine famJump_askOp_nest k [β] V hM_lt fun q hq => ?_
    have hiter := famJump_iterGeN k hδ_pow_lt hH hβ hF q hq
    refine famJump_subset hiter ?_
    rintro _ ⟨u, x, ⟨h, f, hh, hf, rfl⟩, hx, rfl⟩
    have hx_lt : evalM 0 x < ΩN 1 := evalM_lt_omegaN_succ 0 x
    have hspec := askFreeRep_spec hx_lt
    exact ⟨h, f, askFreeRep (evalM 0 x), hh, hf, hspec.1, by rw [hspec.2]; exact hx, rfl⟩
  refine famJump_subset hask ?_
  rintro _ ⟨g, f, ⟨d, h, rfl, hh, rfl⟩, hf, rfl⟩
  exact ⟨fun w => iterOpN k h f (askFreeRep (evalM 0 w)), ⟨h, f, hh, hf, rfl⟩, rfl⟩

/-- Canonical base operator at order `k`:
`baseOp 0 = Tree.s`, `baseOp 1 = diagOp`, `baseOp (k + 2) = diagOpN k`. -/
noncomputable def baseOp : (k : ℕ) → Op (k + 1)
  | 0 => Tree.s
  | 1 => diagOp
  | k + 2 => diagOpN k

theorem famJump_baseOp : ∀ k : ℕ, FamJump k 1 (one (baseOp k))
  | 0 => by
      intro p D P _ hP
      have h := multiStrongKF_succ hP
      refine multiStrongKF_project h ?_
      rintro x _ _ ⟨f, T, rfl, hT, rfl⟩
      exact ⟨.s T, ⟨T, hT, rfl⟩, (MTest 2 0 (by omega)).refl x (.s T)⟩
  | 1 => famJump_diagOp_all
  | k + 2 => famJump_diagOpN k

/-- Iterated `ΩN 1`-exponentiation: `iterΩPow 0 γ = γ`, `iterΩPow (k + 1) γ = iterΩPow k (ΩN 1 ^ γ)`. -/
noncomputable def iterΩPow : ℕ → O → O
  | 0, γ => γ
  | k + 1, γ => iterΩPow k (ΩN 1 ^ γ)

private theorem iterΩPow_succ_right (k : ℕ) (γ : O) :
    iterΩPow (k + 1) γ = ΩN 1 ^ iterΩPow k γ := by
  induction k generalizing γ with
  | zero => rfl
  | succ k ih => exact ih (ΩN 1 ^ γ)

private theorem iterΩPow_one_eq_towerΩ (k : ℕ) :
    iterΩPow (k + 1) 1 = towerΩ k := by
  induction k with
  | zero => simp [iterΩPow, towerΩ]
  | succ k ih =>
    rw [iterΩPow_succ_right, ih, towerΩ]

/-- Apply a `k`-th order operator `H : Op (k + 1)` down the chain `baseOp (k - 1) ... baseOp 0`
to obtain a level-1 step operator `Op 1 = Tree (sig 1) → Tree (sig 1)`. -/
noncomputable def applyChain : (k : ℕ) → Op (k + 1) → Op 1
  | 0, f => f
  | k + 1, H => applyChain k (H (baseOp k))

theorem famJump_applyChain :
    ∀ (k : ℕ) {γ : O} {H : Op (k + 1)},
      γ < psiN 2 1 0 →
      FamJump k γ (one H) →
      FamJump 0 (iterΩPow k γ) (one (applyChain k H))
  | 0, _, _, _, hH => hH
  | k + 1, γ, H, hγ, hH => by
      have h0 : (0 : O) < psiN 2 1 0 := ep psiN_two_one_zero_E
      have hbase : FamJump k (ΩN 1 ^ (0 : O)) (one (baseOp k)) := by
        simpa [Ordinal.opow_zero] using famJump_baseOp k
      have happ := hH 0 h0 (one (baseOp k)) hbase
      rw [zero_add] at happ
      have happ1 : FamJump k (ΩN 1 ^ γ) (one (H (baseOp k))) :=
        famJump_subset happ fun g hg => ⟨H, baseOp k, rfl, rfl, hg⟩
      have hpow_lt : ΩN 1 ^ γ < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hγ
      exact famJump_applyChain k hpow_lt happ1

/-- `k`-th `ΩN 1`-power tower step operator on `Tree (sig 1)`:
`towerStep k` has uniform family jump `towerΩ k` (`Ω₁`, `Ω₁^Ω₁`, `Ω₁^(Ω₁^Ω₁)`, ...). -/
noncomputable def towerStep (k : ℕ) : Tree (sig 1) → Tree (sig 1) :=
  applyChain (k + 1) (baseOp (k + 1))

theorem hasFamilyJump_towerStep (k : ℕ) : HasFamilyJump (towerΩ k) (towerStep k) := by
  have h1 : (1 : O) < psiN 2 1 0 := big psiN_two_one_zero_E
  have h := famJump_applyChain (k + 1) h1 (famJump_baseOp (k + 1))
  rw [iterΩPow_one_eq_towerΩ k] at h
  intro p D P hD hP
  have hres := h p D P hD hP
  refine multiStrongKF_project hres ?_
  rintro x _ _ ⟨T, hT, rfl⟩
  exact ⟨towerStep k T, ⟨towerStep k, T, rfl, hT, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩

/-- **Unconditional `ΩN 1 + towerΩ k ≤ sValAt p (towerStep k .z)` at every floor `p : O`.** -/
theorem omegaN_one_add_towerΩ_le_sValAt (k : ℕ) (p : O) :
    ΩN 1 + towerΩ k ≤ sValAt p (towerStep k .z) := by
  have hD : ΩN 1 + towerΩ k < ΩN 2 :=
    plus (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2))
      ((towerΩ_lt_psiN_two_one_zero k).trans psiN_two_one_zero_lt_omegaN_two)
  have hbase : MultiStrongKF 2 0 (by omega) p (ΩN 1) (one .z) :=
    multiStrongKF_omegaN_all (N := 2) (k := 0) (by omega) p (one .z)
  have h := hasFamilyJump_towerStep k p (ΩN 1) (one .z) hD hbase
  have h1 : MultiStrongKF 2 0 (by omega) p (ΩN 1 + towerΩ k) (one (towerStep k .z)) := by
    refine multiStrongKF_project h ?_
    rintro x _ _ rfl
    exact ⟨towerStep k .z, ⟨.z, rfl, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩
  exact (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hD _).mp h1

/-- **Unconditional `towerΩ k ≤ sValAt p (towerStep k .z)` at every floor `p : O`.** -/
theorem towerΩ_le_sValAt (k : ℕ) (p : O) :
    towerΩ k ≤ sValAt p (towerStep k .z) :=
  le_add_self.trans (omegaN_one_add_towerΩ_le_sValAt k p)

/-- **Unconditional `ΩN 1 ^ ΩN 1 ≤ sValAt p (towerStep 1 .z)` at every floor `p : O`.** -/
theorem omegaN_one_pow_omegaN_one_le_sValAt (p : O) :
    ΩN 1 ^ ΩN 1 ≤ sValAt p (towerStep 1 .z) :=
  towerΩ_le_sValAt 1 p

/-- Explicit level-1 tree witnessing `ΩN 1 + ΩN 1 ^ β ≤ sValAt p (powTree β)` for every `β < ΩN 1`. -/
noncomputable def powTree (β : O) : Tree (sig 1) :=
  iterOpN 0 diagOp Tree.s (askFreeRep β) .z

/-- **Unconditional `ΩN 1 + ΩN 1 ^ β ≤ sValAt p (powTree β)` for every `β < ΩN 1` and floor `p : O`.** -/
theorem omegaN_one_add_opow_le_sValAt {β : O} (hβ : β < ΩN 1) (p : O) :
    ΩN 1 + ΩN 1 ^ β ≤ sValAt p (powTree β) := by
  have h1 : (1 : O) < psiN 2 1 0 := big psiN_two_one_zero_E
  have h0 : (0 : O) < psiN 2 1 0 := ep psiN_two_one_zero_E
  have hbase : FamJump 0 (ΩN 1 ^ (0 : O)) (one Tree.s) := by
    simpa [Ordinal.opow_zero, baseOp] using famJump_baseOp 0
  have hiter := famJump_iterGeN 0 h1 famJump_diagOp_all h0 hbase β hβ
  rw [one_mul, zero_add] at hiter
  have hpow_lt : ΩN 1 ^ β < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (hβ.trans omegaN_one_lt_psiN_two_one_zero)
  have hD : ΩN 1 + ΩN 1 ^ β < ΩN 2 :=
    plus (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2))
      (hpow_lt.trans psiN_two_one_zero_lt_omegaN_two)
  have hP0 : MultiStrongKF 2 0 (by omega) p (ΩN 1) (one .z) :=
    multiStrongKF_omegaN_all (N := 2) (k := 0) (by omega) p (one .z)
  have hstep := hiter p (ΩN 1) (one .z) hD hP0
  have hspec := askFreeRep_spec hβ
  have hmem : IterGeN 0 (one diagOp) (one Tree.s) β (iterOpN 0 diagOp Tree.s (askFreeRep β)) :=
    ⟨diagOp, Tree.s, askFreeRep β, rfl, rfl, hspec.1, hspec.2.ge, rfl⟩
  have h1' : MultiStrongKF 2 0 (by omega) p (ΩN 1 + ΩN 1 ^ β) (one (powTree β)) := by
    refine multiStrongKF_project hstep ?_
    rintro x _ _ rfl
    exact ⟨powTree β, ⟨iterOpN 0 diagOp Tree.s (askFreeRep β), .z, hmem, rfl, rfl⟩,
      (MTest 2 0 (by omega)).refl x _⟩
  exact (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hD _).mp h1'

/-- Explicit level-1 tree witnessing `psiN 2 1 0 ≤ sValAt p diagPsi21Zero` at every floor `p : O`. -/
noncomputable def diagPsi21Zero : Tree (sig 1) :=
  .lim fun k => towerStep k .z

/-- **Main theorem (`psiN 2 1 0 = ε_{Ω₁+1}` lower bound in `sValAt p`):**
at every floor `p : O` (including `p = 0`), `psiN 2 1 0 ≤ sValAt p diagPsi21Zero`. -/
theorem psiN_two_one_zero_le_sValAt (p : O) :
    psiN 2 1 0 ≤ sValAt p diagPsi21Zero := by
  rw [← iSup_towerΩ_eq_psiN_two_one_zero]
  refine Ordinal.iSup_le fun k => ?_
  have hk_lt : towerΩ (k + 1) < ΩN 2 :=
    (towerΩ_lt_psiN_two_one_zero (k + 1)).trans psiN_two_one_zero_lt_omegaN_two
  have hbranch : MultiStrongKF 2 0 (by omega) p (towerΩ (k + 1)) (one (towerStep (k + 1) .z)) :=
    (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hk_lt _).mpr
      (towerΩ_le_sValAt (k + 1) p)
  have hlim : MultiStrongKF 2 0 (by omega) p (towerΩ (k + 1)) (one diagPsi21Zero) := by
    refine multiStrongKF_project hbranch ?_
    rintro x _ _ rfl
    exact ⟨towerStep (k + 1) .z, rfl, stageRel_lim_branch x (fun j => towerStep j .z) k⟩
  have hle : towerΩ (k + 1) ≤ sValAt p diagPsi21Zero :=
    (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hk_lt _).mp hlim
  exact (towerΩ_strictMono (Nat.lt_succ_self k)).le.trans hle

/-- **Consequence for `ConeDownSTowerFloorBypass`:**
at every floor `p : O`, `aboveSAt p (psiN 2 1 0)` is nonempty (witnessed by `diagPsi21Zero`). -/
theorem aboveSAt_psiN_two_one_zero_nonempty (p : O) :
    ∃ T : Tree (sig 1), aboveSAt p (psiN 2 1 0) T :=
  ⟨diagPsi21Zero, psiN_two_one_zero_le_sValAt p⟩

/-- **Complete breaking of the `[1, psiN 2 1 0)` eliminated band:**
at every floor `p : O` and every `B < psiN 2 1 0`, `aboveSAt p B` is nonempty
(witnessed by `diagPsi21Zero`). -/
theorem aboveSAt_lt_psiN_two_one_zero_nonempty (p : O) {B : O} (hB : B < psiN 2 1 0) :
    ∃ T : Tree (sig 1), aboveSAt p B T :=
  ⟨diagPsi21Zero, hB.le.trans (psiN_two_one_zero_le_sValAt p)⟩

end HigherOrderAskTower

/-! ## Section 3: Axiom Audit -/

#print axioms mod_omegaN_opow_div_lt
#print axioms add_omegaN_opow_le_floorJoin
#print axioms mod_nestPow_lt
#print axioms add_nestPow_le_floorJoin
#print axioms iSup_towerΩ_eq_psiN_two_one_zero
#print axioms famJump_askOp_nest
#print axioms famJump_iterGeN
#print axioms famJump_diagOp_all
#print axioms famJump_diagOpN
#print axioms famJump_baseOp
#print axioms famJump_applyChain
#print axioms hasFamilyJump_towerStep
#print axioms omegaN_one_add_opow_le_sValAt
#print axioms omegaN_one_pow_omegaN_one_le_sValAt
#print axioms towerΩ_le_sValAt
#print axioms psiN_two_one_zero_le_sValAt
#print axioms aboveSAt_psiN_two_one_zero_nonempty
#print axioms aboveSAt_lt_psiN_two_one_zero_nonempty

end LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero
