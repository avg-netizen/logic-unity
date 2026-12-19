import LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Transfinite `.ask 0` Diagonal Hierarchy Beyond `Ω₁ · 2`
# Up to `Ω₁^ω` in `sValAt p` and Arbitrary-Floor `StabAskAt r₀` Iteration

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStartAt r₀`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal`:

- **Section 1 (Base-`Ω₁` Digit Bound in `GenHull [baseN 2] (fsN 2 0) a` and `Ω₁^(n+1)` Floor-Join):**
  Generalizes `ConeDownStepB.mod_omegaN_lt` from the `0`-th digit (`y % Ω₁ < a`) to EVERY finite
  base-`Ω₁` digit:
  - `mod_omegaN_pow_div_lt`: for every `n : ℕ`, every epsilon `a < ΩN 1`, and every
    `y ∈ GenHull [baseN 2] (fsN 2 0) a`, `(y % ΩN 1 ^ (n + 1)) / ΩN 1 ^ n < a`.
  - `add_omegaN_pow_le_floorJoin`: if `D + ΩN 1 ^ (n + 1) < ΩN 2` and
    `∀ q < ΩN 1, D + ΩN 1 ^ n * q ≤ f q`, then `D + ΩN 1 ^ (n + 1) ≤ floorJoin 2 0 p f`.
- **Section 2 (`maxTree` Binary Join, Transfinite `iterOp` / `diagOp` Diagonal Hierarchy, and
  Unconditional Breaking of `Ω₁ · 2`, `Ω₁^n`, and `Ω₁^ω` in `sValAt p`):**
  Constructs explicit level-1 `.ask (newSlot (sig 0))` diagonal combinators (`maxTree`, `iterOp`,
  `diagOp`, `stepOp n`, `diagOmegaPow`) and proves unconditionally in ZFC at **every** floor `p : O`
  (including `p = 0`):
  - `multiStrongKF_stepOp`: `stepOp n` has uniform family jump `+ ΩN 1 ^ n` in `MultiStrongKF 2 0 _ p`
    for every `n : ℕ`.
  - `omegaN_one_pow_le_sValAt`: `ΩN 1 + ΩN 1 ^ n ≤ sValAt p (stepOp n .z)` for all `n : ℕ` and
    `p : O` (in particular, `ΩN 1 * 2 ≤ sValAt p (stepOp 1 .z)`, `ΩN 1 ^ 2 ≤ sValAt p (stepOp 2 .z)`,
    and `ΩN 1 ^ n ≤ sValAt p (stepOp n .z)`).
  - `omegaN_one_add_mul_le_sValAt`: for every countable ordinal `β < ΩN 1` and every `n : ℕ`,
    explicit tree `iterOp (stepOp n) .z (askFreeRep β)` satisfies
    `ΩN 1 + ΩN 1 ^ n * β ≤ sValAt p _`.
  - `omegaN_one_pow_omega_le_sValAt`: explicit tree `diagOmegaPow := .lim fun n => stepOp n .z`
    satisfies `ΩN 1 ^ ω ≤ sValAt p diagOmegaPow` for every `p : O`.
  - `aboveSAt_omegaN_one_mul_two_nonempty` and `aboveSAt_omegaN_one_pow_omega_nonempty`: proves
    that the `[1, ΩN 1 * 2]` band elimination of `ConeDownSTowerBandElimination` /
    `ConeDownSTowerFloorBypass` leaves `aboveSAt p (ΩN 1 * 2)` (and `aboveSAt p (ΩN 1 ^ ω)`)
    unconditionally nonempty at every floor `p : O`.
- **Section 3 (Arbitrary-Floor `StabAskAt r₀` Iteration & Breaking the Floor-`0` `threshA0` Ceiling):**
  Generalizes `ConeDownSTowerEps0Descent.StabAskEps0` from `< ε₀` to **any** floor `r₀ : O`:
  - Exact `sValAt r₀`, `gBodiesAt r₀`, and `stTAt r₀ m` invariance for `q₀ ≤ r₀`-stabilizing
    `.ask (newSlot (sig 0))` trees (`sValAt_ask_stab_eq`, `gBodiesAt_ask_stab_iff`, `stTAt_ask_stab_iff`).
  - Full `gBodiesAt r₀`, `stTAt r₀ m`, and `MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (ω ^ (ω ^ r)))`
    orbit reflection on the inductive class `StabAskAt r₀ r y` (closed under `.z`, `.s`, countable
    `.lim`, and `≤ r₀`-stabilizing `.ask 0`).
  - Concrete specializations at `r₀ = threshA0`, `r₀ = psiN 1 0 (capN 1)`, and `r₀ = L 1` (all
    admissible floors for `ConeDownSTowerFloorBypass.level_two_of_sStartAt`), directly contrasting
    with the floor-`0` `threshA0` ceiling (`threshA0_floor0_vs_floorThreshA0`).
- **Section 4 (`R1Calculator` `< ε₀` Kernel Verification & `#print axioms`).**

Honest scope: this module does NOT prove `SStart`, `SStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. The diagonal hierarchy `stepOp n .z` / `diagOmegaPow` reaches `ΩN 1 ^ ω`, which
is strictly below `psiN 2 1 0 = ε_{Ω₁+1} < ΩN 2`, and every `StabAskAt r₀ r y` still has countable
rank `r < ΩN 1`. Reaching `psiN 2 1 0` and climbing to `ΩN 2` in `STestAt r₀` remains open.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownStrMTest
open LogicUnity.CrossRepo.ConeDownLaneSTower
open LogicUnity.CrossRepo.ConeDownSTowerNodes
open LogicUnity.CrossRepo.ConeDownSTowerAskObstructions
open LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse
open LogicUnity.CrossRepo.ConeDownSTowerBandElimination
open LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed
open LogicUnity.CrossRepo.ConeDownSTowerEps0Descent
open LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
open LogicUnity.CrossRepo.ConeDownTransfer2

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

/-! ### Section 1: Base-`Ω₁` Digit Bound in `GenHull [baseN 2] (fsN 2 0) a` and `Ω₁^(n+1)` Floor-Join -/

section BaseOmega1Digits

private theorem one_le_of_pos {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

private theorem omegaN_one_pow_eq_opow (n : ℕ) :
    ΩN 1 ^ (n : O) = ω ^ (ΩN 1 * (n : O)) := by
  conv_lhs => rw [← omegaN_succ_E 0]
  rw [← Ordinal.opow_mul]

private theorem omegaN_one_pow_pos (n : ℕ) : (0 : O) < ΩN 1 ^ (n : O) := by
  rw [omegaN_one_pow_eq_opow]
  exact opow_pos _ omega0_pos

private theorem omegaN_one_pow_succ (n : ℕ) :
    ΩN 1 ^ ((n + 1 : ℕ) : O) = ΩN 1 ^ (n : O) * ΩN 1 := by
  rw [Nat.cast_succ, Ordinal.opow_add, Ordinal.opow_one]

private theorem omegaN_one_mul_nat_lt_of_E_gt {b : O} (hb : E b) (hgt : ΩN 1 < b) (n : ℕ) :
    ΩN 1 * (n : O) < b := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact ep hb
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact plus hb ih hgt

private theorem omegaN_one_pow_lt_of_E_gt {b : O} (hb : E b) (hgt : ΩN 1 < b) (n : ℕ) :
    ΩN 1 ^ (n : O) < b := by
  rw [omegaN_one_pow_eq_opow]
  exact pow hb (omegaN_one_mul_nat_lt_of_E_gt hb hgt n)

private theorem omegaN_one_pow_lt_omegaN_two (n : ℕ) :
    ΩN 1 ^ (n : O) < ΩN 2 :=
  omegaN_one_pow_lt_of_E_gt (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2)) n

private theorem omegaN_one_pow_omega_lt_omegaN_two :
    ΩN 1 ^ (ω : O) < ΩN 2 := by
  have h1 : ΩN 1 < ΩN 2 := omegaN_strictMono (by omega : 1 < 2)
  have h2 : ΩN 1 * (ω : O) < ΩN 2 := by
    have heq : ΩN 1 * (ω : O) = ω ^ (ΩN 1 + 1) := by
      rw [Ordinal.opow_add, Ordinal.opow_one, omegaN_succ_E 0]
    rw [heq]
    exact pow (omegaN_succ_E 1) (plus (omegaN_succ_E 1) h1 (big (omegaN_succ_E 1)))
  calc ΩN 1 ^ (ω : O)
      = (ω ^ ΩN 1) ^ (ω : O) := by rw [omegaN_succ_E 0]
    _ = ω ^ (ΩN 1 * ω) := (Ordinal.opow_mul ..).symm
    _ < ΩN 2 := pow (omegaN_succ_E 1) h2

private theorem add_omegaN_one_pow_eq (n : ℕ) {x : O} (hx : x < ΩN 1 ^ (n : O)) :
    x + ΩN 1 ^ (n : O) = ΩN 1 ^ (n : O) := by
  rw [omegaN_one_pow_eq_opow] at hx ⊢
  exact add_omega0_opow hx

private theorem add_lt_omegaN_one_pow (n : ℕ) {x y : O}
    (hx : x < ΩN 1 ^ (n : O)) (hy : y < ΩN 1 ^ (n : O)) :
    x + y < ΩN 1 ^ (n : O) := by
  rw [omegaN_one_pow_eq_opow] at hx hy ⊢
  exact Ordinal.isPrincipal_add_omega0_opow (ΩN 1 * (n : O)) hx hy

private theorem omegaN_one_pow_dvd_of_E_gt (n : ℕ) {b : O} (hb : E b) (hgt : ΩN 1 < b) :
    ΩN 1 ^ (n : O) ∣ b := by
  have hle : ΩN 1 * (n : O) ≤ b := (omegaN_one_mul_nat_lt_of_E_gt hb hgt n).le
  refine ⟨ω ^ (b - ΩN 1 * (n : O)), ?_⟩
  calc b = ω ^ b := hb.symm
    _ = ω ^ (ΩN 1 * (n : O) + (b - ΩN 1 * (n : O))) := by rw [Ordinal.add_sub_cancel_of_le hle]
    _ = ω ^ (ΩN 1 * (n : O)) * ω ^ (b - ΩN 1 * (n : O)) := Ordinal.opow_add ..
    _ = ΩN 1 ^ (n : O) * ω ^ (b - ΩN 1 * (n : O)) := by rw [← omegaN_one_pow_eq_opow]

private theorem add_mod_omegaN_one_pow (n : ℕ) (x y : O) :
    (x + y) % ΩN 1 ^ (n : O) =
      if y / ΩN 1 ^ (n : O) = 0 then x % ΩN 1 ^ (n : O) + y % ΩN 1 ^ (n : O)
      else y % ΩN 1 ^ (n : O) := by
  set M : O := ΩN 1 ^ (n : O)
  have hMpos : (0 : O) < M := omegaN_one_pow_pos n
  have hx_eq : x = M * (x / M) + x % M := (Ordinal.div_add_mod ..).symm
  have hy_eq : y = M * (y / M) + y % M := (Ordinal.div_add_mod ..).symm
  split_ifs with hq0
  · have hyr : y = y % M := by conv_lhs => rw [hy_eq, hq0, mul_zero, zero_add]
    have hsum : x % M + y % M < M :=
      add_lt_omegaN_one_pow n (Ordinal.mod_lt x hMpos.ne') (Ordinal.mod_lt y hMpos.ne')
    have hxy : x + y = M * (x / M) + (x % M + y % M) := by
      conv_lhs => rw [hx_eq, hyr, add_assoc]
    rw [hxy, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hsum]
  · have hqpos : 0 < y / M := pos_iff_ne_zero.mpr hq0
    have hq1 : (1 : O) ≤ y / M := one_le_of_pos hqpos
    have hM_add : x % M + M * (y / M) = M * (y / M) := by
      calc x % M + M * (y / M)
          = x % M + M * (1 + (y / M - 1)) := by rw [Ordinal.add_sub_cancel_of_le hq1]
        _ = (x % M + M) + M * (y / M - 1) := by rw [mul_add, mul_one, add_assoc]
        _ = M + M * (y / M - 1) := by rw [add_omegaN_one_pow_eq n (Ordinal.mod_lt x hMpos.ne')]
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

private theorem add_div_omegaN_one_pow (n : ℕ) (x y : O) :
    (x + y) / ΩN 1 ^ (n : O) =
      if y / ΩN 1 ^ (n : O) = 0 then x / ΩN 1 ^ (n : O)
      else x / ΩN 1 ^ (n : O) + y / ΩN 1 ^ (n : O) := by
  set M : O := ΩN 1 ^ (n : O)
  have hMpos : (0 : O) < M := omegaN_one_pow_pos n
  have hx_eq : x = M * (x / M) + x % M := (Ordinal.div_add_mod ..).symm
  have hy_eq : y = M * (y / M) + y % M := (Ordinal.div_add_mod ..).symm
  split_ifs with hq0
  · have hyr : y = y % M := by conv_lhs => rw [hy_eq, hq0, mul_zero, zero_add]
    have hsum : x % M + y % M < M :=
      add_lt_omegaN_one_pow n (Ordinal.mod_lt x hMpos.ne') (Ordinal.mod_lt y hMpos.ne')
    have hxy : x + y = M * (x / M) + (x % M + y % M) := by
      conv_lhs => rw [hx_eq, hyr, add_assoc]
    rw [hxy, Ordinal.mul_add_div _ hMpos.ne', Ordinal.div_eq_zero_of_lt hsum, add_zero]
  · have hqpos : 0 < y / M := pos_iff_ne_zero.mpr hq0
    have hq1 : (1 : O) ≤ y / M := one_le_of_pos hqpos
    have hM_add : x % M + M * (y / M) = M * (y / M) := by
      calc x % M + M * (y / M)
          = x % M + M * (1 + (y / M - 1)) := by rw [Ordinal.add_sub_cancel_of_le hq1]
        _ = (x % M + M) + M * (y / M - 1) := by rw [mul_add, mul_one, add_assoc]
        _ = M + M * (y / M - 1) := by rw [add_omegaN_one_pow_eq n (Ordinal.mod_lt x hMpos.ne')]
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

/-- **Base-`Ω₁` digit bound in `GenHull [baseN 2] (fsN 2 0) a`:**
for every `n : ℕ`, every epsilon `a < ΩN 1`, and every `y` in `GenHull [baseN 2] (fsN 2 0) a`,
the `n`-th base-`Ω₁` digit `(y % ΩN 1 ^ (n + 1)) / ΩN 1 ^ n` is strictly below `a`. -/
theorem mod_omegaN_pow_div_lt (n : ℕ) {a y : O}
    (ha : E a) (ha_lt : a < ΩN 1) (hy : GenHull [baseN 2] (fsN 2 0) a y) :
    (y % ΩN 1 ^ ((n + 1 : ℕ) : O)) / ΩN 1 ^ (n : O) < a := by
  set M : O := ΩN 1 ^ ((n + 1 : ℕ) : O)
  set B : O := ΩN 1 ^ (n : O)
  have hMpos : (0 : O) < M := omegaN_one_pow_pos (n + 1)
  have hBpos : (0 : O) < B := omegaN_one_pow_pos n
  induction hy with
  | @old z hz =>
    have hzM : z < M := by
      calc z < a := hz
        _ < ΩN 1 := ha_lt
        _ = ΩN 1 ^ ((1 : ℕ) : O) := by simp
        _ ≤ M := Ordinal.opow_le_opow_right (omegaN_pos 1) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    rw [Ordinal.mod_eq_of_lt hzM]
    cases n with
    | zero =>
      simpa [B] using hz
    | succ m =>
      have hzB : z < ΩN 1 ^ ((m + 1 : ℕ) : O) := by
        calc z < a := hz
          _ < ΩN 1 := ha_lt
          _ = ΩN 1 ^ ((1 : ℕ) : O) := by simp
          _ ≤ ΩN 1 ^ ((m + 1 : ℕ) : O) :=
            Ordinal.opow_le_opow_right (omegaN_pos 1) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      rw [Ordinal.div_eq_zero_of_lt hzB]
      exact ep ha
  | @c c hc =>
    have hc_eq : c = ΩN 2 := by
      simp only [List.mem_singleton, baseN] at hc
      exact hc
    rw [hc_eq, Ordinal.mod_eq_zero_of_dvd
      (omegaN_one_pow_dvd_of_E_gt (n + 1) (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2))),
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
    rw [Ordinal.mod_eq_zero_of_dvd (omegaN_one_pow_dvd_of_E_gt (n + 1) hE hgt), Ordinal.zero_div]
    exact ep ha
  | @exp x hx _ =>
    rcases le_or_gt (ΩN 1 * ((n + 1 : ℕ) : O)) x with hge | hlt
    · have hdiv : M ∣ ω ^ x := by
        refine ⟨ω ^ (x - ΩN 1 * ((n + 1 : ℕ) : O)), ?_⟩
        calc ω ^ x = ω ^ (ΩN 1 * ((n + 1 : ℕ) : O) + (x - ΩN 1 * ((n + 1 : ℕ) : O))) := by
              rw [Ordinal.add_sub_cancel_of_le hge]
          _ = ω ^ (ΩN 1 * ((n + 1 : ℕ) : O)) * ω ^ (x - ΩN 1 * ((n + 1 : ℕ) : O)) := Ordinal.opow_add ..
          _ = M * ω ^ (x - ΩN 1 * ((n + 1 : ℕ) : O)) := by rw [← omegaN_one_pow_eq_opow]
      rw [Ordinal.mod_eq_zero_of_dvd hdiv, Ordinal.zero_div]
      exact ep ha
    · rcases lt_or_ge x (ΩN 1 * (n : O)) with hltB | hgeB
      · have hxB : ω ^ x < B := by
          rw [show B = ω ^ (ΩN 1 * (n : O)) from omegaN_one_pow_eq_opow n]
          exact (isNormal_opow one_lt_omega0).strictMono hltB
        have hxM : ω ^ x < M := by
          rw [show M = ω ^ (ΩN 1 * ((n + 1 : ℕ) : O)) from omegaN_one_pow_eq_opow (n + 1)]
          exact (isNormal_opow one_lt_omega0).strictMono hlt
        rw [Ordinal.mod_eq_of_lt hxM, Ordinal.div_eq_zero_of_lt hxB]
        exact ep ha
      · set r : O := x - ΩN 1 * (n : O)
        have hx_eq : x = ΩN 1 * (n : O) + r := (Ordinal.add_sub_cancel_of_le hgeB).symm
        have hr_lt_Ω1 : r < ΩN 1 := by
          by_contra h
          push Not at h
          have h1 : ΩN 1 * ((n + 1 : ℕ) : O) ≤ x := by
            rw [Nat.cast_succ, mul_add, mul_one, hx_eq]
            exact add_le_add le_rfl h
          exact hlt.not_ge h1
        have hr_mod : r = x % ΩN 1 := by
          rw [hx_eq, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr_lt_Ω1]
        have hr_lt_a : r < a := by
          rw [hr_mod]
          exact mod_omegaN_lt (N := 2) (k := 0) (by omega) ha ha_lt hx
        have hpow_a : ω ^ r < a := pow ha hr_lt_a
        have hωx_eq : ω ^ x = B * ω ^ r := by
          rw [hx_eq, Ordinal.opow_add, ← omegaN_one_pow_eq_opow n]
        have hωx_lt_M : ω ^ x < M := by
          rw [hωx_eq, show M = B * ΩN 1 from omegaN_one_pow_succ n]
          exact (isNormal_mul_right hBpos).strictMono (hpow_a.trans ha_lt)
        rw [Ordinal.mod_eq_of_lt hωx_lt_M, hωx_eq, Ordinal.mul_div_cancel _ hBpos.ne']
        exact hpow_a
  | @add x y _ _ ihx ihy =>
    rw [add_mod_omegaN_one_pow (n + 1) x y]
    split_ifs with hq0
    · rw [add_div_omegaN_one_pow n (x % M) (y % M)]
      split_ifs
      · exact ihx
      · exact plus ha ihx ihy
    · exact ihy

private theorem le_add_mod_omegaN_one_pow (n : ℕ) {D z : O}
    (hz : z < D + ΩN 1 ^ (n : O)) :
    z ≤ D + z % ΩN 1 ^ (n : O) := by
  set M : O := ΩN 1 ^ (n : O)
  have hMpos : (0 : O) < M := omegaN_one_pow_pos n
  have hD_eq : D = M * (D / M) + D % M := (Ordinal.div_add_mod ..).symm
  have hDM : D + M = M * (D / M + 1) := by
    calc D + M = M * (D / M) + (D % M + M) := by conv_lhs => rw [hD_eq, add_assoc]
      _ = M * (D / M) + M := by rw [add_omegaN_one_pow_eq n (Ordinal.mod_lt D hMpos.ne')]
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

/-- **Higher-power diagonalization bound for `floorJoin`:**
if `D + ΩN 1 ^ (n + 1) < ΩN 2` and `∀ q, p ≤ q → q < ΩN 1 → D + ΩN 1 ^ n * q ≤ f q`, then
`D + ΩN 1 ^ (n + 1) ≤ floorJoin 2 0 p f`. -/
theorem add_omegaN_pow_le_floorJoin (n : ℕ) {p D : O} {f : O → O}
    (hD : D + ΩN 1 ^ ((n + 1 : ℕ) : O) < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 → D + ΩN 1 ^ (n : O) * q ≤ f q) :
    D + ΩN 1 ^ ((n + 1 : ℕ) : O) ≤ floorJoin 2 0 p f := by
  set M : O := ΩN 1 ^ ((n + 1 : ℕ) : O)
  set B : O := ΩN 1 ^ (n : O)
  have hBpos : (0 : O) < B := omegaN_one_pow_pos n
  refine le_floorJoin ⟨hD, fun a ea pa ha_lt z hz hc => ?_⟩
  rcases lt_or_ge z D with hzD | _
  · refine ⟨p, pa, ?_⟩
    calc z < D := hzD
      _ ≤ D + B * p := le_self_add
      _ ≤ f p := hf p le_rfl (pa.trans ha_lt)
  · have hdig : (z % M) / B < a := mod_omegaN_pow_div_lt n ea ha_lt hc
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
    have hle : z ≤ D + z % M := le_add_mod_omegaN_one_pow (n + 1) hz
    calc z ≤ D + z % M := hle
      _ < D + B * q := (isNormal_add_right D).strictMono hzm_lt
      _ ≤ f q := hf q (le_max_left _ _) hq_lt_Ω1

end BaseOmega1Digits

/-! ### Section 2: `maxTree` Binary Join, Transfinite `iterOp` / `diagOp` Diagonal Hierarchy,
    and Unconditional Breaking of `Ω₁ · 2`, `Ω₁^n`, and `Ω₁^ω` in `sValAt p` -/

section TransfiniteAskDiagonal

/-- Canonical ask-free level-1 tree realizing any countable ordinal `α < ΩN 1`. -/
noncomputable def askFreeRep (α : O) : Tree (sig 1) :=
  if h : α < ΩN 1 then Classical.choose (exists_askFree1_evalM_eq α h) else .z

theorem askFreeRep_spec {α : O} (h : α < ΩN 1) :
    AF1 (askFreeRep α) ∧ evalM 1 (askFreeRep α) = α := by
  simp only [askFreeRep, dif_pos h]
  exact Classical.choose_spec (exists_askFree1_evalM_eq α h)

/-- Unconditional binary join of two level-1 trees in `stageRel 0`. -/
def maxTree (T u : Tree (sig 1)) : Tree (sig 1) :=
  .lim fun n => match n with | 0 => T | 1 => T | _ => u

theorem stageRel_maxTree_left (x : Tree (sig 0)) (T u : Tree (sig 1)) :
    stageRel 0 x T (maxTree T u) := by
  intro ds c q hq hc u₀ hu₀
  rw [maxTree, evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup
    (fun j => evalM 0 (evalStage 0 ds c u₀ (match j + 1 with | 0 => T | 1 => T | _ => u) x)) 0

theorem stageRel_maxTree_right (x : Tree (sig 0)) (T u : Tree (sig 1)) :
    stageRel 0 x u (maxTree T u) := by
  intro ds c q hq hc u₀ hu₀
  rw [maxTree, evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup
    (fun j => evalM 0 (evalStage 0 ds c u₀ (match j + 1 with | 0 => T | 1 => T | _ => u) x)) 1

theorem stageRel_lim_branch (x : Tree (sig 0)) (f : ℕ → Tree (sig 1)) (n : ℕ) :
    stageRel 0 x (f (n + 1)) (.lim f) := by
  intro ds c q hq hc u₀ hu₀
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c u₀ (f (j + 1)) x)) n

theorem stageRel_trans {x : Tree (sig 0)} {t₁ t₂ t₃ : Tree (sig 1)}
    (h12 : stageRel 0 x t₁ t₂) (h23 : stageRel 0 x t₂ t₃) :
    stageRel 0 x t₁ t₃ :=
  fun ds c q hq hc u₀ hu₀ => (h12 ds c q hq hc u₀ hu₀).trans (h23 ds c q hq hc u₀ hu₀)

/-- Structural iteration of a step operator `step` along an ask-free level-1 tree `y`,
starting from base tree `T` and guarding each step with `maxTree T` so `stageRel 0 x T _` holds
unconditionally. -/
def iterOp (step : Tree (sig 1) → Tree (sig 1)) (T : Tree (sig 1)) :
    Tree (sig 1) → Tree (sig 1)
  | .z => T
  | .s y => maxTree T (step (iterOp step T y))
  | .lim f => .lim fun n => iterOp step T (f n)
  | .ask i f => .ask i fun u => iterOp step T (f u)

theorem stageRel_base_iterOp (step : Tree (sig 1) → Tree (sig 1))
    (x : Tree (sig 0)) (T : Tree (sig 1)) {y : Tree (sig 1)} (hy : AF1 y) :
    stageRel 0 x T (iterOp step T y) := by
  induction y with
  | z => exact fun _ _ _ _ _ _ _ => le_rfl
  | s y _ => exact stageRel_maxTree_left x T (step (iterOp step T y))
  | lim f ih =>
    exact stageRel_trans (ih 1 (hy 1)) (stageRel_lim_branch x (fun n => iterOp step T (f n)) 0)
  | ask _ _ => exact False.elim hy

/-- Family of `iterOp step T y` over `T ∈ P` and ask-free `y` with `evalM 1 y ≥ q`. -/
def IterGe (step : Tree (sig 1) → Tree (sig 1)) (P : Fam (Tree (sig 1))) (q : O) :
    Fam (Tree (sig 1)) :=
  fun v => ∃ T y, P T ∧ AF1 y ∧ q ≤ evalM 1 y ∧ v = iterOp step T y

/-- A step operator `step : Tree (sig 1) → Tree (sig 1)` has uniform family jump `δ`
if it lifts `MultiStrongKF 2 0 _ p D P` to `D + δ` on `{step T | T ∈ P}` at every floor `p`. -/
def HasFamilyJump (δ : O) (step : Tree (sig 1) → Tree (sig 1)) : Prop :=
  ∀ (p D : O) (P : Fam (Tree (sig 1))),
    D + δ < ΩN 2 → MultiStrongKF 2 0 (by omega) p D P →
      MultiStrongKF 2 0 (by omega) p (D + δ) (fun w => ∃ T, P T ∧ w = step T)

theorem hasFamilyJump_succ : HasFamilyJump 1 Tree.s := by
  intro p D P _ hP
  exact multiStrongKF_succ hP

/-- Helper for the successor step of `IterGe`: every `iterOp step T y` with `q + 1 ≤ evalM 1 y`
dominates `step u` for some `u ∈ IterGe step P q` in `stageRel 0`. -/
private theorem iterOp_step_dom (step : Tree (sig 1) → Tree (sig 1))
    {P : Fam (Tree (sig 1))} {T : Tree (sig 1)} (hT : P T)
    {q : O} {y : Tree (sig 1)} (hy : AF1 y) (hq : q + 1 ≤ evalM 1 y)
    (x : Tree (sig 0)) :
    ∃ u, IterGe step P q u ∧ stageRel 0 x (step u) (iterOp step T y) := by
  induction y with
  | z =>
    rw [evalM_zero_tree] at hq
    exact False.elim ((not_lt_of_ge hq) (Order.lt_add_one_iff.mpr (zero_le (a := q))))
  | s y _ =>
    rw [evalM_succ_tree] at hq
    have hqy : q ≤ evalM 1 y := by
      by_contra h
      push Not at h
      have h1 : evalM 1 y + 1 ≤ q := Order.add_one_le_of_lt h
      exact (lt_add_one q).not_ge (hq.trans h1)
    exact ⟨iterOp step T y, ⟨T, y, hT, hy, hqy, rfl⟩, stageRel_maxTree_right x T _⟩
  | lim f ih =>
    rw [evalM_lim_tree] at hq
    have hq_lt : q < ⨆ n : ℕ, evalM 1 (f (n + 1)) := (lt_add_one q).trans_le hq
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hq_lt
    obtain ⟨u, hu, hrel⟩ := ih (n + 1) (hy (n + 1)) (Order.add_one_le_of_lt hn)
    exact ⟨u, hu, stageRel_trans hrel (stageRel_lim_branch x (fun k => iterOp step T (f k)) n)⟩
  | ask _ _ => exact False.elim hy

/-- Transfinite family iteration of any `HasFamilyJump δ step`:
for every `q < ΩN 1` with `D + δ * ΩN 1 < ΩN 2`, `MultiStrongKF 2 0 _ p D P` lifts to
`MultiStrongKF 2 0 _ p (D + δ * q) (IterGe step P q)`. -/
theorem multiStrongKF_iterGe {δ : O} {step : Tree (sig 1) → Tree (sig 1)}
    (hstep : HasFamilyJump δ step) {p D : O} {P : Fam (Tree (sig 1))}
    (hD : D + δ * ΩN 1 < ΩN 2) (hP : MultiStrongKF 2 0 (by omega) p D P) :
    ∀ q < ΩN 1, MultiStrongKF 2 0 (by omega) p (D + δ * q) (IterGe step P q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine multiStrongKF_project hP ?_
    rintro x _ _ ⟨T, y, hT, hy, _, rfl⟩
    exact ⟨T, hT, stageRel_base_iterOp step x T hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hDq_lt : D + δ * q + δ < ΩN 2 := by
      rw [add_assoc, ← mul_add_one]
      exact (add_le_add le_rfl (mul_le_mul_right hq1.le δ)).trans_lt hD
    have hprev := ih hq
    have hjumped := hstep p (D + δ * q) (IterGe step P q) hDq_lt hprev
    rw [mul_add_one, ← add_assoc]
    refine multiStrongKF_project hjumped ?_
    rintro x _ _ ⟨T, y, hT, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOp_step_dom step hT hy hqy x
    exact ⟨step u, ⟨u, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    have hDq_lt : D + δ * q < ΩN 2 :=
      (add_le_add le_rfl (mul_le_mul_right hq.le δ)).trans_lt hD
    rw [multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDq_lt]
    have hsup : D + δ * q ≤ ⨆ r : Set.Iio q, (D + δ * r.val) := by
      rcases eq_zero_or_pos δ with rfl | hδ
      · simp only [zero_mul, add_zero]
        exact Ordinal.le_iSup (fun _ : Set.Iio q => D) ⟨0, hlim.pos⟩
      · have hnorm := (isNormal_add_right D).comp (isNormal_mul_right hδ)
        by_contra hlt
        push Not at hlt
        obtain ⟨y, hy, hby⟩ := O11Gain2.pre hnorm hlim.pos hlt
        have hy1 : y + 1 < q := hlim.succ_lt hy
        have h1 : ⨆ r : Set.Iio q, (D + δ * r.val) < D + δ * (y + 1) := hby (y + 1) (lt_add_one y)
        have h2 : D + δ * (y + 1) ≤ ⨆ r : Set.Iio q, (D + δ * r.val) :=
          Ordinal.le_iSup (fun r : Set.Iio q => D + δ * r.val) ⟨y + 1, hy1⟩
        exact h1.not_ge h2
    refine hsup.trans (Ordinal.iSup_le fun r => ?_)
    have hr_lt : r.val < ΩN 1 := r.2.trans hq
    have hDr_lt : D + δ * r.val < ΩN 2 :=
      (add_le_add le_rfl (mul_le_mul_right hr_lt.le δ)).trans_lt hD
    have hr_le : D + δ * r.val ≤ strAtF 2 0 (by omega) p (IterGe step P r.val) :=
      (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDr_lt _).mp (ih r.val r.2 hr_lt)
    exact hr_le.trans (strAtF_antitone (N := 2) (k := 0) (by omega) p
      fun v ⟨T, y, hT, hy, hqy, hv⟩ => ⟨T, y, hT, hy, r.2.le.trans hqy, hv⟩)

/-- `.ask (newSlot (sig 0))` diagonalization combinator lifting a step operator `step`
to the next `ΩN 1`-power step operator `diagOp step`. -/
noncomputable def diagOp (step : Tree (sig 1) → Tree (sig 1)) (T : Tree (sig 1)) : Tree (sig 1) :=
  .ask (newSlot (sig 0)) fun w =>
    iterOp step T (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) w)))

/-- **Uniform `ΩN 1`-power diagonalization step:**
if `step` has uniform family jump `ΩN 1 ^ n`, then `diagOp step` has uniform family jump
`ΩN 1 ^ (n + 1)` at every floor `p : O`. -/
theorem hasFamilyJump_diagOp (n : ℕ) {step : Tree (sig 1) → Tree (sig 1)}
    (hstep : HasFamilyJump (ΩN 1 ^ (n : O)) step) :
    HasFamilyJump (ΩN 1 ^ ((n + 1 : ℕ) : O)) (diagOp step) := by
  intro p D P hD hP
  let F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
    fun g => ∃ T, P T ∧ g = fun w => iterOp step T (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) w)))
  have hD' : D + ΩN 1 ^ (n : O) * ΩN 1 < ΩN 2 := by
    rwa [← omegaN_one_pow_succ n]
  have hle : D + ΩN 1 ^ ((n + 1 : ℕ) : O) ≤
      floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam F q)) := by
    refine add_omegaN_pow_le_floorJoin n hD fun q hpq hq => ?_
    have hDq_lt : D + ΩN 1 ^ (n : O) * q < ΩN 2 :=
      (add_le_add le_rfl (mul_le_mul_right hq.le _)).trans_lt hD'
    have hPq : MultiStrongKF 2 0 (by omega) q D P := multiStrongKF_weaken hP hpq le_rfl
    have hiter : MultiStrongKF 2 0 (by omega) q (D + ΩN 1 ^ (n : O) * q) (IterGe step P q) :=
      multiStrongKF_iterGe hstep hD' hPq q hq
    have hsub : ∀ v, branchFam F q v → IterGe step P q v := by
      rintro v ⟨g, ⟨T, hT, rfl⟩, x, hx, rfl⟩
      have hx_lt : evalM 0 x < ΩN 1 := evalM_lt_omegaN_succ 0 x
      have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x) = x :=
        cast_cast _ _ x
      have hspec := askFreeRep_spec hx_lt
      refine ⟨T, askFreeRep (evalM 0 x), hT, hspec.1, by rw [hspec.2]; exact hx, ?_⟩
      exact congrArg (fun t => iterOp step T (askFreeRep (evalM 0 t))) hcast
    have hbr : MultiStrongKF 2 0 (by omega) q (D + ΩN 1 ^ (n : O) * q) (branchFam F q) :=
      multiStrongKF_project hiter fun x _ v hv => ⟨v, hsub v hv, (MTest 2 0 (by omega)).refl x v⟩
    exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hDq_lt _).mp hbr
  have hask : MultiStrongKF 2 0 (by omega) p (D + ΩN 1 ^ ((n + 1 : ℕ) : O)) (askFam F) :=
    multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p F) le_rfl hle
  refine multiStrongKF_project hask ?_
  rintro x _ _ ⟨T, hT, rfl⟩
  exact ⟨diagOp step T, ⟨_, ⟨T, hT, rfl⟩, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩

/-- `n`-th level diagonal step operator on `Tree (sig 1)`:
`stepOp 0 = Tree.s` (jump `+ 1 = Ω₁^0`), `stepOp (n + 1) = diagOp (stepOp n)` (jump `+ Ω₁^(n+1)`). -/
noncomputable def stepOp : ℕ → Tree (sig 1) → Tree (sig 1)
  | 0 => Tree.s
  | n + 1 => diagOp (stepOp n)

theorem hasFamilyJump_stepOp (n : ℕ) : HasFamilyJump (ΩN 1 ^ (n : O)) (stepOp n) := by
  induction n with
  | zero =>
    simpa [stepOp] using hasFamilyJump_succ
  | succ n ih =>
    exact hasFamilyJump_diagOp n ih

/-- **Unconditional `ΩN 1 + ΩN 1 ^ n` strength at every floor `p : O`:**
`MultiStrongKF 2 0 _ p (ΩN 1 + ΩN 1 ^ n) (one (stepOp n .z))`. -/
theorem multiStrongKF_stepOp_zero (n : ℕ) (p : O) :
    MultiStrongKF 2 0 (by omega) p (ΩN 1 + ΩN 1 ^ (n : O)) (one (stepOp n .z)) := by
  have hD : ΩN 1 + ΩN 1 ^ (n : O) < ΩN 2 :=
    plus (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2)) (omegaN_one_pow_lt_omegaN_two n)
  have hbase : MultiStrongKF 2 0 (by omega) p (ΩN 1) (one .z) :=
    multiStrongKF_omegaN_all (N := 2) (k := 0) (by omega) p (one .z)
  have h := hasFamilyJump_stepOp n p (ΩN 1) (one .z) hD hbase
  refine multiStrongKF_project h ?_
  rintro x _ _ rfl
  exact ⟨stepOp n .z, ⟨.z, rfl, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩

/-- **Unconditional `sValAt p` lower bound for `stepOp n .z` at every floor `p : O`:**
`ΩN 1 + ΩN 1 ^ n ≤ sValAt p (stepOp n .z)`. -/
theorem omegaN_one_add_pow_le_sValAt (n : ℕ) (p : O) :
    ΩN 1 + ΩN 1 ^ (n : O) ≤ sValAt p (stepOp n .z) := by
  have hlt : ΩN 1 + ΩN 1 ^ (n : O) < ΩN 2 :=
    plus (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2)) (omegaN_one_pow_lt_omegaN_two n)
  exact (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hlt _).mp
    (multiStrongKF_stepOp_zero n p)

/-- Concrete specialization `n = 1`: `stepOp 1 .z` unconditionally breaks `ΩN 1 * 2` in `sValAt p`
at every floor `p : O` (including `p = 0`). -/
theorem omegaN_one_mul_two_le_sValAt (p : O) :
    ΩN 1 * 2 ≤ sValAt p (stepOp 1 .z) := by
  have h := omegaN_one_add_pow_le_sValAt 1 p
  have h2 : ΩN 1 * (2 : O) = ΩN 1 + ΩN 1 := by
    rw [show (2 : O) = 1 + 1 from by norm_num, mul_add, mul_one]
  rw [h2]
  simpa using h

/-- Concrete specialization `n = 2`: `stepOp 2 .z` unconditionally reaches `ΩN 1 ^ 2` in `sValAt p`
at every floor `p : O`. -/
theorem omegaN_one_sq_le_sValAt (p : O) :
    ΩN 1 ^ (2 : O) ≤ sValAt p (stepOp 2 .z) :=
  le_add_self.trans (by simpa using omegaN_one_add_pow_le_sValAt 2 p)

/-- Transfinite level-`n` diagonal tree realizing `ΩN 1 + ΩN 1 ^ n * β` for any `β < ΩN 1`. -/
noncomputable def diagLevel (n : ℕ) (β : O) : Tree (sig 1) :=
  iterOp (stepOp n) .z (askFreeRep β)

theorem omegaN_one_add_pow_mul_le_sValAt (n : ℕ) {β : O} (hβ : β < ΩN 1) (p : O) :
    ΩN 1 + ΩN 1 ^ (n : O) * β ≤ sValAt p (diagLevel n β) := by
  have hD : ΩN 1 + ΩN 1 ^ (n : O) * ΩN 1 < ΩN 2 := by
    rw [← omegaN_one_pow_succ n]
    exact plus (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2))
      (omegaN_one_pow_lt_omegaN_two (n + 1))
  have hlt : ΩN 1 + ΩN 1 ^ (n : O) * β < ΩN 2 :=
    (add_le_add le_rfl (mul_le_mul_right hβ.le _)).trans_lt hD
  have hiter := multiStrongKF_iterGe (hasFamilyJump_stepOp n) hD
    (multiStrongKF_omegaN_all (N := 2) (k := 0) (by omega) p (one .z)) β hβ
  have hspec := askFreeRep_spec hβ
  have hmem : IterGe (stepOp n) (one .z) β (diagLevel n β) :=
    ⟨.z, askFreeRep β, rfl, hspec.1, hspec.2.ge, rfl⟩
  have hone : MultiStrongKAt 2 0 (by omega) p (ΩN 1 + ΩN 1 ^ (n : O) * β) (diagLevel n β) :=
    multiStrongKF_project hiter (by
      rintro x _ _ rfl
      exact ⟨diagLevel n β, hmem, (MTest 2 0 (by omega)).refl x _⟩)
  exact (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hlt _).mp hone

/-- Explicit level-1 tree unconditionally reaching `ΩN 1 ^ ω` in `sValAt p` at every floor `p : O`. -/
noncomputable def diagOmegaPow : Tree (sig 1) :=
  .lim fun n => stepOp n .z

theorem omegaN_one_pow_omega_le_sValAt (p : O) :
    ΩN 1 ^ (ω : O) ≤ sValAt p diagOmegaPow := by
  have hΩ1_gt1 : (1 : O) < ΩN 1 := big (omegaN_succ_E 0)
  have hsup : ΩN 1 ^ (ω : O) ≤ ⨆ n : ℕ, ΩN 1 ^ ((n + 1 : ℕ) : O) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy, hby⟩ := O11Gain2.pre (isNormal_opow hΩ1_gt1) omega0_pos hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hy
    have h1 : ⨆ k : ℕ, ΩN 1 ^ ((k + 1 : ℕ) : O) < ΩN 1 ^ ((n + 1 : ℕ) : O) := by
      apply hby ((n + 1 : ℕ) : O)
      rw [hn]
      exact_mod_cast Nat.lt_succ_self n
    have h2 : ΩN 1 ^ ((n + 1 : ℕ) : O) ≤ ⨆ k : ℕ, ΩN 1 ^ ((k + 1 : ℕ) : O) :=
      Ordinal.le_iSup (fun k : ℕ => ΩN 1 ^ ((k + 1 : ℕ) : O)) n
    exact h1.not_ge h2
  refine hsup.trans (Ordinal.iSup_le fun n => ?_)
  have h1 : ΩN 1 ^ ((n + 1 : ℕ) : O) ≤ sValAt p (stepOp (n + 1) .z) :=
    le_add_self.trans (omegaN_one_add_pow_le_sValAt (n + 1) p)
  have h2 : MultiStrongKAt 2 0 (by omega) p (ΩN 1 ^ ((n + 1 : ℕ) : O)) diagOmegaPow := by
    have hlt := omegaN_one_pow_lt_omegaN_two (n + 1)
    have hm := (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hlt _).mpr h1
    refine multiStrongKF_project hm ?_
    rintro x _ _ rfl
    exact ⟨stepOp (n + 1) .z, rfl, stageRel_lim_branch x (fun k => stepOp k .z) n⟩
  exact (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega)
    (omegaN_one_pow_lt_omegaN_two (n + 1)) _).mp h2

/-- Non-vacuity of the post-band-elimination `aboveSAt p (ΩN 1 * 2)` family at every floor `p : O`. -/
theorem aboveSAt_omegaN_one_mul_two_nonempty (p : O) :
    ∃ T : Tree (sig 1), aboveSAt p (ΩN 1 * 2) T :=
  ⟨stepOp 1 .z, omegaN_one_mul_two_le_sValAt p⟩

/-- Non-vacuity of `aboveSAt p (ΩN 1 ^ ω)` at every floor `p : O`. -/
theorem aboveSAt_omegaN_one_pow_omega_nonempty (p : O) :
    ∃ T : Tree (sig 1), aboveSAt p (ΩN 1 ^ (ω : O)) T :=
  ⟨diagOmegaPow, omegaN_one_pow_omega_le_sValAt p⟩

/-- `stepOp 1 .z` is strictly outside `AskFree1` while attaining `ΩN 1 * 2 ≤ sValAt p (stepOp 1 .z)`. -/
theorem not_askFree1_stepOp_one : ¬ AF1 (stepOp 1 .z) := by
  intro h
  exact h

end TransfiniteAskDiagonal

/-! ### Section 3: Arbitrary-Floor `StabAskAt r₀` Iteration & Breaking the Floor-`0` `threshA0` Ceiling -/

section ArbitraryFloorStabAsk

private theorem algsK_one_eq_local :
    algsK 1 = reqAlgs ⟨0, by simp [sig, extend]⟩
      ((canonEnv 1).R.liftReply ⟨0, by simp [sig, extend]⟩) (nodeAlgs (sig 1)) := by
  have halg : algsK 1 = (canonEnv 1).R.alg ⟨0, by simp [sig, extend]⟩ := rfl
  rw [halg, Ready.alg]
  have hform : (canonEnv 1).G.form ⟨0, by simp [sig, extend]⟩ = none := rfl
  split
  · rfl
  · rename_i j hj
    rw [hform] at hj
    exact absurd hj (by simp)

private theorem algsK_one_b_suc_local (c : C (sig 1)) (y : Tree (sig 1)) :
    (algsK 1).b c (.s y) = fun g x => .lim fun n => dy (fun e => (algsK 1).b e y) c n g x := by
  rw [algsK_one_eq_local]; rfl

private theorem algsK_one_b_lim_local (c : C (sig 1)) (f : ℕ → Tree (sig 1)) :
    (algsK 1).b c (.lim f) = fun g x => .lim fun n => (algsK 1).b c (f n) g x := by
  rw [algsK_one_eq_local]; rfl

private theorem innerAlgK_one_i_suc_local (d t : Tree (sig 2)) :
    (innerAlgK 1).i d (.s t) = .lim (dy (fun u => (innerAlgK 1).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_lim_local (d : Tree (sig 2)) (f : ℕ → Tree (sig 2)) :
    (innerAlgK 1).i d (.lim f) = .lim fun n => (innerAlgK 1).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- Exact `sValAt r₀` invariance for any `q₀ ≤ r₀`-stabilizing `.ask (newSlot (sig 0))` tree
at arbitrary floor `r₀ : O` (with no `< ε₀` restriction). -/
theorem sValAt_ask_stab_eq_of_le {r₀ q₀ : O} (hq₀ : q₀ ≤ r₀)
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀) :
    sValAt r₀ (.ask (newSlot (sig 0)) f) = sValAt r₀ T₀ :=
  ConeDownSTowerEps0Descent.sValAt_ask_stab_eq fun w hw => hstab w (hq₀.trans hw)

/-- **Unconditional arbitrary-floor `gBodiesAt r₀` transfer** for any `q₀ ≤ r₀`-stabilizing
`.ask (newSlot (sig 0))` tree. -/
theorem gBodiesAt_ask_stab_iff {r₀ q₀ p t : O} (hq₀ : q₀ ≤ r₀)
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
    (K : Fam (C (sig 1))) :
    (gBodiesAt r₀).R p t (pair (algsK 1).b K (one (.ask (newSlot (sig 0)) f))) ↔
    (gBodiesAt r₀).R p t (pair (algsK 1).b K (one T₀)) := by
  have hstab' : ∀ w : Tree (sig 0), r₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀ :=
    fun w hw => hstab w (hq₀.trans hw)
  constructor
  · intro h
    apply (gBodiesAt r₀).project h
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨(algsK 1).b c (.ask (newSlot (sig 0)) f), ⟨c, hc, _, rfl, rfl⟩,
      (gBodiesRelAt_ask_stab_both hstab' c x).2⟩
  · intro h
    apply (gBodiesAt r₀).project h
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨(algsK 1).b c T₀, ⟨c, hc, _, rfl, rfl⟩,
      (gBodiesRelAt_ask_stab_both hstab' c x).1⟩

/-- **Unconditional arbitrary-floor `stTAt r₀ m` transfer** for any `q₀ ≤ r₀`-stabilizing
`.ask (newSlot (sig 0))` tree at every stage `m : ℕ`. -/
theorem stTAt_ask_stab_iff (m : ℕ) {r₀ q₀ p t : O} (hq₀ : q₀ ≤ r₀)
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
    (P : Fam (Tree (sig 2))) :
    (stTAt r₀ m).R p t (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (.ask (newSlot (sig 0)) f))) ↔
    (stTAt r₀ m).R p t (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one T₀)) := by
  have hstab' : ∀ w : Tree (sig 0), r₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀ :=
    fun w hw => hstab w (hq₀.trans hw)
  constructor
  · intro h
    apply (stTAt r₀ m).project h
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
    exact ⟨(innerAlgK 1).i a (weaken (.ask (newSlot (sig 0)) f)), ⟨a, ha, _, rfl, rfl⟩, by
      rw [stTAt_r]; exact (sStageRelAt_ask_stab_both hstab' a x).2⟩
  · intro h
    apply (stTAt r₀ m).project h
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
    exact ⟨(innerAlgK 1).i a (weaken T₀), ⟨a, ha, _, rfl, rfl⟩, by
      rw [stTAt_r]; exact (sStageRelAt_ask_stab_both hstab' a x).1⟩

/-- Inductive class `StabAskAt r₀` of level-1 trees built from `.z`, `.s`, countable `.lim`,
and `≤ r₀`-stabilizing `.ask (newSlot (sig 0))` nodes, at **any** floor `r₀ : O`. -/
inductive StabAskAt (r₀ : O) : O → Tree (sig 1) → Prop
  | z : StabAskAt r₀ 0 .z
  | s {r : O} {y : Tree (sig 1)} : StabAskAt r₀ r y → StabAskAt r₀ (r + 1) (.s y)
  | lim {r : O} {rs : ℕ → O} {f : ℕ → Tree (sig 1)}
      (hmem : ∀ n, StabAskAt r₀ (rs n) (f n))
      (hle : r ≤ ⨆ n : ℕ, rs (n + 1)) :
      StabAskAt r₀ r (.lim f)
  | ask_stab {r q₀ : O} (hq₀ : q₀ ≤ r₀)
      {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
      (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
      (hT₀ : StabAskAt r₀ r T₀) :
      StabAskAt r₀ r (.ask (newSlot (sig 0)) f)

theorem stabAskAt_of_askFree1 (r₀ : O) {y : Tree (sig 1)}
    (haf : ConeDownSTowerNodes.AskFree1 y) :
    StabAskAt r₀ (evalM 1 y) y := by
  induction haf with
  | z => rw [evalM_zero_tree]; exact .z
  | s _ ih => rw [evalM_succ_tree]; exact .s ih
  | lim _ ih => rw [evalM_lim_tree]; exact .lim ih le_rfl

theorem stabAskAt_mono_floor {r₀ r₁ r : O} (hr : r₀ ≤ r₁) {y : Tree (sig 1)}
    (hy : StabAskAt r₀ r y) : StabAskAt r₁ r y := by
  induction hy with
  | z => exact .z
  | s _ ih => exact .s ih
  | lim _ hle ih => exact .lim ih hle
  | ask_stab hq₀ hstab _ ih => exact .ask_stab (hq₀.trans hr) hstab ih

theorem stabAskAt_threshStep {r₀ q₀ r : O} (hq₀ : q₀ ≤ r₀) {T₀ : Tree (sig 1)}
    (hT₀ : StabAskAt r₀ r T₀) :
    StabAskAt r₀ r (threshStepTree q₀ T₀) :=
  .ask_stab hq₀ (threshStepTree_stab q₀ T₀) hT₀

/-- **Unconditional arbitrary-floor `gBodiesAt r₀` iteration on `StabAskAt r₀`:**
for every floor `r₀ : O`, every `StabAskAt r₀ r y`, every `GExt` body family `K`,
and every `(gBodiesAt r₀).R p t K`, `pair (algsK 1).b K (one y)` attains strength `t + ω ^ r`. -/
theorem gBodiesAt_of_stabAskAt {r₀ r : O} {y : Tree (sig 1)} (hy : StabAskAt r₀ r y) :
    ∀ {p t : O} {K : Fam (C (sig 1))}, (∀ c, K c → GExt c) → (gBodiesAt r₀).R p t K →
      (gBodiesAt r₀).R p (t + ω ^ r) (pair (algsK 1).b K (one y)) := by
  induction hy with
  | z =>
    intro p t K hK d
    rw [opow_zero]
    refine sTestAt_mono_fam (gBodiesAt r₀) ?_ (gBodiesAt_nodes_zero r₀ hK d)
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨c, hc, .z, trivial, rfl⟩
  | @s r y _ ih =>
    intro p t K hK d
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        (gBodiesAt r₀).R p (t + ω ^ r * (j : O)) H ∧
        ∀ c, K c → H ((fun e => (algsK 1).b e y)^[j] c) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, d, fun _ hc => hc⟩
      | succ j ihj =>
        obtain ⟨H, hH_ext, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        have hH' : ∀ c, pair (algsK 1).b H (one y) c → GExt c := by
          rintro _ ⟨c', hc', w', _, rfl⟩
          exact extStage0_algsK_b_one (hH_ext c' hc') w'
        refine ⟨pair (algsK 1).b H (one y), hH', ih hH_ext rH, fun c hc => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hH c hc, y, rfl, rfl⟩
    have sub (n : ℕ) : SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
        (pair (algsK 1).b K (one (.s y)))
        p (t + ω ^ r * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
      refine ⟨_, hH c hc, ?_⟩
      intro g _ _ w _ ds c₀ r₁ _ _ u₀ _
      rw [algsK_one_b_suc_local, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀
          (dy (fun e => (algsK 1).b e y) c (j + 1) g x) w)) n
    refine (gBodiesAt r₀).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos r omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < t + ω ^ r * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨p, pa, _, hj', sub j⟩
  | @lim r rs f _ hle ih =>
    intro p t K hK d
    have sub (n : ℕ) : SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
        (pair (algsK 1).b K (one (.lim f))) p (t + ω ^ rs (n + 1)) := by
      refine ⟨_, ih (n + 1) hK d, ?_⟩
      rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
      refine ⟨(algsK 1).b c (f (n + 1)), ⟨c, hc, f (n + 1), rfl, rfl⟩, ?_⟩
      intro g _ _ w _ ds c₀ r₁ _ _ u₀ _
      rw [algsK_one_b_lim_local, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c (f (j + 1)) g x) w)) n
    refine (gBodiesAt r₀).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    by_cases hex : ∃ n : ℕ, r ≤ rs (n + 1)
    · obtain ⟨n, hn⟩ := hex
      have hle' : t + ω ^ r ≤ t + ω ^ rs (n + 1) :=
        add_le_add le_rfl (opow_le_opow_right omega0_pos hn)
      exact ⟨p, pa, _, hz.trans_le hle', sub n⟩
    · push Not at hex
      have hr_pos : 0 < r := (zero_le (a := rs 1)).trans_lt (hex 0)
      obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hr_pos hz
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hy.trans_le hle)
      exact ⟨p, pa, _, b (rs (n + 1)) hn, sub n⟩
  | @ask_stab r q₀ hq₀ f T₀ hstab _ ih =>
    intro p t K hK d
    exact (gBodiesAt_ask_stab_iff hq₀ hstab K).mpr (ih hK d)

/-- **Unconditional arbitrary-floor `stTAt r₀ m` iteration on `StabAskAt r₀`:**
for every floor `r₀ : O`, every stage `m : ℕ`, every `StabAskAt r₀ r y`, and every
`(stTAt r₀ m).R p t P`. -/
theorem stTAt_of_stabAskAt (m : ℕ) {r₀ r : O} {y : Tree (sig 1)} (hy : StabAskAt r₀ r y) :
    ∀ {p t : O} {P : Fam (Tree (sig 2))}, (stTAt r₀ m).R p t P →
      (stTAt r₀ m).R p (t + ω ^ r)
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one y)) := by
  induction hy with
  | z =>
    intro p t P d
    rw [opow_zero]
    refine sTestAt_mono_fam (stTAt r₀ m) ?_ (stTAt_nodes_zero r₀ m d)
    rintro _ ⟨a, ha, _, rfl, rfl⟩
    exact ⟨a, ha, .z, trivial, rfl⟩
  | @s r y _ ih =>
    intro p t P d
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (stTAt r₀ m).R p (t + ω ^ r * (j : O)) H ∧
        ∀ a, P a → H ((fun e => (innerAlgK 1).i e (weaken y))^[j] a) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, d, fun _ ha => ha⟩
      | succ j ihj =>
        obtain ⟨H, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (fun a y => (innerAlgK 1).i a (weaken y)) H (one y), ih rH, fun a ha => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hH a ha, y, rfl, rfl⟩
    have sub (n : ℕ) : SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (.s y)))
        p (t + ω ^ r * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, hH a ha, ?_⟩
      rw [stTAt_r]
      intro ds c _ g _ _ w _ ds₀ c₀ r₁ _ _ u₀ _
      dsimp only
      have h1 : (innerAlgK 1).i a (weaken (.s y)) =
          .lim (dy (fun u => (innerAlgK 1).i u (weaken y)) a) :=
        innerAlgK_one_i_suc_local a (weaken y)
      rw [h1]
      have h2 : readScoped (zeroK 1) c (evalFold 1 ds (.lim (dy (fun u => (innerAlgK 1).i u (weaken y)) a))) g x =
          .lim fun j => evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken y)) a j) x :=
        evalStage_lim 1 ds c g (dy (fun u => (innerAlgK 1).i u (weaken y)) a) x
      rw [h2, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken y)) a (j + 1)) x) w)) n
    refine (stTAt r₀ m).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos r omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < t + ω ^ r * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨p, pa, _, hj', sub j⟩
  | @lim r rs f _ hle ih =>
    intro p t P d
    have sub (n : ℕ) : SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (.lim f)))
        p (t + ω ^ rs (n + 1)) := by
      refine ⟨_, ih (n + 1) d, ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨(innerAlgK 1).i a (weaken (f (n + 1))), ⟨a, ha, f (n + 1), rfl, rfl⟩, ?_⟩
      rw [stTAt_r]
      intro ds c _ g _ _ w _ ds₀ c₀ r₁ _ _ u₀ _
      dsimp only
      have h1 : (innerAlgK 1).i a (weaken (.lim f)) =
          .lim fun j => (innerAlgK 1).i a (weaken (f j)) :=
        innerAlgK_one_i_lim_local a (fun j => weaken (f j))
      rw [h1]
      have h2 : readScoped (zeroK 1) c (evalFold 1 ds (.lim fun j => (innerAlgK 1).i a (weaken (f j)))) g x =
          .lim fun j => evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f j))) x :=
        evalStage_lim 1 ds c g (fun j => (innerAlgK 1).i a (weaken (f j))) x
      rw [h2, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (j + 1)))) x) w)) n
    refine (stTAt r₀ m).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    by_cases hex : ∃ n : ℕ, r ≤ rs (n + 1)
    · obtain ⟨n, hn⟩ := hex
      have hle' : t + ω ^ r ≤ t + ω ^ rs (n + 1) :=
        add_le_add le_rfl (opow_le_opow_right omega0_pos hn)
      exact ⟨p, pa, _, hz.trans_le hle', sub n⟩
    · push Not at hex
      have hr_pos : 0 < r := (zero_le (a := rs 1)).trans_lt (hex 0)
      obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hr_pos hz
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hy.trans_le hle)
      exact ⟨p, pa, _, b (rs (n + 1)) hn, sub n⟩
  | @ask_stab r q₀ hq₀ f T₀ hstab _ ih =>
    intro p t P d
    exact (stTAt_ask_stab_iff m hq₀ hstab P).mpr (ih d)

/-- **Unconditional arbitrary-floor `MultiStrongKAt 2 0 _ r₀` orbit reflection on `StabAskAt r₀`:**
for every floor `r₀ : O` and every `StabAskAt r₀ r y`, the `nodeF` orbit of
`(algsK 1).b (muK 1) y (pendingK 1 0)` attains `MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (ω ^ (ω ^ r)))`. -/
theorem multiStrongKAt_of_stabAskAt_orbit {r₀ r : O} {y : Tree (sig 1)} (hy : StabAskAt r₀ r y) :
    MultiStrongKAt 2 0 (by omega) r₀
      (psiN 2 1 (ω ^ (ω ^ r)))
      (nodeF ((algsK 1).b (muK 1) y (pendingK 1 0)) .z .z) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hb := gBodiesAt_of_stabAskAt hy hK (gBodiesAt_muK_one r₀)
  rw [zero_add] at hb
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg : (sGroundAt r₀).R 0 (bill 0 (ω ^ r))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (algsK 1).b (one (muK 1)) (one y))) :=
    hb le_rfl hG (sBaseAt_pendingK_zero r₀)
  have hbill : bill 0 (ω ^ r) = ω ^ (ω ^ r) := by simp [bill]
  rw [hbill] at hg
  have hg1 : (sGroundAt r₀).R 0 (ω ^ (ω ^ r))
      (one ((algsK 1).b (muK 1) y (pendingK 1 0))) := by
    apply (sGroundAt r₀).project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) y,
      ⟨muK 1, rfl, y, rfl, rfl⟩, rfl⟩, (sGroundAt r₀).refl x _⟩
  exact sOrbit_reflectAt hg1

/-- **Sharp floor-`0` vs. floor-`threshA0` contrast:**
At floor `0`, `threshStepTree threshA0 T₀` is capped at `psiN 2 0 (sVal _) ≤ threshA0 < psiN 2 0 (capN 2)`.
At floor `r₀ = threshA0` (which is still sufficient for `L 2 < H 5` via
`ConeDownSTowerFloorBypass.level_two_of_sStartAt_threshA0`), `threshStepTree threshA0 T₀` has
exact `sValAt threshA0` invariance and full `MultiStrongKAt 2 0 _ threshA0` orbit reflection
for every ask-free `T₀`. -/
theorem threshA0_floor0_vs_floorThreshA0 {T₀ : Tree (sig 1)}
    (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    (psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 ∧
      threshA0 < psiN 2 0 (capN 2)) ∧
    (sValAt threshA0 (threshStepTree threshA0 T₀) = sValAt threshA0 T₀ ∧
      MultiStrongKAt 2 0 (by omega) threshA0
        (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))
        (nodeF ((algsK 1).b (muK 1) (threshStepTree threshA0 T₀) (pendingK 1 0)) .z .z)) ∧
    (SStartAt threshA0 → L 2 < H 5) := by
  have hsep := threshA0_floor_separation haf
  refine ⟨⟨by simpa [sValAt_zero_eq_sVal] using hsep.2.2.1, hsep.2.2.2⟩, ?_,
    level_two_of_sStartAt_threshA0⟩
  exact ⟨sValAt_ask_stab_eq_of_le le_rfl (threshStepTree_stab threshA0 T₀),
    multiStrongKAt_of_stabAskAt_orbit (stabAskAt_threshStep le_rfl (stabAskAt_of_askFree1 threshA0 haf))⟩

/-- Concrete specialization at `r₀ = L 1` (also sufficient for `L 2 < H 5` via
`level_two_of_sStartAt_level_one`): every `StabAskAt (L 1) r y` has full `(gBodiesAt (L 1))`,
`(stTAt (L 1) m)`, and `MultiStrongKAt 2 0 _ (L 1) (psiN 2 1 (ω ^ (ω ^ r)))` orbit reflection. -/
theorem level_one_floor_stabAsk_and_bypass {r : O} {y : Tree (sig 1)}
    (hy : StabAskAt (L 1) r y) :
    MultiStrongKAt 2 0 (by omega) (L 1)
      (psiN 2 1 (ω ^ (ω ^ r)))
      (nodeF ((algsK 1).b (muK 1) y (pendingK 1 0)) .z .z) ∧
    (SStartAt (L 1) → L 2 < H 5) :=
  ⟨multiStrongKAt_of_stabAskAt_orbit hy, level_two_of_sStartAt_level_one⟩

end ArbitraryFloorStabAsk

/-! ### Section 4: `R1Calculator` `< ε₀` Verification & `#print axioms` -/

section R1CalcCheck

theorem r1calc_eps0_sanity :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1CalcCheck

end LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal

#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.mod_omegaN_pow_div_lt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.add_omegaN_pow_le_floorJoin
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.hasFamilyJump_diagOp
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.hasFamilyJump_stepOp
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.multiStrongKF_stepOp_zero
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.omegaN_one_add_pow_le_sValAt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.omegaN_one_mul_two_le_sValAt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.omegaN_one_sq_le_sValAt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.omegaN_one_add_pow_mul_le_sValAt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.omegaN_one_pow_omega_le_sValAt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.aboveSAt_omegaN_one_mul_two_nonempty
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.aboveSAt_omegaN_one_pow_omega_nonempty
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.sValAt_ask_stab_eq_of_le
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.gBodiesAt_ask_stab_iff
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.stTAt_ask_stab_iff
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.gBodiesAt_of_stabAskAt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.stTAt_of_stabAskAt
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.multiStrongKAt_of_stabAskAt_orbit
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.threshA0_floor0_vs_floorThreshA0
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.level_one_floor_stabAsk_and_bypass
#print axioms LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal.r1calc_eps0_sanity
