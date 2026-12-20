import LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy

/-!
# CONE (Down Direction, Level 2) — Exact Successor Reflection Characterization,
# General `psiN 2 1`-Gap Remainder & Floor-Join Laws, and Pure Level-1
# Multiplication/Exponentiation Combinators Through `psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0)`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStartAt r₀`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerPsi21GapHierarchy`, directly extending
`LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy`:

- **Section 1 (Exact Successor Reflection Characterization & `nextRef 0 = nextEps`):**
  - `psiN_two_one_succ_eq_iSup_nextRef`: for every `u : O` with `u + 1 < thetaPsi21`,
    `psiN 2 1 (u + 1) = ⨆ n : ℕ, (nextRef u)^[n + 1] (ΩN 1)`.
  - `nextRef_zero_eq_nextEps`: for every `s : O` with `ΩN 1 ≤ s < ΩN 2`,
    `nextRef 0 s = nextEps s`.
  - `psiN_two_one_one_eq_iSup_nextEps`:
    `psiN 2 1 1 = ⨆ n : ℕ, nextEps^[n] (psiN 2 1 0)`.
- **Section 2 (General `psiN 2 1`-Gap `GenHull` Remainder & `nextRef` Floor-Join Laws):**
  - `gap_no_psiN_mul`: for `u < thetaPsi21`, `psiN 2 1 u ≤ γ < psiN 2 1 (u + 1)`, and
    `M < psiN 2 1 0`, `∀ w, psiN 2 1 w < γ * M → psiN 2 1 w ≤ γ`.
  - `mod_mul_nestPow_lt` and `nextRef_add_mul_nestPow_le_floorJoin`: general multiplicative
    nested `ΩN 1`-power remainder and `nextRef` floor-join diagonalization across every
    `psiN 2 1`-gap `[psiN 2 1 u, psiN 2 1 (u + 1))` below `thetaPsi21` (and at `γ = 1`).
  - `mod_opow_nestPow_lt` and `nextRef_add_opow_nestPow_le_floorJoin`: general exponential
    nested `ΩN 1`-power remainder and `nextRef` floor-join diagonalization for `B ^ (β + M)`
    for every `E`-number `B ∈ [psiN 2 1 u, psiN 2 1 (u + 1))` and `β < psiN 2 1 (u + 1)`.
- **Section 3 (Scaled Pure Level-1 Multiplication and Exponentiation Combinators):**
  - `RefFamJumpMul γ k δ H`, `refMulTowerStep H₀ k`, `refMulPsi21ZeroOp : Op 3`:
    reuses `ConeDownSTowerPsi21Zero.diagOpN k` to lift any `RefFamJump 0 γ` operator `H₀`
    to `RefFamJump 0 (γ * psiN 2 1 0)` whenever `γ = ω ^ γ₀` satisfies the gap condition.
  - `RefFamJumpExp B k δ H`, `refExpTowerStep k`, `refExpPsi21ZeroOp : Op 3`:
    reuses `diagOpN (k + 1)` on top of `refMulPsi21ZeroOp` to achieve
    `RefFamJumpExp (psiN 2 1 0) 0 (psiN 2 1 0) (one refExpPsi21ZeroOp)`.
- **Section 4 (Unconditional `sValAt p` Lower Bounds Through `psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0)`):**
  - Uniformly at every floor `p : O` (pure level-1 trees, no `pendingK`, no `zeroK 1`):
    - `psiN 2 1 (psiN 2 1 0 ^ (n + 1)) ≤ sValAt p (refPowSuccTree n)`
    - `psiN 2 1 (psiN 2 1 0 ^ ω) ≤ sValAt p refPowOmegaTree`
    - `psiN 2 1 (psiN 2 1 0 ^ β) ≤ sValAt p (refPowBetaTree β)` for all `β < ΩN 1`
    - `psiN 2 1 (psiN 2 1 0 ^ towerΩ k) ≤ sValAt p (refPowTowerTree k)` for all `k : ℕ`
    - `psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0) ≤ sValAt p refPowPsi21ZeroTree`
    - `aboveSAt_psiN_two_one_pow_psiN_two_one_zero_nonempty`
- **Section 5 (Axiom Audit):** `#print axioms` for all 24 exported theorems.

Honest scope: this module does NOT prove `SStart`, `SStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. `psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0)` is strictly below
`psiN 2 1 (nextEps (psiN 2 1 0))`, `psiN 2 1 (psiN 2 1 1)`, `thetaPsi21 = psiN 2 1 (ΩN 2)`,
`psiN 2 1 (capN 2)`, and `ΩN 2`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerPsi21GapHierarchy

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
open LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk
open LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal
open LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero
open LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

private theorem one_le_of_pos {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

private theorem psiN_two_one_zero_E : E (psiN 2 1 0) := psiN_E 2 1 0

private theorem omegaN_one_lt_psiN_two_one_zero : ΩN 1 < psiN 2 1 0 :=
  (psiN_spec 2 1 0).1

private theorem mul_lt_of_E {b x y : O} (hb : E b) (hx : x < b) (hy : y < b) : x * y < b := by
  calc x * y ≤ ω ^ x * ω ^ y :=
        mul_le_mul' (Ordinal.right_le_opow x one_lt_omega0) (Ordinal.right_le_opow y one_lt_omega0)
    _ = ω ^ (x + y) := (Ordinal.opow_add ..).symm
    _ < b := pow hb (plus hb hx hy)

private theorem opow_lt_of_E {b x y : O} (hb : E b) (hx : x < b) (hy : y < b) : x ^ y < b := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases eq_or_ne y 0 with rfl | hy0
    · rw [Ordinal.opow_zero]; exact big hb
    · rw [Ordinal.zero_opow hy0]; exact ep hb
  · calc x ^ y ≤ (ω ^ x) ^ y :=
          Ordinal.opow_le_opow_left y (Ordinal.right_le_opow x one_lt_omega0)
      _ = ω ^ (x * y) := (Ordinal.opow_mul ..).symm
      _ < b := pow hb (mul_lt_of_E hb hx hy)

private theorem omegaN_one_opow_lt_of_E_gt {b x : O} (hb : E b) (hΩ : ΩN 1 < b) (hx : x < b) :
    ΩN 1 ^ x < b :=
  opow_lt_of_E hb hΩ hx

private theorem omegaN_one_opow_eq (γ : O) : ΩN 1 ^ γ = ω ^ (ΩN 1 * γ) := by
  calc ΩN 1 ^ γ = (ω ^ ΩN 1) ^ γ := by rw [omegaN_succ_E 0]
    _ = ω ^ (ΩN 1 * γ) := (Ordinal.opow_mul ..).symm

private theorem omega0_le_of_E_loc {b : O} (hb : E b) : ω ≤ b := by
  have h1 : (1 : O) < b := big hb
  calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
    _ ≤ ω ^ b := Ordinal.opow_le_opow_right omega0_pos h1.le
    _ = b := hb

private theorem principal_add_omega0_opow_loc (m : O) :
    Ordinal.IsPrincipal (· + ·) (ω ^ m) :=
  Ordinal.isPrincipal_add_omega0_opow m

private theorem le_add_mod_omega0_opow {α m x : O} (hx : x < α + ω ^ m) :
    x ≤ α + x % ω ^ m := by
  rcases lt_or_ge x α with hlt | hge
  · exact hlt.le.trans le_self_add
  · set M : O := ω ^ m
    have hMpos : (0 : O) < M := Ordinal.opow_pos m omega0_pos
    set r : O := x - α
    have hx_eq : x = α + r := (Ordinal.add_sub_cancel_of_le hge).symm
    have hr_lt : r < M := by
      by_contra h
      push Not at h
      exact hx.not_ge (by rw [hx_eq]; exact add_le_add le_rfl h)
    have hrem_lt : α % M + r < M :=
      principal_add_omega0_opow_loc m (Ordinal.mod_lt α hMpos.ne') hr_lt
    have hx_decomp : x = M * (α / M) + (α % M + r) := by
      rw [← add_assoc, Ordinal.div_add_mod α M, ← hx_eq]
    have hmod_eq : x % M = α % M + r := by
      rw [hx_decomp, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hrem_lt]
    rw [hmod_eq, hx_eq]
    exact add_le_add le_rfl le_add_self

private theorem add_mod_omega0_opow (m x y : O) :
    (x + y) % ω ^ m = if y < ω ^ m then (x % ω ^ m + y) % ω ^ m else y % ω ^ m := by
  set M : O := ω ^ m
  have hMpos : (0 : O) < M := Ordinal.opow_pos m omega0_pos
  have hprin := principal_add_omega0_opow_loc m
  split_ifs with hy
  · calc (x + y) % M
        = (M * (x / M) + x % M + y) % M := by rw [Ordinal.div_add_mod x M]
      _ = (M * (x / M) + (x % M + y)) % M := by rw [add_assoc]
      _ = (x % M + y) % M := Ordinal.mul_add_mod_self ..
  · push Not at hy
    have hqpos : (0 : O) < y / M := by
      rw [pos_iff_ne_zero]
      intro h0
      have : y < M := by
        rw [← Ordinal.div_add_mod y M, h0, mul_zero, zero_add]
        exact Ordinal.mod_lt y hMpos.ne'
      exact hy.not_gt this
    have h1q : (1 : O) ≤ y / M := one_le_of_pos hqpos
    have hMy : M * (y / M) = M + M * (y / M - 1) := by
      calc M * (y / M) = M * (1 + (y / M - 1)) := by rw [Ordinal.add_sub_cancel_of_le h1q]
        _ = M * 1 + M * (y / M - 1) := mul_add ..
        _ = M + M * (y / M - 1) := by rw [mul_one]
    have habs : x % M + M * (y / M) = M * (y / M) := by
      rw [hMy, ← add_assoc, hprin.add_eq_right (Ordinal.mod_lt x hMpos.ne')]
    calc (x + y) % M
        = (M * (x / M) + x % M + (M * (y / M) + y % M)) % M := by
            rw [Ordinal.div_add_mod x M, Ordinal.div_add_mod y M]
      _ = (M * (x / M) + (x % M + M * (y / M)) + y % M) % M := by simp only [add_assoc]
      _ = (M * (x / M) + M * (y / M) + y % M) % M := by rw [habs]
      _ = (M * (x / M + y / M) + y % M) % M := by rw [mul_add]
      _ = (y % M) % M := Ordinal.mul_add_mod_self ..
      _ = y % M := Ordinal.mod_eq_of_lt (Ordinal.mod_lt y hMpos.ne')

private theorem omega0_opow_dvd_of_le {m n : O} (h : m ≤ n) : ω ^ m ∣ ω ^ n :=
  ⟨ω ^ (n - m), by rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le h]⟩

private theorem omega0_opow_dvd_of_E_gt {b m : O} (hb : E b) (hm : m < b) : ω ^ m ∣ b := by
  rw [← hb]
  exact omega0_opow_dvd_of_le hm.le

private theorem nestPow_strictMono_loc (bs : List O) : StrictMono (nestPow bs) := by
  induction bs with
  | nil => exact strictMono_id
  | cons β bs ih =>
    intro x y hxy
    exact ((isNormal_opow (big (omegaN_succ_E 0))).strictMono
      ((isNormal_add_right β).strictMono (ih hxy)))

private theorem nestPow_isNormal_loc (bs : List O) : Order.IsNormal (nestPow bs) := by
  induction bs with
  | nil => exact Order.IsNormal.id
  | cons β bs ih =>
    exact ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp ih

private theorem nestPow_eq_omegaN_one_opow (bs : List O) (x : O)
    (hx : ∃ γ : O, x = ΩN 1 ^ γ) : ∃ γ : O, nestPow bs x = ΩN 1 ^ γ := by
  cases bs with
  | nil => exact hx
  | cons β bs => exact ⟨β + nestPow bs x, rfl⟩

private theorem nestPow_pos_loc (bs : List O) {x : O} (hx : 0 < x) : 0 < nestPow bs x := by
  cases bs with
  | nil => exact hx
  | cons β bs => exact Ordinal.opow_pos _ (ep (omegaN_succ_E 0))

private theorem le_nestPow_loc (bs : List O) (x : O) : x ≤ nestPow bs x := by
  induction bs with
  | nil => exact le_rfl
  | cons β bs ih =>
    exact ih.trans (le_add_self.trans (Ordinal.right_le_opow _ (big (omegaN_succ_E 0))))

private theorem omegaN_one_mul_nestPow_loc (bs : List O) (δ : O) :
    ∃ bs' : List O, ∃ δ' : O,
      (∀ x, ΩN 1 * nestPow bs (ΩN 1 ^ δ * x) = nestPow bs' (ΩN 1 ^ δ' * x)) ∧
      ΩN 1 * nestPow bs (ΩN 1 ^ (δ + 1)) = nestPow bs' (ΩN 1 ^ (δ' + 1)) := by
  cases bs with
  | nil =>
    refine ⟨[], 1 + δ, fun x => ?_, ?_⟩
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
    refine ⟨(1 + β) :: bs, δ, fun x => ?_, ?_⟩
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

/-! ## Section 1: Exact Successor Reflection Characterization and `nextRef 0 = nextEps` -/

section SuccessorCharacterization

private theorem nextRef_iter_lt_omegaN_two (u : O) :
    ∀ n : ℕ, (nextRef u)^[n] (ΩN 1) < ΩN 2
  | 0 => omegaN_strictMono (by omega : 1 < 2)
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact (nextRef_spec_all u (nextRef_iter_lt_omegaN_two u n)).2.1

private theorem nextRef_iter_strictMono (u : O) :
    StrictMono (fun n : ℕ => (nextRef u)^[n + 1] (ΩN 1)) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simpa only [Function.iterate_succ_apply'] using
    (nextRef_spec_all u (nextRef_iter_lt_omegaN_two u (n + 1))).1

private theorem nextRef_iter_E (u : O) (n : ℕ) :
    E ((nextRef u)^[n + 1] (ΩN 1)) := by
  rw [Function.iterate_succ_apply']
  exact nextRef_E_all u (nextRef_iter_lt_omegaN_two u n)

/-- **Exact successor reflection characterization:** for every `u : O` with `u + 1 < thetaPsi21`,
`psiN 2 1 (u + 1)` is the exact ω-supremum of iterating `nextRef u` from `ΩN 1`. -/
theorem psiN_two_one_succ_eq_iSup_nextRef {u : O} (hu1 : u + 1 < thetaPsi21) :
    psiN 2 1 (u + 1) = ⨆ n : ℕ, (nextRef u)^[n + 1] (ΩN 1) := by
  set b : O := ⨆ n : ℕ, (nextRef u)^[n + 1] (ΩN 1)
  have hΩ1_lt_b : ΩN 1 < b := by
    have h0 : ΩN 1 < (nextRef u)^[1] (ΩN 1) :=
      (nextRef_spec_all u (omegaN_strictMono (by omega : 1 < 2))).1
    exact h0.trans_le (Ordinal.le_iSup (fun n : ℕ => (nextRef u)^[n + 1] (ΩN 1)) 0)
  have hblim : Order.IsSuccLimit b := by
    refine ⟨not_isMin_of_lt ((zero_le (a := ΩN 1)).trans_lt hΩ1_lt_b), fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hn ((nextRef_iter_strictMono u (Nat.lt_succ_self n)).trans_le
      (Ordinal.le_iSup (fun j : ℕ => (nextRef u)^[j + 1] (ΩN 1)) (n + 1)))
  apply le_antisymm
  · have hE_b : E b := by
      apply le_antisymm
      · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
        refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
        exact (pow (nextRef_iter_E u n) hn).le.trans
          (Ordinal.le_iSup (fun j : ℕ => (nextRef u)^[j + 1] (ΩN 1)) n)
      · exact Ordinal.right_le_opow _ one_lt_omega0
    have href_b : GenReflect [baseN 2] (fsN 2 1) b (u + 1) := by
      rw [GenReflect]
      refine ⟨hE_b, fun v hv _ x hx => ?_⟩
      have hvu : v ≤ u := Order.le_of_lt_add_one hv
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
      have hspec := nextRef_spec_all u (nextRef_iter_lt_omegaN_two u (n + 1))
      have hlt_b : (nextRef u)^[n + 2] (ΩN 1) < b :=
        (nextRef_iter_strictMono u (Nat.lt_succ_self (n + 1))).trans_le
          (Ordinal.le_iSup (fun j : ℕ => (nextRef u)^[j + 1] (ΩN 1)) (n + 2))
      have hstep_gt : x < (nextRef u)^[n + 2] (ΩN 1) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, Function.iterate_succ_apply']
        exact hn.trans hspec.1
      have hstep_ref : GenReflect [baseN 2] (fsN 2 1) ((nextRef u)^[n + 2] (ΩN 1)) v := by
        rw [show n + 2 = (n + 1) + 1 from rfl, Function.iterate_succ_apply']
        exact hspec.2.2.down hvu
      exact ⟨(nextRef u)^[n + 2] (ΩN 1), hstep_gt, hlt_b, hstep_ref⟩
    exact genPsi_le hΩ1_lt_b href_b
  · refine Ordinal.iSup_le fun n => ?_
    have hu_lt : u < u + 1 := lt_add_one u
    have hu_lt_psi : u < psiN 2 1 (u + 1) :=
      hu_lt.trans (lt_of_genReflect_lt_theta hu1 (psiN_spec 2 1 (u + 1)).1 (psiN_spec 2 1 (u + 1)).2.2)
    have hlt_all : ∀ m : ℕ, (nextRef u)^[m] (ΩN 1) < psiN 2 1 (u + 1) := by
      intro m
      induction m with
      | zero => exact (psiN_spec 2 1 (u + 1)).1
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨y, hxy, hy_lt, hy_ref⟩ :=
          (psiN_spec 2 1 (u + 1)).2.2.sub hu_lt (GenHull.old hu_lt_psi) ih
        exact (nextRef_le hxy hy_ref).trans_lt hy_lt
    exact (hlt_all (n + 1)).le

/-- The least ε-number strictly above `s`, defined explicitly as the ω-supremum of
iterating `x ↦ x + ω ^ x` from `s`. -/
noncomputable def nextEps (s : O) : O :=
  ⨆ n : ℕ, (fun x : O => x + ω ^ x)^[n + 1] s

private theorem nextEps_step_lt (s : O) (n : ℕ) :
    (fun x : O => x + ω ^ x)^[n] s < (fun x : O => x + ω ^ x)^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  simpa [add_zero] using
    (isNormal_add_right ((fun x : O => x + ω ^ x)^[n] s)).strictMono
      (Ordinal.opow_pos ((fun x : O => x + ω ^ x)^[n] s) omega0_pos)

theorem lt_nextEps (s : O) : s < nextEps s :=
  (nextEps_step_lt s 0).trans_le
    (Ordinal.le_iSup (fun n : ℕ => (fun x : O => x + ω ^ x)^[n + 1] s) 0)

theorem nextEps_E (s : O) : E (nextEps s) := by
  have hlim : Order.IsSuccLimit (nextEps s) := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt (lt_nextEps s)), fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hn ((nextEps_step_lt s (n + 1)).trans_le
      (Ordinal.le_iSup (fun k : ℕ => (fun y : O => y + ω ^ y)^[k + 1] s) (n + 1)))
  apply le_antisymm
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
    have h1 : ω ^ x ≤ (fun y : O => y + ω ^ y)^[n + 2] s := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Function.iterate_succ_apply']
      exact (Ordinal.opow_le_opow_right omega0_pos hn.le).trans le_add_self
    exact h1.trans (Ordinal.le_iSup (fun k : ℕ => (fun y : O => y + ω ^ y)^[k + 1] s) (n + 1))
  · exact Ordinal.right_le_opow _ one_lt_omega0

theorem nextEps_le_of_E {s b : O} (hb : E b) (hsb : s < b) : nextEps s ≤ b := by
  refine Ordinal.iSup_le fun n => ?_
  have hlt : ∀ m : ℕ, (fun y : O => y + ω ^ y)^[m] s < b := by
    intro m
    induction m with
    | zero => exact hsb
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact plus hb ih (pow hb ih)
  exact (hlt (n + 1)).le

/-- **`nextRef 0 = nextEps` on `[ΩN 1, ΩN 2)`:** since `GenReflect ... b 0 ↔ E b`,
the least `0`-reflecting ordinal above `s` is literally `nextEps s`. -/
theorem nextRef_zero_eq_nextEps {s : O} (hs_lt : s < ΩN 2) :
    nextRef 0 s = nextEps s := by
  apply le_antisymm
  · have hE : E (nextEps s) := nextEps_E s
    have hgt : s < nextEps s := lt_nextEps s
    have href : GenReflect [baseN 2] (fsN 2 1) (nextEps s) 0 := by
      rw [GenReflect]
      exact ⟨hE, fun v hv => False.elim ((not_lt_of_ge (zero_le (a := v))) hv)⟩
    exact nextRef_le hgt href
  · exact nextEps_le_of_E (nextRef_E_all 0 hs_lt) (nextRef_spec_all 0 hs_lt).1

/-- **Explicit `nextEps` characterization of `psiN 2 1 1`:**
`psiN 2 1 1 = ⨆ n : ℕ, nextEps^[n] (psiN 2 1 0)`. -/
theorem psiN_two_one_one_eq_iSup_nextEps :
    psiN 2 1 1 = ⨆ n : ℕ, nextEps^[n] (psiN 2 1 0) := by
  have h1_theta : (0 : O) + 1 < thetaPsi21 := by
    rw [zero_add]
    exact (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have hsucc := psiN_two_one_succ_eq_iSup_nextRef h1_theta
  rw [zero_add] at hsucc
  rw [hsucc]
  have hstep : ∀ n : ℕ, (nextRef 0)^[n + 1] (ΩN 1) = nextEps^[n] (psiN 2 1 0) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      exact nextRef_eq_psiN_all 0
    | succ n ih =>
      calc (nextRef 0)^[n + 2] (ΩN 1)
          = nextRef 0 ((nextRef 0)^[n + 1] (ΩN 1)) := Function.iterate_succ_apply' ..
        _ = nextEps ((nextRef 0)^[n + 1] (ΩN 1)) :=
            nextRef_zero_eq_nextEps (nextRef_iter_lt_omegaN_two 0 (n + 1))
        _ = nextEps (nextEps^[n] (psiN 2 1 0)) := by rw [ih]
        _ = nextEps^[n + 1] (psiN 2 1 0) := (Function.iterate_succ_apply' ..).symm
  simp_rw [hstep]

end SuccessorCharacterization

/-! ## Section 2: General `psiN 2 1`-Gap `GenHull` Remainder & `nextRef` Floor-Join Laws -/

section GapRemainderAndFloorJoin

/-- **Gap non-penetration (multiplicative):** for every `u : O`,
`psiN 2 1 u ≤ γ < psiN 2 1 (u + 1)`, and `M < psiN 2 1 0`, no `psiN 2 1 w`
lies strictly in `(γ, γ * M)`. -/
theorem gap_no_psiN_mul {u γ M : O}
    (hγ_ge : psiN 2 1 u ≤ γ) (hγ_lt : γ < psiN 2 1 (u + 1)) (hM_lt : M < psiN 2 1 0) :
    ∀ w : O, psiN 2 1 w < γ * M → psiN 2 1 w ≤ γ := by
  intro w hw
  have hM_lt_u1 : M < psiN 2 1 (u + 1) := by
    have h0_le : psiN 2 1 0 ≤ psiN 2 1 (u + 1) :=
      genPsi_le (psiN_spec 2 1 (u + 1)).1 ((psiN_spec 2 1 (u + 1)).2.2.down (zero_le (a := u + 1)))
    exact hM_lt.trans_le h0_le
  have hγM_lt : γ * M < psiN 2 1 (u + 1) := mul_lt_of_E (psiN_E 2 1 (u + 1)) hγ_lt hM_lt_u1
  have hw_lt_u1 : psiN 2 1 w < psiN 2 1 (u + 1) := hw.trans hγM_lt
  have hw_le_u : w ≤ u := by
    by_contra hgt
    push Not at hgt
    have hu1_le_w : u + 1 ≤ w := Order.add_one_le_of_lt hgt
    have hge : psiN 2 1 (u + 1) ≤ psiN 2 1 w :=
      genPsi_le (psiN_spec 2 1 w).1 ((psiN_spec 2 1 w).2.2.down hu1_le_w)
    exact hw_lt_u1.not_ge hge
  have hpsi_le : psiN 2 1 w ≤ psiN 2 1 u :=
    genPsi_le (psiN_spec 2 1 u).1 ((psiN_spec 2 1 u).2.2.down hw_le_u)
  exact hpsi_le.trans hγ_ge

/-- **Gap non-penetration (exponential):** for every `u : O`,
`psiN 2 1 u ≤ B < psiN 2 1 (u + 1)`, `β < psiN 2 1 (u + 1)`, and `M < psiN 2 1 0`,
no `psiN 2 1 w` lies strictly in `(B, B ^ (β + M))`. -/
theorem gap_no_psiN_opow {u B β M : O}
    (hB_ge : psiN 2 1 u ≤ B) (hB_lt : B < psiN 2 1 (u + 1))
    (hβ_lt : β < psiN 2 1 (u + 1)) (hM_lt : M < psiN 2 1 0) :
    ∀ w : O, psiN 2 1 w < B ^ (β + M) → psiN 2 1 w ≤ B := by
  intro w hw
  have hM_lt_u1 : M < psiN 2 1 (u + 1) := by
    have h0_le : psiN 2 1 0 ≤ psiN 2 1 (u + 1) :=
      genPsi_le (psiN_spec 2 1 (u + 1)).1 ((psiN_spec 2 1 (u + 1)).2.2.down (zero_le (a := u + 1)))
    exact hM_lt.trans_le h0_le
  have hBpow_lt : B ^ (β + M) < psiN 2 1 (u + 1) :=
    opow_lt_of_E (psiN_E 2 1 (u + 1)) hB_lt (plus (psiN_E 2 1 (u + 1)) hβ_lt hM_lt_u1)
  have hw_lt_u1 : psiN 2 1 w < psiN 2 1 (u + 1) := hw.trans hBpow_lt
  have hw_le_u : w ≤ u := by
    by_contra hgt
    push Not at hgt
    have hu1_le_w : u + 1 ≤ w := Order.add_one_le_of_lt hgt
    have hge : psiN 2 1 (u + 1) ≤ psiN 2 1 w :=
      genPsi_le (psiN_spec 2 1 w).1 ((psiN_spec 2 1 w).2.2.down hu1_le_w)
    exact hw_lt_u1.not_ge hge
  have hpsi_le : psiN 2 1 w ≤ psiN 2 1 u :=
    genPsi_le (psiN_spec 2 1 u).1 ((psiN_spec 2 1 u).2.2.down hw_le_u)
  exact hpsi_le.trans hB_ge

/-- **General multiplicative nested `ΩN 1`-power remainder lemma:**
for every `γ = ω ^ γ₀`, `bs : List O`, `δ : O`, `a : O` (`E a`, `a < ΩN 1`), and `v` in
`GenHull [baseN 2] (fsN 2 0) a`, if `M := nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`,
`γ * M < ΩN 2`, and no `psiN 2 1 w` lies in `(γ, γ * M)`, then
`v % (γ * M) < γ * nestPow bs (ΩN 1 ^ δ * a)`. -/
theorem mod_mul_nestPow_lt (bs : List O) {γ₀ δ a v : O}
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hγM_lt : ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1)) < ΩN 2)
    (hno : ∀ w : O, psiN 2 1 w < ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1)) → psiN 2 1 w ≤ ω ^ γ₀)
    (ea : E a) (ha_lt : a < ΩN 1)
    (hv : GenHull [baseN 2] (fsN 2 0) a v) :
    v % (ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1))) <
      ω ^ γ₀ * nestPow bs (ΩN 1 ^ δ * a) := by
  set γ : O := ω ^ γ₀
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  set L : O := nestPow bs (ΩN 1 ^ δ * a)
  have hγ_pos : (0 : O) < γ := Ordinal.opow_pos γ₀ omega0_pos
  have h1_le_γ : (1 : O) ≤ γ := one_le_of_pos hγ_pos
  obtain ⟨μ, hμ⟩ := nestPow_eq_omegaN_one_opow bs (ΩN 1 ^ (δ + 1)) ⟨δ + 1, rfl⟩
  have hγM_eq : γ * M = ω ^ (γ₀ + ΩN 1 * μ) := by
    change ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1)) = ω ^ (γ₀ + ΩN 1 * μ)
    rw [hμ, omegaN_one_opow_eq, ← Ordinal.opow_add]
  have hL_lt_M : L < M := by
    apply nestPow_strictMono_loc bs
    rw [Ordinal.opow_add, Ordinal.opow_one]
    exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono ha_lt
  have hγL_lt_γM : γ * L < γ * M := (isNormal_mul_right hγ_pos).strictMono hL_lt_M
  have h1_lt_L : (1 : O) < L := by
    have h1a : (1 : O) < a := big ea
    have h1_le_d : (1 : O) ≤ ΩN 1 ^ δ := one_le_of_pos (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))
    have h1_lt_da : (1 : O) < ΩN 1 ^ δ * a := by
      calc (1 : O) < a := h1a
        _ = 1 * a := (one_mul a).symm
        _ ≤ ΩN 1 ^ δ * a := mul_le_mul_left h1_le_d a
    exact h1_lt_da.trans_le (le_nestPow_loc bs _)
  have hγ_lt_γL : γ < γ * L := by
    calc γ = γ * 1 := (mul_one γ).symm
      _ < γ * L := (isNormal_mul_right hγ_pos).strictMono h1_lt_L
  have hγL_pos : (0 : O) < γ * L := hγ_pos.trans hγ_lt_γL
  have hγL_prin : Ordinal.IsPrincipal (· + ·) (γ * L) := by
    cases bs with
    | nil =>
      have hL_eq : γ * L = ω ^ (γ₀ + (ΩN 1 * δ + a)) := by
        show ω ^ γ₀ * (ΩN 1 ^ δ * a) = ω ^ (γ₀ + (ΩN 1 * δ + a))
        conv_lhs => rw [omegaN_one_opow_eq δ, ← ea]
        rw [← Ordinal.opow_add, ← Ordinal.opow_add]
      rw [hL_eq]
      exact principal_add_omega0_opow_loc _
    | cons β bs' =>
      have hL_eq : γ * L = ω ^ (γ₀ + ΩN 1 * (β + nestPow bs' (ΩN 1 ^ δ * a))) := by
        show ω ^ γ₀ * ΩN 1 ^ (β + nestPow bs' (ΩN 1 ^ δ * a)) = _
        rw [omegaN_one_opow_eq, ← Ordinal.opow_add]
      rw [hL_eq]
      exact principal_add_omega0_opow_loc _
  induction hv with
  | @old z hz =>
    have hz_lt_L : z < L := by
      have h1_le_d : (1 : O) ≤ ΩN 1 ^ δ :=
        one_le_of_pos (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))
      have hz_da : z < ΩN 1 ^ δ * a :=
        hz.trans_le (by calc a = 1 * a := (one_mul a).symm
                          _ ≤ ΩN 1 ^ δ * a := mul_le_mul_left h1_le_d a)
      exact hz_da.trans_le (le_nestPow_loc bs _)
    have hz_lt_γL : z < γ * L :=
      hz_lt_L.trans_le (by calc L = 1 * L := (one_mul L).symm
                             _ ≤ γ * L := mul_le_mul_left h1_le_γ L)
    rw [Ordinal.mod_eq_of_lt (hz_lt_γL.trans hγL_lt_γM)]
    exact hz_lt_γL
  | @c c hc =>
    have hc_eq : c = ΩN 2 := by
      simp only [List.mem_singleton, baseN] at hc; exact hc
    rw [hc_eq]
    have hm_lt : γ₀ + ΩN 1 * μ < ΩN 2 :=
      (Ordinal.right_le_opow _ one_lt_omega0).trans_lt (by rw [← hγM_eq]; exact hγM_lt)
    have hdvd : γ * M ∣ ΩN 2 := by
      rw [hγM_eq]
      exact omega0_opow_dvd_of_E_gt (omegaN_succ_E 1) hm_lt
    rw [Ordinal.mod_eq_zero_of_dvd hdvd]
    exact hγL_pos
  | @add x y _ _ ihx ihy =>
    rw [hγM_eq, add_mod_omega0_opow]
    split_ifs with hy
    · have hsum_lt : x % (γ * M) + y < γ * L := by
        have hy_eq : y = y % (γ * M) := (Ordinal.mod_eq_of_lt (by rw [hγM_eq]; exact hy)).symm
        rw [hy_eq]
        exact hγL_prin ihx ihy
      rw [← hγM_eq, Ordinal.mod_eq_of_lt (hsum_lt.trans hγL_lt_γM)]
      exact hsum_lt
    · rw [← hγM_eq]; exact ihy
  | @exp x hx _ =>
    rcases le_or_gt (γ₀ + ΩN 1 * μ) x with hge | hlt_x
    · have hdvd : γ * M ∣ ω ^ x := by
        rw [hγM_eq]; exact omega0_opow_dvd_of_le hge
      rw [Ordinal.mod_eq_zero_of_dvd hdvd]
      exact hγL_pos
    · have hωx_lt_γL : ω ^ x < γ * L := by
        cases bs with
        | nil =>
          have hμ_eq : μ = δ + 1 := by
            simp only [nestPow] at hμ
            exact (isNormal_opow (big (omegaN_succ_E 0))).strictMono.injective hμ.symm
          have hlt_x' : x < (γ₀ + ΩN 1 * δ) + ΩN 1 := by
            rw [hμ_eq, mul_add, mul_one, ← add_assoc] at hlt_x
            exact hlt_x
          have hx_le : x ≤ (γ₀ + ΩN 1 * δ) + x % ΩN 1 := by
            have hΩ1 : ΩN 1 = ω ^ ΩN 1 := (omegaN_succ_E 0).symm
            rw [hΩ1] at hlt_x' ⊢
            exact le_add_mod_omega0_opow hlt_x'
          have hmod_lt : x % ΩN 1 < a := by
            have h0 : nestPow [] (ΩN 1 ^ ((0 : O) + 1)) < psiN 2 1 0 := by
              simp only [nestPow, zero_add, Ordinal.opow_one]
              exact omegaN_one_lt_psiN_two_one_zero
            have hm := mod_nestPow_lt [] h0 ea ha_lt hx
            simp only [nestPow, zero_add, Ordinal.opow_one, Ordinal.opow_zero, one_mul] at hm
            exact hm
          have hωx_le : ω ^ x ≤ γ * ΩN 1 ^ δ * ω ^ (x % ΩN 1) := by
            calc ω ^ x ≤ ω ^ ((γ₀ + ΩN 1 * δ) + x % ΩN 1) :=
                  Ordinal.opow_le_opow_right omega0_pos hx_le
              _ = ω ^ γ₀ * ω ^ (ΩN 1 * δ) * ω ^ (x % ΩN 1) := by
                  rw [Ordinal.opow_add, Ordinal.opow_add]
              _ = γ * ΩN 1 ^ δ * ω ^ (x % ΩN 1) := by rw [← omegaN_one_opow_eq δ]
          have hωr_lt : ω ^ (x % ΩN 1) < a := pow ea hmod_lt
          calc ω ^ x ≤ γ * ΩN 1 ^ δ * ω ^ (x % ΩN 1) := hωx_le
            _ < γ * ΩN 1 ^ δ * a :=
                (isNormal_mul_right (mul_pos hγ_pos (Ordinal.opow_pos δ (ep (omegaN_succ_E 0))))).strictMono hωr_lt
            _ = γ * (ΩN 1 ^ δ * a) := mul_assoc ..
        | cons β bs' =>
          have hμ_eq : μ = β + nestPow bs' (ΩN 1 ^ (δ + 1)) := by
            simp only [nestPow] at hμ
            exact (isNormal_opow (big (omegaN_succ_E 0))).strictMono.injective hμ.symm
          obtain ⟨bs'', δ'', hbs''_x, hbs''_M⟩ := omegaN_one_mul_nestPow_loc bs' δ
          have hμ_lt : μ < psiN 2 1 0 :=
            (Ordinal.right_le_opow μ (big (omegaN_succ_E 0))).trans_lt (by rw [← hμ]; exact hM_lt)
          have hinner_lt : nestPow bs'' (ΩN 1 ^ (δ'' + 1)) < psiN 2 1 0 := by
            rw [← hbs''_M]
            exact mul_lt_of_E psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
              (le_add_self.trans_lt (by rw [← hμ_eq]; exact hμ_lt))
          have hlt_x' : x < (γ₀ + ΩN 1 * β) + nestPow bs'' (ΩN 1 ^ (δ'' + 1)) := by
            rw [hμ_eq, mul_add, ← add_assoc, hbs''_M] at hlt_x
            exact hlt_x
          obtain ⟨ν, hν⟩ := nestPow_eq_omegaN_one_opow bs'' (ΩN 1 ^ (δ'' + 1)) ⟨δ'' + 1, rfl⟩
          have hx_le : x ≤ (γ₀ + ΩN 1 * β) + x % nestPow bs'' (ΩN 1 ^ (δ'' + 1)) := by
            rw [hν, omegaN_one_opow_eq] at hlt_x' ⊢
            exact le_add_mod_omega0_opow hlt_x'
          have hmod_lt : x % nestPow bs'' (ΩN 1 ^ (δ'' + 1)) < nestPow bs'' (ΩN 1 ^ δ'' * a) :=
            mod_nestPow_lt bs'' hinner_lt ea ha_lt hx
          have hx_lt_exp : x < γ₀ + ΩN 1 * (β + nestPow bs' (ΩN 1 ^ δ * a)) := by
            calc x ≤ (γ₀ + ΩN 1 * β) + x % nestPow bs'' (ΩN 1 ^ (δ'' + 1)) := hx_le
              _ < (γ₀ + ΩN 1 * β) + nestPow bs'' (ΩN 1 ^ δ'' * a) :=
                  (isNormal_add_right _).strictMono hmod_lt
              _ = (γ₀ + ΩN 1 * β) + ΩN 1 * nestPow bs' (ΩN 1 ^ δ * a) := by rw [hbs''_x a]
              _ = γ₀ + ΩN 1 * (β + nestPow bs' (ΩN 1 ^ δ * a)) := by rw [add_assoc, ← mul_add]
          calc ω ^ x < ω ^ (γ₀ + ΩN 1 * (β + nestPow bs' (ΩN 1 ^ δ * a))) :=
                (isNormal_opow one_lt_omega0).strictMono hx_lt_exp
            _ = γ * ΩN 1 ^ (β + nestPow bs' (ΩN 1 ^ δ * a)) := by
                rw [Ordinal.opow_add, ← omegaN_one_opow_eq]
      rw [Ordinal.mod_eq_of_lt (hωx_lt_γL.trans hγL_lt_γM)]
      exact hωx_lt_γL
  | @app g w hgf _ _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq]
    rcases le_or_gt (γ * M) (psiN 2 1 w) with hge | hlt_w
    · have hm_le : γ₀ + ΩN 1 * μ ≤ psiN 2 1 w :=
        (Ordinal.right_le_opow _ one_lt_omega0).trans (by rw [← hγM_eq]; exact hge)
      have hdvd : γ * M ∣ psiN 2 1 w := by
        rw [hγM_eq, ← psiN_E 2 1 w]
        exact omega0_opow_dvd_of_le hm_le
      rw [Ordinal.mod_eq_zero_of_dvd hdvd]
      exact hγL_pos
    · have hle_γ : psiN 2 1 w ≤ γ := hno w hlt_w
      rw [Ordinal.mod_eq_of_lt hlt_w]
      exact hle_γ.trans_lt hγ_lt_γL

/-- **General exponential nested `ΩN 1`-power remainder lemma:**
for every `E`-number `B ≥ psiN 2 1 0`, `β : O`, `bs : List O`, `δ : O`, `a : O`
(`E a`, `a < ΩN 1`), and `v` in `GenHull [baseN 2] (fsN 2 0) a`, if
`M := nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`, `B ^ (β + M) < ΩN 2`, and no `psiN 2 1 w`
lies in `(B, B ^ (β + M))`, then
`v % (B ^ (β + M)) < B ^ (β + nestPow bs (ΩN 1 ^ δ * a))`. -/
theorem mod_opow_nestPow_lt (bs : List O) {B β δ a v : O}
    (hEB : E B) (hB_ge : psiN 2 1 0 ≤ B)
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hBpow_lt : B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1))) < ΩN 2)
    (hno : ∀ w : O, psiN 2 1 w < B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1))) → psiN 2 1 w ≤ B)
    (ea : E a) (ha_lt : a < ΩN 1)
    (hv : GenHull [baseN 2] (fsN 2 0) a v) :
    v % (B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1)))) <
      B ^ (β + nestPow bs (ΩN 1 ^ δ * a)) := by
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  set L : O := nestPow bs (ΩN 1 ^ δ * a)
  have h1B : (1 : O) < B := big hEB
  have hBpos : (0 : O) < B := ep hEB
  have hBM_eq : B ^ (β + M) = ω ^ (B * (β + M)) := by
    conv_lhs => rw [← hEB]
    rw [← Ordinal.opow_mul]
  have hBL_eq : B ^ (β + L) = ω ^ (B * (β + L)) := by
    conv_lhs => rw [← hEB]
    rw [← Ordinal.opow_mul]
  have hL_lt_M : L < M := by
    apply nestPow_strictMono_loc bs
    rw [Ordinal.opow_add, Ordinal.opow_one]
    exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono ha_lt
  have hBL_lt_BM : B ^ (β + L) < B ^ (β + M) :=
    (isNormal_opow h1B).strictMono ((isNormal_add_right β).strictMono hL_lt_M)
  have h1_lt_L : (1 : O) < L := by
    have h1_le_d : (1 : O) ≤ ΩN 1 ^ δ := one_le_of_pos (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))
    have h1_lt_da : (1 : O) < ΩN 1 ^ δ * a := by
      calc (1 : O) < a := big ea
        _ = 1 * a := (one_mul a).symm
        _ ≤ ΩN 1 ^ δ * a := mul_le_mul_left h1_le_d a
    exact h1_lt_da.trans_le (le_nestPow_loc bs _)
  have hB_lt_BL : B < B ^ (β + L) := by
    calc B = B ^ (1 : O) := (Ordinal.opow_one B).symm
      _ < B ^ (β + L) := (isNormal_opow h1B).strictMono (h1_lt_L.trans_le le_add_self)
  have hBL_pos : (0 : O) < B ^ (β + L) := hBpos.trans hB_lt_BL
  have hBL_prin : Ordinal.IsPrincipal (· + ·) (B ^ (β + L)) := by
    rw [hBL_eq]; exact principal_add_omega0_opow_loc _
  have hBM_mul_lt_pow : B * M < B ^ (β + M) := by
    have hM_lt_B : M < B := hM_lt.trans_le hB_ge
    have h2_le_M : (2 : O) ≤ M := by
      have hΩ1_le : ΩN 1 ≤ M := by
        have h1 : (1 : O) ≤ δ + 1 := le_add_self
        calc ΩN 1 = ΩN 1 ^ (1 : O) := (Ordinal.opow_one _).symm
          _ ≤ ΩN 1 ^ (δ + 1) := Ordinal.opow_le_opow_right (ep (omegaN_succ_E 0)) h1
          _ ≤ M := le_nestPow_loc bs _
      have h2_lt_Ω1 : (2 : O) < ΩN 1 :=
        (Ordinal.natCast_lt_omega0 2).trans_le (omega0_le_of_E_loc (omegaN_succ_E 0))
      exact h2_lt_Ω1.le.trans hΩ1_le
    calc B * M < B * B := (isNormal_mul_right hBpos).strictMono hM_lt_B
      _ = B ^ (2 : O) := by
          rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      _ ≤ B ^ M := Ordinal.opow_le_opow_right hBpos h2_le_M
      _ ≤ B ^ (β + M) := Ordinal.opow_le_opow_right hBpos le_add_self
  have hBM_mul_lt_Ω2 : ω ^ B * M < ΩN 2 := by
    rw [hEB]; exact hBM_mul_lt_pow.trans hBpow_lt
  have hno_mul : ∀ w : O, psiN 2 1 w < ω ^ B * M → psiN 2 1 w ≤ ω ^ B := by
    intro w hw
    rw [hEB] at hw ⊢
    exact hno w (hw.trans hBM_mul_lt_pow)
  obtain ⟨μ, hμ⟩ := nestPow_eq_omegaN_one_opow bs (ΩN 1 ^ (δ + 1)) ⟨δ + 1, rfl⟩
  have hBmulM_eq : B * M = ω ^ (B + ΩN 1 * μ) := by
    change B * nestPow bs (ΩN 1 ^ (δ + 1)) = ω ^ (B + ΩN 1 * μ)
    conv_lhs => rw [← hEB, hμ, omegaN_one_opow_eq]
    rw [← Ordinal.opow_add]
  induction hv with
  | @old z hz =>
    have hz_lt_B : z < B := (hz.trans ha_lt).trans (omegaN_one_lt_psiN_two_one_zero.trans_le hB_ge)
    have hz_lt_BL : z < B ^ (β + L) := hz_lt_B.trans hB_lt_BL
    rw [Ordinal.mod_eq_of_lt (hz_lt_BL.trans hBL_lt_BM)]
    exact hz_lt_BL
  | @c c hc =>
    have hc_eq : c = ΩN 2 := by
      simp only [List.mem_singleton, baseN] at hc; exact hc
    rw [hc_eq]
    have hm_lt : B * (β + M) < ΩN 2 :=
      (Ordinal.right_le_opow _ one_lt_omega0).trans_lt (by rw [← hBM_eq]; exact hBpow_lt)
    have hdvd : B ^ (β + M) ∣ ΩN 2 := by
      rw [hBM_eq]
      exact omega0_opow_dvd_of_E_gt (omegaN_succ_E 1) hm_lt
    rw [Ordinal.mod_eq_zero_of_dvd hdvd]
    exact hBL_pos
  | @add x y _ _ ihx ihy =>
    rw [hBM_eq, add_mod_omega0_opow]
    split_ifs with hy
    · have hsum_lt : x % (B ^ (β + M)) + y < B ^ (β + L) := by
        have hy_eq : y = y % (B ^ (β + M)) :=
          (Ordinal.mod_eq_of_lt (by rw [hBM_eq]; exact hy)).symm
        rw [hy_eq]
        exact hBL_prin ihx ihy
      rw [← hBM_eq, Ordinal.mod_eq_of_lt (hsum_lt.trans hBL_lt_BM)]
      exact hsum_lt
    · rw [← hBM_eq]; exact ihy
  | @exp x hx _ =>
    rcases le_or_gt (B * (β + M)) x with hge | hlt_x
    · have hdvd : B ^ (β + M) ∣ ω ^ x := by
        rw [hBM_eq]; exact omega0_opow_dvd_of_le hge
      rw [Ordinal.mod_eq_zero_of_dvd hdvd]
      exact hBL_pos
    · have hlt_x' : x < B * β + B * M := by rw [← mul_add]; exact hlt_x
      have hx_le : x ≤ B * β + x % (B * M) := by
        rw [hBmulM_eq] at hlt_x' ⊢
        exact le_add_mod_omega0_opow hlt_x'
      have hmod_lt : x % (B * M) < B * L := by
        have hm := mod_mul_nestPow_lt bs hM_lt hBM_mul_lt_Ω2 hno_mul ea ha_lt hx
        rw [hEB] at hm
        exact hm
      have hx_lt_exp : x < B * (β + L) := by
        calc x ≤ B * β + x % (B * M) := hx_le
          _ < B * β + B * L := (isNormal_add_right _).strictMono hmod_lt
          _ = B * (β + L) := (mul_add ..).symm
      have hωx_lt_BL : ω ^ x < B ^ (β + L) := by
        rw [hBL_eq]
        exact (isNormal_opow one_lt_omega0).strictMono hx_lt_exp
      rw [Ordinal.mod_eq_of_lt (hωx_lt_BL.trans hBL_lt_BM)]
      exact hωx_lt_BL
  | @app g w hgf _ _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq]
    rcases le_or_gt (B ^ (β + M)) (psiN 2 1 w) with hge | hlt_w
    · have hm_le : B * (β + M) ≤ psiN 2 1 w :=
        (Ordinal.right_le_opow _ one_lt_omega0).trans (by rw [← hBM_eq]; exact hge)
      have hdvd : B ^ (β + M) ∣ psiN 2 1 w := by
        rw [hBM_eq, ← psiN_E 2 1 w]
        exact omega0_opow_dvd_of_le hm_le
      rw [Ordinal.mod_eq_zero_of_dvd hdvd]
      exact hBL_pos
    · have hle_B : psiN 2 1 w ≤ B := hno w hlt_w
      rw [Ordinal.mod_eq_of_lt hlt_w]
      exact hle_B.trans_lt hB_lt_BL

/-- **Multiplicative `nextRef` floor-join diagonalization:**
for every `γ = ω ^ γ₀`, `bs : List O`, `δ α p s : O`, and `f : O → O`, if
`M := nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`, no `psiN 2 1 w` lies in `(γ, γ * M)`,
`α + γ * M < thetaPsi21`, `ΩN 1 ≤ s < ΩN 2`, and
`∀ q, p ≤ q → q < ΩN 1 → nextRef (α + γ * nestPow bs (ΩN 1 ^ δ * q)) s ≤ f q`,
then `nextRef (α + γ * M) s ≤ floorJoin 2 0 p f`. -/
theorem nextRef_add_mul_nestPow_le_floorJoin (bs : List O) {γ₀ δ α p s : O} {f : O → O}
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hno : ∀ w : O, psiN 2 1 w < ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1)) → psiN 2 1 w ≤ ω ^ γ₀)
    (hαM_theta : α + ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1)) < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 →
      nextRef (α + ω ^ γ₀ * nestPow bs (ΩN 1 ^ δ * q)) s ≤ f q) :
    nextRef (α + ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1))) s ≤ floorJoin 2 0 p f := by
  set γ : O := ω ^ γ₀
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  have hγ_pos : (0 : O) < γ := Ordinal.opow_pos γ₀ omega0_pos
  have hγM_lt_Ω2 : γ * M < ΩN 2 :=
    (le_add_self.trans_lt hαM_theta).trans thetaPsi21_lt_omegaN_two
  obtain ⟨μ, hμ⟩ := nestPow_eq_omegaN_one_opow bs (ΩN 1 ^ (δ + 1)) ⟨δ + 1, rfl⟩
  have hγM_eq : γ * M = ω ^ (γ₀ + ΩN 1 * μ) := by
    change ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1)) = ω ^ (γ₀ + ΩN 1 * μ)
    rw [hμ, omegaN_one_opow_eq, ← Ordinal.opow_add]
  refine le_floorJoin ⟨(nextRef_spec_all _ hs_lt).2.1, fun a ea pa ha_lt z hz hzh => ?_⟩
  suffices h : ∃ q, p ≤ q ∧ q < a ∧ z < nextRef (α + γ * nestPow bs (ΩN 1 ^ δ * q)) s by
    obtain ⟨q, hpq, hqa, hzq⟩ := h
    exact ⟨q, hqa, hzq.trans_le (hf q hpq (hqa.trans ha_lt))⟩
  induction hzh with
  | @old x hx =>
    exact ⟨p, le_rfl, pa, (hx.trans ha_lt).trans (hs_ge.trans_lt (nextRef_spec_all _ hs_lt).1)⟩
  | @c c hc =>
    have hc_eq : c = ΩN 2 := by simp only [List.mem_singleton, baseN] at hc; exact hc
    rw [hc_eq] at hz
    exact False.elim ((nextRef_spec_all _ hs_lt).2.1.not_gt hz)
  | @add x y _ _ ihx ihy =>
    obtain ⟨q₁, hp₁, hq₁, hxq⟩ := ihx (le_self_add.trans_lt hz)
    obtain ⟨q₂, hp₂, hq₂, hyq⟩ := ihy (le_add_self.trans_lt hz)
    let q : O := max q₁ q₂
    refine ⟨q, hp₁.trans (le_max_left _ _), max_lt hq₁ hq₂, ?_⟩
    have hm₁ : α + γ * nestPow bs (ΩN 1 ^ δ * q₁) ≤ α + γ * nestPow bs (ΩN 1 ^ δ * q) :=
      add_le_add le_rfl (mul_le_mul_right
        ((nestPow_strictMono_loc bs).monotone (mul_le_mul_right (le_max_left _ _) _)) γ)
    have hm₂ : α + γ * nestPow bs (ΩN 1 ^ δ * q₂) ≤ α + γ * nestPow bs (ΩN 1 ^ δ * q) :=
      add_le_add le_rfl (mul_le_mul_right
        ((nestPow_strictMono_loc bs).monotone (mul_le_mul_right (le_max_right _ _) _)) γ)
    exact plus (nextRef_E_all _ hs_lt)
      (hxq.trans_le (nextRef_mono_left_all hs_lt hm₁))
      (hyq.trans_le (nextRef_mono_left_all hs_lt hm₂))
  | @exp x _ ihx =>
    obtain ⟨q, hpq, hqa, hxq⟩ := ihx ((Ordinal.right_le_opow x one_lt_omega0).trans_lt hz)
    exact ⟨q, hpq, hqa, pow (nextRef_E_all _ hs_lt) hxq⟩
  | @app g v hgf hv _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq] at hz ⊢
    rcases le_or_gt (psiN 2 1 v) s with hle | hgt
    · exact ⟨p, le_rfl, pa, hle.trans_lt (nextRef_spec_all _ hs_lt).1⟩
    · have hv_lt : v < α + γ * M := by
        by_contra hge
        push Not at hge
        exact hz.not_ge (nextRef_le hgt ((psiN_spec 2 1 v).2.2.down hge))
      have hmod : v % (γ * M) < γ * nestPow bs (ΩN 1 ^ δ * a) :=
        mod_mul_nestPow_lt bs hM_lt hγM_lt_Ω2 hno ea ha_lt hv
      have hnorm : Order.IsNormal (fun q => γ * nestPow bs (ΩN 1 ^ δ * q)) :=
        (isNormal_mul_right hγ_pos).comp ((nestPow_isNormal_loc bs).comp
          (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))))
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
      have hqa : q < a := max_lt pa (hlim_a.succ_lt hq₀_lt)
      have hvm_lt : v % (γ * M) < γ * nestPow bs (ΩN 1 ^ δ * q) :=
        hq₀_gt q ((lt_add_one q₀).trans_le (le_max_right _ _))
      have hv_le : v ≤ α + v % (γ * M) := by
        rw [hγM_eq] at hv_lt ⊢
        exact le_add_mod_omega0_opow hv_lt
      have hv_lt_q : v < α + γ * nestPow bs (ΩN 1 ^ δ * q) :=
        hv_le.trans_lt ((isNormal_add_right α).strictMono hvm_lt)
      have hq_lt_M : nestPow bs (ΩN 1 ^ δ * q) < M := by
        apply nestPow_strictMono_loc bs
        have hq_lt_Ω1 : q < ΩN 1 := hqa.trans ha_lt
        rw [Ordinal.opow_add, Ordinal.opow_one]
        exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono hq_lt_Ω1
      have hαq_theta : α + γ * nestPow bs (ΩN 1 ^ δ * q) < thetaPsi21 :=
        ((isNormal_add_right α).strictMono ((isNormal_mul_right hγ_pos).strictMono hq_lt_M)).trans
          hαM_theta
      exact ⟨q, le_max_left _ _, hqa,
        psiN_two_one_lt_nextRef_of_lt hv_lt_q hαq_theta hs_ge hs_lt⟩

/-- **Exponential `nextRef` floor-join diagonalization:**
for every `E`-number `B ≥ psiN 2 1 0`, `β : O`, `bs : List O`, `δ α p s : O`, and `f : O → O`,
if `M := nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`, no `psiN 2 1 w` lies in `(B, B ^ (β + M))`,
`α + B ^ (β + M) < thetaPsi21`, `ΩN 1 ≤ s < ΩN 2`, and
`∀ q, p ≤ q → q < ΩN 1 → nextRef (α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q))) s ≤ f q`,
then `nextRef (α + B ^ (β + M)) s ≤ floorJoin 2 0 p f`. -/
theorem nextRef_add_opow_nestPow_le_floorJoin (bs : List O) {B β δ α p s : O} {f : O → O}
    (hEB : E B) (hB_ge : psiN 2 1 0 ≤ B)
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hno : ∀ w : O, psiN 2 1 w < B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1))) → psiN 2 1 w ≤ B)
    (hαM_theta : α + B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1))) < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 →
      nextRef (α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q))) s ≤ f q) :
    nextRef (α + B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1)))) s ≤ floorJoin 2 0 p f := by
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  have h1B : (1 : O) < B := big hEB
  have hBpow_lt_Ω2 : B ^ (β + M) < ΩN 2 :=
    (le_add_self.trans_lt hαM_theta).trans thetaPsi21_lt_omegaN_two
  have hBM_eq : B ^ (β + M) = ω ^ (B * (β + M)) := by
    conv_lhs => rw [← hEB]
    rw [← Ordinal.opow_mul]
  refine le_floorJoin ⟨(nextRef_spec_all _ hs_lt).2.1, fun a ea pa ha_lt z hz hzh => ?_⟩
  suffices h : ∃ q, p ≤ q ∧ q < a ∧ z < nextRef (α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q))) s by
    obtain ⟨q, hpq, hqa, hzq⟩ := h
    exact ⟨q, hqa, hzq.trans_le (hf q hpq (hqa.trans ha_lt))⟩
  induction hzh with
  | @old x hx =>
    exact ⟨p, le_rfl, pa, (hx.trans ha_lt).trans (hs_ge.trans_lt (nextRef_spec_all _ hs_lt).1)⟩
  | @c c hc =>
    have hc_eq : c = ΩN 2 := by simp only [List.mem_singleton, baseN] at hc; exact hc
    rw [hc_eq] at hz
    exact False.elim ((nextRef_spec_all _ hs_lt).2.1.not_gt hz)
  | @add x y _ _ ihx ihy =>
    obtain ⟨q₁, hp₁, hq₁, hxq⟩ := ihx (le_self_add.trans_lt hz)
    obtain ⟨q₂, hp₂, hq₂, hyq⟩ := ihy (le_add_self.trans_lt hz)
    let q : O := max q₁ q₂
    refine ⟨q, hp₁.trans (le_max_left _ _), max_lt hq₁ hq₂, ?_⟩
    have hm₁ : α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q₁)) ≤
        α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q)) :=
      add_le_add le_rfl (Ordinal.opow_le_opow_right (ep hEB)
        (add_le_add le_rfl ((nestPow_strictMono_loc bs).monotone
          (mul_le_mul_right (le_max_left _ _) _))))
    have hm₂ : α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q₂)) ≤
        α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q)) :=
      add_le_add le_rfl (Ordinal.opow_le_opow_right (ep hEB)
        (add_le_add le_rfl ((nestPow_strictMono_loc bs).monotone
          (mul_le_mul_right (le_max_right _ _) _))))
    exact plus (nextRef_E_all _ hs_lt)
      (hxq.trans_le (nextRef_mono_left_all hs_lt hm₁))
      (hyq.trans_le (nextRef_mono_left_all hs_lt hm₂))
  | @exp x _ ihx =>
    obtain ⟨q, hpq, hqa, hxq⟩ := ihx ((Ordinal.right_le_opow x one_lt_omega0).trans_lt hz)
    exact ⟨q, hpq, hqa, pow (nextRef_E_all _ hs_lt) hxq⟩
  | @app g v hgf hv _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq] at hz ⊢
    rcases le_or_gt (psiN 2 1 v) s with hle | hgt
    · exact ⟨p, le_rfl, pa, hle.trans_lt (nextRef_spec_all _ hs_lt).1⟩
    · have hv_lt : v < α + B ^ (β + M) := by
        by_contra hge
        push Not at hge
        exact hz.not_ge (nextRef_le hgt ((psiN_spec 2 1 v).2.2.down hge))
      have hmod : v % (B ^ (β + M)) < B ^ (β + nestPow bs (ΩN 1 ^ δ * a)) :=
        mod_opow_nestPow_lt bs hEB hB_ge hM_lt hBpow_lt_Ω2 hno ea ha_lt hv
      have hnorm : Order.IsNormal (fun q => B ^ (β + nestPow bs (ΩN 1 ^ δ * q))) :=
        ((isNormal_opow h1B).comp (isNormal_add_right β)).comp ((nestPow_isNormal_loc bs).comp
          (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))))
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
      have hqa : q < a := max_lt pa (hlim_a.succ_lt hq₀_lt)
      have hvm_lt : v % (B ^ (β + M)) < B ^ (β + nestPow bs (ΩN 1 ^ δ * q)) :=
        hq₀_gt q ((lt_add_one q₀).trans_le (le_max_right _ _))
      have hv_le : v ≤ α + v % (B ^ (β + M)) := by
        rw [hBM_eq] at hv_lt ⊢
        exact le_add_mod_omega0_opow hv_lt
      have hv_lt_q : v < α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q)) :=
        hv_le.trans_lt ((isNormal_add_right α).strictMono hvm_lt)
      have hq_lt_M : nestPow bs (ΩN 1 ^ δ * q) < M := by
        apply nestPow_strictMono_loc bs
        have hq_lt_Ω1 : q < ΩN 1 := hqa.trans ha_lt
        rw [Ordinal.opow_add, Ordinal.opow_one]
        exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono hq_lt_Ω1
      have hαq_theta : α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q)) < thetaPsi21 :=
        ((isNormal_add_right α).strictMono
          ((isNormal_opow h1B).strictMono ((isNormal_add_right β).strictMono hq_lt_M))).trans
          hαM_theta
      exact ⟨q, le_max_left _ _, hqa,
        psiN_two_one_lt_nextRef_of_lt hv_lt_q hαq_theta hs_ge hs_lt⟩

end GapRemainderAndFloorJoin

/-! ## Section 3: Scaled Pure Level-1 Multiplication & Exponentiation Combinators -/

section ScaledRefCombinators

private theorem opLe_refl_loc : ∀ (k : ℕ) (x : Op k), OpLe k x x
  | 0, _ => fun _ _ _ _ _ _ _ _ => le_rfl
  | k + 1, f => fun a => opLe_refl_loc k (f a)

private theorem opLe_trans_loc : ∀ (k : ℕ) {x y z : Op k}, OpLe k x y → OpLe k y z → OpLe k x z
  | 0, _, _, _, h1, h2 => fun x => stageRel_trans (h1 x) (h2 x)
  | k + 1, _, _, _, h1, h2 => fun a => opLe_trans_loc k (h1 a) (h2 a)

private theorem opLe_maxOp_left_loc : ∀ (k : ℕ) (x y : Op k), OpLe k x (maxOp k x y)
  | 0, T, u => fun x => stageRel_maxTree_left x T u
  | k + 1, f, g => fun a => opLe_maxOp_left_loc k (f a) (g a)

private theorem opLe_maxOp_right_loc : ∀ (k : ℕ) (x y : Op k), OpLe k y (maxOp k x y)
  | 0, T, u => fun x => stageRel_maxTree_right x T u
  | k + 1, f, g => fun a => opLe_maxOp_right_loc k (f a) (g a)

private theorem opLe_limOp_loc : ∀ (k : ℕ) (f : ℕ → Op k) (n : ℕ), OpLe k (f (n + 1)) (limOp k f)
  | 0, f, n => fun x => stageRel_lim_branch x f n
  | k + 1, f, n => fun a => opLe_limOp_loc k (fun j => f j a) n

private theorem opLe_base_iterOpN_loc (k : ℕ) (H : Op (k + 2)) (base : Op (k + 1))
    {y : Tree (sig 1)} (hy : AF1 y) :
    OpLe (k + 1) base (iterOpN k H base y) := by
  induction y with
  | z => exact opLe_refl_loc (k + 1) base
  | s y _ => exact opLe_maxOp_left_loc (k + 1) base (H (iterOpN k H base y))
  | lim f ih =>
    exact opLe_trans_loc (k + 1) (ih 1 (hy 1))
      (opLe_limOp_loc (k + 1) (fun n => iterOpN k H base (f n)) 0)
  | ask _ _ => exact False.elim hy

private theorem iterOpN_step_dom_loc (k : ℕ) {H : Fam (Op (k + 2))} {F : Fam (Op (k + 1))}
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
      by_contra hlt; push Not at hlt
      exact (lt_add_one q).not_ge (hq.trans (Order.add_one_le_of_lt hlt))
    exact ⟨iterOpN k h base y, ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩,
      opLe_maxOp_right_loc (k + 1) base (h (iterOpN k h base y))⟩
  | lim f ih =>
    rw [evalM_lim_tree] at hq
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp ((lt_add_one q).trans_le hq)
    obtain ⟨u, hu, hrel⟩ := ih (n + 1) (hy (n + 1)) (Order.add_one_le_of_lt hn)
    exact ⟨u, hu, opLe_trans_loc (k + 1) hrel
      (opLe_limOp_loc (k + 1) (fun j => iterOpN k h base (f j)) n)⟩
  | ask _ _ => exact False.elim hy

private theorem iterΩPow_succ_right_loc (k : ℕ) (γ : O) :
    iterΩPow (k + 1) γ = ΩN 1 ^ iterΩPow k γ := by
  induction k generalizing γ with
  | zero => rfl
  | succ k ih => exact ih (ΩN 1 ^ γ)

private theorem iterΩPow_one_eq_towerΩ_loc (k : ℕ) :
    iterΩPow (k + 1) 1 = towerΩ k := by
  induction k with
  | zero => simp [iterΩPow, towerΩ]
  | succ k ih => rw [iterΩPow_succ_right_loc, ih, towerΩ]

/-- **Multiplicatively scaled higher-order reflection jump (`RefFamJumpMul γ`):**
at `k = 0`, `RefFamJumpMul γ 0 δ H` is `RefFamJump 0 (γ * δ) H`;
at `k + 1`, it lifts `RefFamJumpMul γ k (ΩN 1 ^ β)` to `RefFamJumpMul γ k (ΩN 1 ^ (β + δ))`. -/
def RefFamJumpMul (γ : O) : (k : ℕ) → O → Fam (Op (k + 2)) → Prop
  | 0, δ, H => RefFamJump 0 (γ * δ) H
  | k + 1, δ, H =>
      ∀ β < psiN 2 1 0, ∀ F : Fam (Op (k + 2)),
        RefFamJumpMul γ k (ΩN 1 ^ β) F →
        RefFamJumpMul γ k (ΩN 1 ^ (β + δ)) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)

theorem refFamJumpMul_project {γ : O} : ∀ {k : ℕ} {δ : O} {H₁ H₂ : Fam (Op (k + 2))},
    RefFamJumpMul γ k δ H₁ →
    (∀ h₂, H₂ h₂ → ∃ h₁, H₁ h₁ ∧ OpLe (k + 2) h₁ h₂) →
    RefFamJumpMul γ k δ H₂
  | 0, _, _, _, h1, hdom => fun α hα F hF =>
      hasRefFamJump_project (h1 α hα F hF) fun g ⟨h₂, f, hh₂, hf, hg⟩ => by
        obtain ⟨h₁, hh₁, hrel⟩ := hdom h₂ hh₂
        exact ⟨h₁ f, ⟨h₁, f, hh₁, hf, rfl⟩, hg ▸ hrel f⟩
  | k + 1, _, _, _, h1, hdom => fun β hβ F hF =>
      refFamJumpMul_project (k := k) (h1 β hβ F hF) fun g ⟨h₂, f, hh₂, hf, hg⟩ => by
        obtain ⟨h₁, hh₁, hrel⟩ := hdom h₂ hh₂
        exact ⟨h₁ f, ⟨h₁, f, hh₁, hf, rfl⟩, hg ▸ hrel f⟩

theorem refFamJumpMul_subset {γ : O} {k : ℕ} {δ : O} {H₁ H₂ : Fam (Op (k + 2))}
    (h1 : RefFamJumpMul γ k δ H₁) (hsub : ∀ h, H₂ h → H₁ h) :
    RefFamJumpMul γ k δ H₂ :=
  refFamJumpMul_project h1 fun h hh => ⟨h, hsub h hh, opLe_refl_loc (k + 2) h⟩

private theorem refFamJump_project_loc {δ : O} {H₁ H₂ : Fam (Op 2)}
    (h1 : RefFamJump 0 δ H₁)
    (hdom : ∀ h₂, H₂ h₂ → ∃ h₁, H₁ h₁ ∧ OpLe 2 h₁ h₂) :
    RefFamJump 0 δ H₂ := by
  intro α hα F hF
  refine hasRefFamJump_project (h1 α hα F hF) ?_
  rintro _ ⟨h₂, f, hh₂, hf, rfl⟩
  obtain ⟨h₁, hh₁, hrel⟩ := hdom h₂ hh₂
  exact ⟨h₁ f, ⟨h₁, f, hh₁, hf, rfl⟩, hrel f⟩

private theorem refFamJump_subset_loc {δ : O} {H₁ H₂ : Fam (Op 2)}
    (h1 : RefFamJump 0 δ H₁) (hsub : ∀ h, H₂ h → H₁ h) :
    RefFamJump 0 δ H₂ :=
  refFamJump_project_loc h1 fun h hh => ⟨h, hsub h hh, opLe_refl_loc 2 h⟩

theorem refFamJumpMul_limit_Iio {γ : O} (hγ_pos : 0 < γ) :
    ∀ (k : ℕ) {q : O} {g : O → O} {H : Fam (Op (k + 2))},
      Order.IsSuccLimit q → Order.IsNormal g → g q < psiN 2 1 0 →
      (∀ r < q, RefFamJumpMul γ k (g r) H) →
      RefFamJumpMul γ k (g q) H
  | 0, q, g, H, hlim, hnorm, _, hall => by
      intro α hα F hF
      have hnorm' : Order.IsNormal (fun r => α + γ * g r) :=
        (isNormal_add_right α).comp ((isNormal_mul_right hγ_pos).comp hnorm)
      refine hasRefFamJump_limit_Iio hlim hnorm' hα fun r hr => ?_
      have hαr : α + γ * g r < thetaPsi21 := (hnorm'.strictMono hr).trans hα
      exact hall r hr α hαr F hF
  | k + 1, q, g, H, hlim, hnorm, hlt, hall => by
      intro β hβ F hF
      have hnorm' : Order.IsNormal (fun r => ΩN 1 ^ (β + g r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp hnorm
      have hlt' : ΩN 1 ^ (β + g q) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hβ hlt)
      exact refFamJumpMul_limit_Iio hγ_pos k (g := fun r => ΩN 1 ^ (β + g r)) hlim hnorm' hlt'
        fun r hr => hall r hr β hβ F hF

/-- **Multiplicatively scaled `askOp` diagonalization for `RefFamJumpMul (ω ^ γ₀)`:**
lifts `branchOpFam` jumps across `nestPow bs (ΩN 1 ^ δ * q)` to `nestPow bs (ΩN 1 ^ (δ + 1))`. -/
theorem refFamJumpMul_askOp_nest {γ₀ : O}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀) :
    ∀ (k : ℕ) (bs : List O) {δ : O} (V : Fam (Tree (sig 0) → Op (k + 2))),
      nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 →
      (∀ q < ΩN 1, RefFamJumpMul (ω ^ γ₀) k (nestPow bs (ΩN 1 ^ δ * q)) (branchOpFam (k + 1) V q)) →
      RefFamJumpMul (ω ^ γ₀) k (nestPow bs (ΩN 1 ^ (δ + 1))) (askOpFam (k + 1) V)
  | 0, bs, δ, V, hM_lt, hbr => by
      intro α hαM F hF p s P hs_ge hs_lt hP
      let G : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
        fun g => ∃ u f T, V u ∧ F f ∧ P T ∧
          g = fun w => u (cast (newSlot_get (sig 0)) w) f T
      have hle : nextRef (α + ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1))) s ≤
          floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam G q)) := by
        refine nextRef_add_mul_nestPow_le_floorJoin bs hM_lt (hgap _ hM_lt) hαM hs_ge hs_lt
          fun q hpq hq => ?_
        have hq_lt_M : nestPow bs (ΩN 1 ^ δ * q) < nestPow bs (ΩN 1 ^ (δ + 1)) := by
          apply nestPow_strictMono_loc bs
          rw [Ordinal.opow_add, Ordinal.opow_one]
          exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono hq
        have hαq : α + ω ^ γ₀ * nestPow bs (ΩN 1 ^ δ * q) < thetaPsi21 :=
          ((isNormal_add_right α).strictMono
            ((isNormal_mul_right (Ordinal.opow_pos γ₀ omega0_pos)).strictMono hq_lt_M)).trans hαM
        have hPq : MultiStrongKF 2 0 (by omega) q s P := multiStrongKF_weaken hP hpq le_rfl
        have hms := hbr q hq α hαq F hF q s P hs_ge hs_lt hPq
        have hbrG : MultiStrongKF 2 0 (by omega) q
            (nextRef (α + ω ^ γ₀ * nestPow bs (ΩN 1 ^ δ * q)) s) (branchFam G q) := by
          refine multiStrongKF_project hms ?_
          rintro x _ v ⟨g, ⟨u, f, T, hu, hf, hT, rfl⟩, w, hw, rfl⟩
          have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
            cast_cast _ _ w
          refine ⟨u w f T, ⟨u w f, T, ⟨u w, f, ⟨u, w, hu, hw, rfl⟩, hf, rfl⟩, hT, rfl⟩, ?_⟩
          have heq : u (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) f T =
              u w f T :=
            congrArg (fun t => u t f T) hcast
          change stageRel 0 x (u w f T)
            (u (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) f T)
          rw [heq]
          exact (MTest 2 0 (by omega)).refl x _
        exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
          (nextRef_spec_all _ hs_lt).2.1 _).mp hbrG
      have hask : MultiStrongKF 2 0 (by omega) p
          (nextRef (α + ω ^ γ₀ * nestPow bs (ΩN 1 ^ (δ + 1))) s) (askFam G) :=
        multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p G) le_rfl hle
      refine multiStrongKF_project hask ?_
      rintro x _ _ ⟨_, T, ⟨_, f, ⟨u, hu, rfl⟩, hf, rfl⟩, hT, rfl⟩
      refine ⟨askOp 2 u f T, ⟨_, ⟨u, f, T, hu, hf, hT, rfl⟩, rfl⟩, ?_⟩
      exact (MTest 2 0 (by omega)).refl x _
  | k + 1, bs, δ, V, hM_lt, hbr => by
      intro β hβ F hF
      let V' : Fam (Tree (sig 0) → Op (k + 2)) :=
        fun u' => ∃ u f, V u ∧ F f ∧ u' = fun w => u w f
      have hM'_lt : nestPow (β :: bs) (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hβ hM_lt)
      have hih : RefFamJumpMul (ω ^ γ₀) k (nestPow (β :: bs) (ΩN 1 ^ (δ + 1)))
          (askOpFam (k + 1) V') := by
        refine refFamJumpMul_askOp_nest hgap k (β :: bs) V' hM'_lt fun q hq => ?_
        have hstep := hbr q hq β hβ F hF
        refine refFamJumpMul_subset hstep ?_
        rintro _ ⟨u', w, ⟨u, f, hu, hf, rfl⟩, hw, rfl⟩
        exact ⟨u w, f, ⟨u, w, hu, hw, rfl⟩, hf, rfl⟩
      refine refFamJumpMul_subset hih ?_
      rintro _ ⟨g, f, ⟨u, hu, rfl⟩, hf, rfl⟩
      exact ⟨fun w => u w f, ⟨u, f, hu, hf, rfl⟩, rfl⟩

theorem refFamJumpMul_iterGeN {γ : O} (hγ_pos : 0 < γ) (k : ℕ) {δ : O} {H : Fam (Op (k + 3))}
    (hδ : δ < psiN 2 1 0) (hH : RefFamJumpMul γ (k + 1) δ H)
    {β : O} (hβ : β < psiN 2 1 0) {F : Fam (Op (k + 2))}
    (hF : RefFamJumpMul γ k (ΩN 1 ^ β) F) :
    ∀ q < ΩN 1, RefFamJumpMul γ k (ΩN 1 ^ (β + δ * q)) (IterGeN (k + 1) H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine refFamJumpMul_project hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN_loc (k + 1) h base hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
    have hβq_lt : β + δ * q < psiN 2 1 0 :=
      plus psiN_two_one_zero_E hβ (mul_lt_of_E psiN_two_one_zero_E hδ hq_lt)
    have hstep := hH (β + δ * q) hβq_lt (IterGeN (k + 1) H F q) (ih hq)
    rw [mul_add, mul_one, ← add_assoc]
    refine refFamJumpMul_project hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom_loc (k + 1) hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [zero_mul, add_zero]
      refine refFamJumpMul_project hF ?_
      rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
      exact ⟨base, hbase, opLe_base_iterOpN_loc (k + 1) h base hy⟩
    · have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (β + δ * r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp
          (isNormal_mul_right (pos_iff_ne_zero.mpr hδ0))
      have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
      have hβq_lt : β + δ * q < psiN 2 1 0 :=
        plus psiN_two_one_zero_E hβ (mul_lt_of_E psiN_two_one_zero_E hδ hq_lt)
      have hlt : ΩN 1 ^ (β + δ * q) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hβq_lt
      refine refFamJumpMul_limit_Iio hγ_pos k (g := fun r => ΩN 1 ^ (β + δ * r))
        hlim hnorm hlt fun r hr => ?_
      exact refFamJumpMul_subset (ih r hr (hr.trans hq))
        fun g ⟨h, base, y, hh, hbase, hy, hqy, hg⟩ =>
          ⟨h, base, y, hh, hbase, hy, hr.le.trans hqy, hg⟩

theorem refFamJumpMul_diagOpN_zero {γ₀ : O}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀) :
    RefFamJumpMul (ω ^ γ₀) 1 1 (one (diagOpN 0)) := by
  intro β hβ H hH
  have hβ1_lt : ΩN 1 ^ (β + 1) < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (plus psiN_two_one_zero_E hβ (big psiN_two_one_zero_E))
  let V : Fam (Tree (sig 0) → Op 2) :=
    fun u => ∃ h, H h ∧ u = fun w base => iterOpN 0 h base (askFreeRep (evalM 0 w))
  have hask : RefFamJumpMul (ω ^ γ₀) 0 (nestPow [] (ΩN 1 ^ (β + 1))) (askOpFam 1 V) := by
    refine refFamJumpMul_askOp_nest hgap 0 [] V hβ1_lt fun q hq => ?_
    intro α hαq F hF
    simp only [nestPow] at hαq ⊢
    rw [← mul_assoc] at hαq ⊢
    have hiter := hasRefFamJump_iterGeN_zero hH hF q hq hαq
    refine hasRefFamJump_subset hiter ?_
    rintro _ ⟨_, f, ⟨u, w, ⟨h, hh, rfl⟩, hw, rfl⟩, hf, rfl⟩
    have hw_lt : evalM 0 w < ΩN 1 := evalM_lt_omegaN_succ 0 w
    have hspec := askFreeRep_spec hw_lt
    exact ⟨h, f, askFreeRep (evalM 0 w), hh, hf, hspec.1, by rw [hspec.2]; exact hw, rfl⟩
  refine refFamJumpMul_subset hask ?_
  rintro _ ⟨_, h, rfl, hh, rfl⟩
  exact ⟨fun w base => iterOpN 0 h base (askFreeRep (evalM 0 w)), ⟨h, hh, rfl⟩, rfl⟩

theorem refFamJumpMul_diagOpN_succ {γ₀ : O}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀)
    (k : ℕ) :
    RefFamJumpMul (ω ^ γ₀) (k + 2) 1 (one (diagOpN (k + 1))) := by
  intro δ hδ H hH β hβ F hF
  have hγ_pos : (0 : O) < ω ^ γ₀ := Ordinal.opow_pos γ₀ omega0_pos
  have hδ_pow_lt : ΩN 1 ^ δ < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ
  have hδ1_lt : δ + 1 < psiN 2 1 0 :=
    plus psiN_two_one_zero_E hδ (big psiN_two_one_zero_E)
  have hM_lt : nestPow [β] (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (plus psiN_two_one_zero_E hβ
        (omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ1_lt))
  let V : Fam (Tree (sig 0) → Op (k + 2)) :=
    fun u => ∃ h f, H h ∧ F f ∧ u = fun w => iterOpN (k + 1) h f (askFreeRep (evalM 0 w))
  have hask : RefFamJumpMul (ω ^ γ₀) k (nestPow [β] (ΩN 1 ^ (δ + 1))) (askOpFam (k + 1) V) := by
    refine refFamJumpMul_askOp_nest hgap k [β] V hM_lt fun q hq => ?_
    have hiter := refFamJumpMul_iterGeN hγ_pos k hδ_pow_lt hH hβ hF q hq
    refine refFamJumpMul_subset hiter ?_
    rintro _ ⟨u, x, ⟨h, f, hh, hf, rfl⟩, hx, rfl⟩
    have hx_lt : evalM 0 x < ΩN 1 := evalM_lt_omegaN_succ 0 x
    have hspec := askFreeRep_spec hx_lt
    exact ⟨h, f, askFreeRep (evalM 0 x), hh, hf, hspec.1, by rw [hspec.2]; exact hx, rfl⟩
  refine refFamJumpMul_subset hask ?_
  rintro _ ⟨g, f, ⟨_, h, rfl, hh, rfl⟩, hf, rfl⟩
  exact ⟨fun w => iterOpN (k + 1) h f (askFreeRep (evalM 0 w)), ⟨h, f, hh, hf, rfl⟩, rfl⟩

/-- Parameterized base operator at order `k`: `refBaseOpWith H₀ 0 = H₀`,
`refBaseOpWith H₀ (k + 1) = diagOpN k`. -/
noncomputable def refBaseOpWith (H₀ : Op 2) : (k : ℕ) → Op (k + 2)
  | 0 => H₀
  | k + 1 => diagOpN k

theorem refFamJumpMul_refBaseOpWith {γ₀ : O} {H₀ : Op 2}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀)
    (hH₀ : RefFamJump 0 (ω ^ γ₀) (one H₀)) :
    ∀ k : ℕ, RefFamJumpMul (ω ^ γ₀) k 1 (one (refBaseOpWith H₀ k))
  | 0 => by simpa [RefFamJumpMul, refBaseOpWith, mul_one] using hH₀
  | 1 => refFamJumpMul_diagOpN_zero hgap
  | k + 2 => refFamJumpMul_diagOpN_succ hgap k

/-- Apply a `(k + 1)`-th order operator down `refBaseOpWith H₀`. -/
noncomputable def refApplyChainWith (H₀ : Op 2) : (k : ℕ) → Op (k + 2) → Op 2
  | 0, f => f
  | k + 1, H => refApplyChainWith H₀ k (H (refBaseOpWith H₀ k))

theorem refFamJumpMul_refApplyChainWith_fam {γ₀ : O} {F : Fam (Op 2)}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀)
    (hF : RefFamJump 0 (ω ^ γ₀) F) :
    ∀ (k : ℕ) (δ : O) (H : Fam (Op (k + 3))),
      δ < psiN 2 1 0 →
      RefFamJumpMul (ω ^ γ₀) (k + 1) δ H →
      RefFamJump 0 (ω ^ γ₀ * iterΩPow (k + 1) δ)
        (fun g => ∃ h f, H h ∧ F f ∧ g = refApplyChainWith f (k + 1) h)
  | 0, δ, H, _, hH => by
      have hbase : RefFamJumpMul (ω ^ γ₀) 0 (ΩN 1 ^ (0 : O)) F := by
        simpa [RefFamJumpMul, Ordinal.opow_zero, mul_one] using hF
      have hstep := hH 0 (ep psiN_two_one_zero_E) F hbase
      rw [zero_add] at hstep
      simpa [RefFamJumpMul, iterΩPow, refApplyChainWith, refBaseOpWith] using hstep
  | k + 1, δ, H, hδ, hH => by
      have hbase : RefFamJumpMul (ω ^ γ₀) (k + 1) (ΩN 1 ^ (0 : O)) (one (diagOpN k)) := by
        rw [Ordinal.opow_zero]
        cases k with
        | zero => exact refFamJumpMul_diagOpN_zero hgap
        | succ k' => exact refFamJumpMul_diagOpN_succ hgap k'
      have hstep := hH 0 (ep psiN_two_one_zero_E) (one (diagOpN k)) hbase
      rw [zero_add] at hstep
      have hΩδ_lt : ΩN 1 ^ δ < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ
      have hrec := refFamJumpMul_refApplyChainWith_fam hgap hF k (ΩN 1 ^ δ)
        (fun g => ∃ h d, H h ∧ one (diagOpN k) d ∧ g = h d) hΩδ_lt hstep
      refine refFamJump_subset_loc hrec ?_
      rintro _ ⟨h, f, hh, hf, rfl⟩
      exact ⟨h (diagOpN k), f, ⟨h, diagOpN k, hh, rfl, rfl⟩, hf, rfl⟩

/-- Level-2 operator multiplying any `RefFamJump 0 γ` operator `H₀` by `towerΩ k`. -/
noncomputable def refMulTowerStep (H₀ : Op 2) (k : ℕ) : Op 2 :=
  refApplyChainWith H₀ (k + 1) (diagOpN k)

theorem refFamJump_refMulTowerStep_fam {γ₀ : O} {F : Fam (Op 2)}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀)
    (hF : RefFamJump 0 (ω ^ γ₀) F) (k : ℕ) :
    RefFamJump 0 (ω ^ γ₀ * towerΩ k) (fun g => ∃ f, F f ∧ g = refMulTowerStep f k) := by
  have h1 : (1 : O) < psiN 2 1 0 := big psiN_two_one_zero_E
  have hd : RefFamJumpMul (ω ^ γ₀) (k + 1) 1 (one (diagOpN k)) := by
    cases k with
    | zero => exact refFamJumpMul_diagOpN_zero hgap
    | succ k' => exact refFamJumpMul_diagOpN_succ hgap k'
  have hres := refFamJumpMul_refApplyChainWith_fam hgap hF k 1 (one (diagOpN k)) h1 hd
  rw [iterΩPow_one_eq_towerΩ_loc k] at hres
  refine refFamJump_subset_loc hres ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨diagOpN k, f, rfl, hf, rfl⟩

theorem refFamJump_refMulTowerStep {γ₀ : O} {H₀ : Op 2}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀)
    (hH₀ : RefFamJump 0 (ω ^ γ₀) (one H₀)) (k : ℕ) :
    RefFamJump 0 (ω ^ γ₀ * towerΩ k) (one (refMulTowerStep H₀ k)) :=
  refFamJump_subset_loc (refFamJump_refMulTowerStep_fam hgap hH₀ k) fun _ hg => ⟨H₀, rfl, hg⟩

/-- **Universal pure level-1 `· * psiN 2 1 0` multiplier (`refMulPsi21ZeroOp : Op 3`):**
takes any `H₀ : Op 2` with `RefFamJump 0 (ω ^ γ₀)` (where `ω ^ γ₀` satisfies the gap condition)
and returns a pure level-1 `Op 2` with `RefFamJump 0 (ω ^ γ₀ * psiN 2 1 0)`. -/
noncomputable def refMulPsi21ZeroOp : Op 3 :=
  fun H₀ => limOp 2 (refMulTowerStep H₀)

theorem refFamJump_refMulPsi21ZeroOp_fam {γ₀ : O} {F : Fam (Op 2)}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀)
    (hF : RefFamJump 0 (ω ^ γ₀) F) :
    RefFamJump 0 (ω ^ γ₀ * psiN 2 1 0) (fun g => ∃ h f, one refMulPsi21ZeroOp h ∧ F f ∧ g = h f) := by
  intro α hα G hG p s P hs_ge hs_lt hP
  let Q : Fam (Tree (sig 1)) :=
    fun w => ∃ g T, (∃ h f, (∃ u v, one refMulPsi21ZeroOp u ∧ F v ∧ h = u v) ∧ G f ∧ g = h f) ∧
      P T ∧ w = g T
  have hQ_ge : ∀ k : ℕ, nextRef (α + ω ^ γ₀ * towerΩ k) s ≤ strAtF 2 0 (by omega) p Q := by
    intro k
    have hαk1 : α + ω ^ γ₀ * towerΩ (k + 1) < thetaPsi21 := by
      have htk : towerΩ (k + 1) < psiN 2 1 0 := towerΩ_lt_psiN_two_one_zero (k + 1)
      have hmul : ω ^ γ₀ * towerΩ (k + 1) < ω ^ γ₀ * psiN 2 1 0 :=
        (isNormal_mul_right (Ordinal.opow_pos γ₀ omega0_pos)).strictMono htk
      exact ((isNormal_add_right α).strictMono hmul).trans hα
    have hms := refFamJump_refMulTowerStep_fam hgap hF (k + 1) α hαk1 G hG p s P hs_ge hs_lt hP
    have hmsQ : MultiStrongKF 2 0 (by omega) p (nextRef (α + ω ^ γ₀ * towerΩ (k + 1)) s) Q := by
      refine multiStrongKF_project hms ?_
      rintro x _ _ ⟨_, T, ⟨_, f, ⟨_, v, rfl, hv, rfl⟩, hf, rfl⟩, hT, rfl⟩
      exact ⟨refMulTowerStep v (k + 1) f T,
        ⟨refMulTowerStep v (k + 1) f, T,
          ⟨refMulTowerStep v (k + 1), f, ⟨v, hv, rfl⟩, hf, rfl⟩, hT, rfl⟩,
        opLe_limOp_loc 2 (refMulTowerStep v) k f T x⟩
    have hle1 : nextRef (α + ω ^ γ₀ * towerΩ (k + 1)) s ≤ strAtF 2 0 (by omega) p Q :=
      (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
        (nextRef_spec_all _ hs_lt).2.1 Q).mp hmsQ
    exact (nextRef_mono_left_all hs_lt (add_le_add le_rfl
      (mul_le_mul_right (towerΩ_strictMono (Nat.lt_succ_self k)).le _))).trans hle1
  set b : O := ⨆ k : ℕ, nextRef (α + ω ^ γ₀ * towerΩ k) s
  have hnorm : Order.IsNormal (fun x => α + ω ^ γ₀ * x) :=
    (isNormal_add_right α).comp (isNormal_mul_right (Ordinal.opow_pos γ₀ omega0_pos))
  have hstrict : StrictMono (fun k : ℕ => nextRef (α + ω ^ γ₀ * towerΩ k) s) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hk1 : α + ω ^ γ₀ * towerΩ (k + 1) < thetaPsi21 :=
      (hnorm.strictMono (towerΩ_lt_psiN_two_one_zero (k + 1))).trans hα
    exact nextRef_strictMono_left_of_lt_theta
      (hnorm.strictMono (towerΩ_strictMono (Nat.lt_succ_self k))) hk1 hs_ge hs_lt
  have hsb : s < b :=
    (nextRef_spec_all (α + ω ^ γ₀ * towerΩ 0) hs_lt).1.trans_le
      (Ordinal.le_iSup (fun k => nextRef (α + ω ^ γ₀ * towerΩ k) s) 0)
  have hblim : Order.IsSuccLimit b := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt hsb), fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hk ((hstrict (Nat.lt_succ_self k)).trans_le
      (Ordinal.le_iSup (fun j => nextRef (α + ω ^ γ₀ * towerΩ j) s) (k + 1)))
  have hbE : E b := by
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx
      exact (pow (nextRef_E_all (α + ω ^ γ₀ * towerΩ k) hs_lt) hk).le.trans
        (Ordinal.le_iSup (fun j => nextRef (α + ω ^ γ₀ * towerΩ j) s) k)
    · exact Ordinal.right_le_opow _ one_lt_omega0
  have href : GenReflect [baseN 2] (fsN 2 1) b (α + ω ^ γ₀ * psiN 2 1 0) := by
    rw [GenReflect]
    refine ⟨hbE, fun u hu _ x hx => ?_⟩
    have hu_sup : u < ⨆ k : ℕ, (α + ω ^ γ₀ * towerΩ k) := by
      rwa [← Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small,
        iSup_towerΩ_eq_psiN_two_one_zero]
    obtain ⟨k₁, hk₁⟩ := Ordinal.lt_iSup_iff.mp hu_sup
    obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.mp hx
    let k : ℕ := max k₁ k₂ + 1
    have hxc : x < nextRef (α + ω ^ γ₀ * towerΩ k) s :=
      hk₂.trans (hstrict ((le_max_right k₁ k₂).trans_lt (Nat.lt_succ_self _)))
    have hcb : nextRef (α + ω ^ γ₀ * towerΩ k) s < b :=
      (hstrict (Nat.lt_succ_self k)).trans_le
        (Ordinal.le_iSup (fun j => nextRef (α + ω ^ γ₀ * towerΩ j) s) (k + 1))
    have huk : u ≤ α + ω ^ γ₀ * towerΩ k :=
      (hk₁.trans_le (hnorm.monotone
        (towerΩ_strictMono.monotone ((le_max_left k₁ k₂).trans (Nat.le_succ _))))).le
    exact ⟨nextRef (α + ω ^ γ₀ * towerΩ k) s, hxc, hcb,
      (nextRef_spec_all (α + ω ^ γ₀ * towerΩ k) hs_lt).2.2.down huk⟩
  have hle_b : nextRef (α + ω ^ γ₀ * psiN 2 1 0) s ≤ b := nextRef_le hsb href
  exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
    (nextRef_spec_all _ hs_lt).2.1 Q).mpr (hle_b.trans (Ordinal.iSup_le hQ_ge))

theorem refFamJump_refMulPsi21ZeroOp {γ₀ : O} {H₀ : Op 2}
    (hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ γ₀ * M → psiN 2 1 w ≤ ω ^ γ₀)
    (hH₀ : RefFamJump 0 (ω ^ γ₀) (one H₀)) :
    RefFamJump 0 (ω ^ γ₀ * psiN 2 1 0) (one (refMulPsi21ZeroOp H₀)) :=
  refFamJump_subset_loc (refFamJump_refMulPsi21ZeroOp_fam hgap hH₀)
    fun _ hg => ⟨refMulPsi21ZeroOp, H₀, rfl, rfl, hg⟩

/-- **Exponentially scaled higher-order reflection jump (`RefFamJumpExp B`):**
at `k = 0`, `RefFamJumpExp B 0 δ H` lifts `RefFamJump 0 (B ^ β)` (`β < psiN 2 1 0`)
to `RefFamJump 0 (B ^ (β + δ))`;
at `k + 1`, it lifts `RefFamJumpExp B k (ΩN 1 ^ γ)` to `RefFamJumpExp B k (ΩN 1 ^ (γ + δ))`. -/
def RefFamJumpExp (B : O) : (k : ℕ) → O → Fam (Op (k + 3)) → Prop
  | 0, δ, H =>
      ∀ β < psiN 2 1 0, ∀ F : Fam (Op 2),
        RefFamJump 0 (B ^ β) F →
        RefFamJump 0 (B ^ (β + δ)) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)
  | k + 1, δ, H =>
      ∀ γ < psiN 2 1 0, ∀ F : Fam (Op (k + 3)),
        RefFamJumpExp B k (ΩN 1 ^ γ) F →
        RefFamJumpExp B k (ΩN 1 ^ (γ + δ)) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)

theorem refFamJumpExp_project {B : O} : ∀ {k : ℕ} {δ : O} {H₁ H₂ : Fam (Op (k + 3))},
    RefFamJumpExp B k δ H₁ →
    (∀ h₂, H₂ h₂ → ∃ h₁, H₁ h₁ ∧ OpLe (k + 3) h₁ h₂) →
    RefFamJumpExp B k δ H₂
  | 0, _, _, _, h1, hdom => fun β hβ F hF α hα G hG =>
      hasRefFamJump_project (h1 β hβ F hF α hα G hG) fun g ⟨h₂, f, hh₂, hf, hg⟩ => by
        rcases hh₂ with ⟨u₂, v, hu₂, hv, rfl⟩
        obtain ⟨u₁, hu₁, hrel⟩ := hdom u₂ hu₂
        exact ⟨u₁ v f, ⟨u₁ v, f, ⟨u₁, v, hu₁, hv, rfl⟩, hf, rfl⟩, hg ▸ hrel v f⟩
  | k + 1, _, _, _, h1, hdom => fun γ hγ F hF =>
      refFamJumpExp_project (k := k) (h1 γ hγ F hF) fun g ⟨h₂, f, hh₂, hf, hg⟩ => by
        obtain ⟨h₁, hh₁, hrel⟩ := hdom h₂ hh₂
        exact ⟨h₁ f, ⟨h₁, f, hh₁, hf, rfl⟩, hg ▸ hrel f⟩

theorem refFamJumpExp_subset {B : O} {k : ℕ} {δ : O} {H₁ H₂ : Fam (Op (k + 3))}
    (h1 : RefFamJumpExp B k δ H₁) (hsub : ∀ h, H₂ h → H₁ h) :
    RefFamJumpExp B k δ H₂ :=
  refFamJumpExp_project h1 fun h hh => ⟨h, hsub h hh, opLe_refl_loc (k + 3) h⟩

theorem refFamJumpExp_limit_Iio {B : O} (h1B : 1 < B) :
    ∀ (k : ℕ) {q : O} {g : O → O} {H : Fam (Op (k + 3))},
      Order.IsSuccLimit q → Order.IsNormal g → g q < psiN 2 1 0 →
      (∀ r < q, RefFamJumpExp B k (g r) H) →
      RefFamJumpExp B k (g q) H
  | 0, q, g, H, hlim, hnorm, _, hall => by
      intro β hβ F hF α hα G hG
      have hnorm' : Order.IsNormal (fun r => α + B ^ (β + g r)) :=
        (isNormal_add_right α).comp (((isNormal_opow h1B).comp (isNormal_add_right β)).comp hnorm)
      refine hasRefFamJump_limit_Iio hlim hnorm' hα fun r hr => ?_
      have hαr : α + B ^ (β + g r) < thetaPsi21 := (hnorm'.strictMono hr).trans hα
      exact hall r hr β hβ F hF α hαr G hG
  | k + 1, q, g, H, hlim, hnorm, hlt, hall => by
      intro γ hγ F hF
      have hnorm' : Order.IsNormal (fun r => ΩN 1 ^ (γ + g r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right γ)).comp hnorm
      have hlt' : ΩN 1 ^ (γ + g q) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hγ hlt)
      exact refFamJumpExp_limit_Iio h1B k (g := fun r => ΩN 1 ^ (γ + g r)) hlim hnorm' hlt'
        fun r hr => hall r hr γ hγ F hF

/-- **`refMulPsi21ZeroOp` is the base step of `RefFamJumpExp (psiN 2 1 0)`:**
it lifts `RefFamJump 0 (psiN 2 1 0 ^ β)` to `RefFamJump 0 (psiN 2 1 0 ^ (β + 1))`
for every `β < psiN 2 1 0`. -/
theorem refFamJumpExp_refMulPsi21ZeroOp :
    RefFamJumpExp (psiN 2 1 0) 0 1 (one refMulPsi21ZeroOp) := by
  intro β hβ F hF α hα G hG
  have h1_theta : (0 : O) + 1 < thetaPsi21 := by
    rw [zero_add]; exact (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 1 :=
    psiN_two_one_strictMono_of_lt_theta zero_lt_one (by rw [zero_add] at h1_theta; exact h1_theta)
  have hβ_lt_1 : β < psiN 2 1 1 := hβ.trans h01
  have hpow_eq : psiN 2 1 0 ^ β = ω ^ (psiN 2 1 0 * β) := by
    conv_lhs => rw [← psiN_two_one_zero_E]
    rw [← Ordinal.opow_mul]
  have hgap : ∀ M : O, M < psiN 2 1 0 →
      ∀ w : O, psiN 2 1 w < ω ^ (psiN 2 1 0 * β) * M → psiN 2 1 w ≤ ω ^ (psiN 2 1 0 * β) := by
    intro M hM w hw
    rw [← hpow_eq] at hw ⊢
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [Ordinal.opow_zero, one_mul] at hw
      have h0_le : psiN 2 1 0 ≤ psiN 2 1 w :=
        genPsi_le (psiN_spec 2 1 w).1 ((psiN_spec 2 1 w).2.2.down (zero_le (a := w)))
      exact False.elim ((hw.trans hM).not_ge h0_le)
    · have h1β : (1 : O) ≤ β := one_le_of_pos (pos_iff_ne_zero.mpr hβ0)
      have hge : psiN 2 1 0 ≤ psiN 2 1 0 ^ β := by
        calc psiN 2 1 0 = psiN 2 1 0 ^ (1 : O) := (Ordinal.opow_one _).symm
          _ ≤ psiN 2 1 0 ^ β := Ordinal.opow_le_opow_right (ep psiN_two_one_zero_E) h1β
      have hlt : psiN 2 1 0 ^ β < psiN 2 1 (0 + 1) := by
        rw [zero_add]; exact opow_lt_of_E (psiN_E 2 1 1) h01 hβ_lt_1
      exact gap_no_psiN_mul hge hlt hM w hw
  -- Apply `refFamJump_refMulPsi21ZeroOp_fam` directly to `F`
  have hF' : RefFamJump 0 (ω ^ (psiN 2 1 0 * β)) F := by rwa [← hpow_eq]
  have hres := refFamJump_refMulPsi21ZeroOp_fam hgap hF'
  have hpow_succ : psiN 2 1 0 ^ (β + 1) = ω ^ (psiN 2 1 0 * β) * psiN 2 1 0 := by
    rw [Ordinal.opow_add, Ordinal.opow_one, hpow_eq]
  rw [hpow_succ] at hα ⊢
  exact hres α hα G hG

/-- **Exponentially scaled `askOp` diagonalization for `RefFamJumpExp B`:**
for any `E`-number `B ≥ psiN 2 1 0` with `∀ β < psiN 2 1 0, ∀ M < psiN 2 1 0, ∀ w, psiN 2 1 w < B ^ (β + M) → psiN 2 1 w ≤ B`,
lifts `branchOpFam` jumps across `nestPow bs (ΩN 1 ^ δ * q)` to `nestPow bs (ΩN 1 ^ (δ + 1))`. -/
theorem refFamJumpExp_askOp_nest {B : O} (hEB : E B) (hB_ge : psiN 2 1 0 ≤ B)
    (hgap : ∀ β < psiN 2 1 0, ∀ M < psiN 2 1 0,
      ∀ w : O, psiN 2 1 w < B ^ (β + M) → psiN 2 1 w ≤ B) :
    ∀ (k : ℕ) (bs : List O) {δ : O} (V : Fam (Tree (sig 0) → Op (k + 3))),
      nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 →
      (∀ q < ΩN 1, RefFamJumpExp B k (nestPow bs (ΩN 1 ^ δ * q)) (branchOpFam (k + 2) V q)) →
      RefFamJumpExp B k (nestPow bs (ΩN 1 ^ (δ + 1))) (askOpFam (k + 2) V)
  | 0, bs, δ, V, hM_lt, hbr => by
      intro β hβ F hF α hαM G hG p s P hs_ge hs_lt hP
      let Gfam : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
        fun g => ∃ u f g0 T, V u ∧ F f ∧ G g0 ∧ P T ∧
          g = fun w => u (cast (newSlot_get (sig 0)) w) f g0 T
      have hle : nextRef (α + B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1)))) s ≤
          floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam Gfam q)) := by
        refine nextRef_add_opow_nestPow_le_floorJoin bs hEB hB_ge hM_lt (hgap β hβ _ hM_lt)
          hαM hs_ge hs_lt fun q hpq hq => ?_
        have hq_lt_M : nestPow bs (ΩN 1 ^ δ * q) < nestPow bs (ΩN 1 ^ (δ + 1)) := by
          apply nestPow_strictMono_loc bs
          rw [Ordinal.opow_add, Ordinal.opow_one]
          exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono hq
        have hαq : α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q)) < thetaPsi21 :=
          ((isNormal_add_right α).strictMono
            ((isNormal_opow (big hEB)).strictMono ((isNormal_add_right β).strictMono hq_lt_M))).trans hαM
        have hPq : MultiStrongKF 2 0 (by omega) q s P := multiStrongKF_weaken hP hpq le_rfl
        have hms := hbr q hq β hβ F hF α hαq G hG q s P hs_ge hs_lt hPq
        have hbrG : MultiStrongKF 2 0 (by omega) q
            (nextRef (α + B ^ (β + nestPow bs (ΩN 1 ^ δ * q))) s) (branchFam Gfam q) := by
          refine multiStrongKF_project hms ?_
          rintro x _ v ⟨g, ⟨u, f, g0, T, hu, hf, hg0, hT, rfl⟩, w, hw, rfl⟩
          have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
            cast_cast _ _ w
          refine ⟨u w f g0 T,
            ⟨u w f g0, T, ⟨u w f, g0, ⟨u w, f, ⟨u, w, hu, hw, rfl⟩, hf, rfl⟩, hg0, rfl⟩, hT, rfl⟩, ?_⟩
          change stageRel 0 x (u w f g0 T)
            (u (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) f g0 T)
          rw [hcast]
          exact (MTest 2 0 (by omega)).refl x _
        exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
          (nextRef_spec_all _ hs_lt).2.1 _).mp hbrG
      have hask : MultiStrongKF 2 0 (by omega) p
          (nextRef (α + B ^ (β + nestPow bs (ΩN 1 ^ (δ + 1)))) s) (askFam Gfam) :=
        multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p Gfam) le_rfl hle
      refine multiStrongKF_project hask ?_
      rintro x _ _ ⟨_, T, ⟨_, g0, ⟨_, f, ⟨u, hu, rfl⟩, hf, rfl⟩, hg0, rfl⟩, hT, rfl⟩
      refine ⟨askOp 3 u f g0 T, ⟨_, ⟨u, f, g0, T, hu, hf, hg0, hT, rfl⟩, rfl⟩, ?_⟩
      exact (MTest 2 0 (by omega)).refl x _
  | k + 1, bs, δ, V, hM_lt, hbr => by
      intro γ hγ F hF
      let V' : Fam (Tree (sig 0) → Op (k + 3)) :=
        fun u' => ∃ u f, V u ∧ F f ∧ u' = fun w => u w f
      have hM'_lt : nestPow (γ :: bs) (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hγ hM_lt)
      have hih : RefFamJumpExp B k (nestPow (γ :: bs) (ΩN 1 ^ (δ + 1)))
          (askOpFam (k + 2) V') := by
        refine refFamJumpExp_askOp_nest hEB hB_ge hgap k (γ :: bs) V' hM'_lt fun q hq => ?_
        have hstep := hbr q hq γ hγ F hF
        refine refFamJumpExp_subset hstep ?_
        rintro _ ⟨u', w, ⟨u, f, hu, hf, rfl⟩, hw, rfl⟩
        exact ⟨u w, f, ⟨u, w, hu, hw, rfl⟩, hf, rfl⟩
      refine refFamJumpExp_subset hih ?_
      rintro _ ⟨g, f, ⟨u, hu, rfl⟩, hf, rfl⟩
      exact ⟨fun w => u w f, ⟨u, f, hu, hf, rfl⟩, rfl⟩

theorem refFamJumpExp_iterGeN_zero {B : O} (h1B : 1 < B) {δ : O} {H : Fam (Op 3)}
    (hδ : δ < psiN 2 1 0) (hH : RefFamJumpExp B 0 δ H)
    {β : O} (hβ : β < psiN 2 1 0) {F : Fam (Op 2)}
    (hF : RefFamJump 0 (B ^ β) F) :
    ∀ q < ΩN 1, RefFamJump 0 (B ^ (β + δ * q)) (IterGeN 1 H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine refFamJump_project_loc hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN_loc 1 h base hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
    have hβq_lt : β + δ * q < psiN 2 1 0 :=
      plus psiN_two_one_zero_E hβ (mul_lt_of_E psiN_two_one_zero_E hδ hq_lt)
    have hstep := hH (β + δ * q) hβq_lt (IterGeN 1 H F q) (ih hq)
    rw [mul_add, mul_one, ← add_assoc]
    refine refFamJump_project_loc hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom_loc 1 hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [zero_mul, add_zero]
      refine refFamJump_project_loc hF ?_
      rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
      exact ⟨base, hbase, opLe_base_iterOpN_loc 1 h base hy⟩
    · intro α hα G hG
      have hnorm : Order.IsNormal (fun r => α + B ^ (β + δ * r)) :=
        (isNormal_add_right α).comp
          (((isNormal_opow h1B).comp (isNormal_add_right β)).comp
            (isNormal_mul_right (pos_iff_ne_zero.mpr hδ0)))
      refine hasRefFamJump_limit_Iio hlim hnorm hα fun r hr => ?_
      have hαr : α + B ^ (β + δ * r) < thetaPsi21 := (hnorm.strictMono hr).trans hα
      have hstep := ih r hr (hr.trans hq) α hαr G hG
      refine hasRefFamJump_subset hstep ?_
      rintro _ ⟨h, g0, ⟨u, base, y, hu, hbase, hy, hqy, rfl⟩, hg0, rfl⟩
      exact ⟨iterOpN 1 u base y, g0, ⟨u, base, y, hu, hbase, hy, hr.le.trans hqy, rfl⟩, hg0, rfl⟩

theorem refFamJumpExp_iterGeN {B : O} (h1B : 1 < B) (k : ℕ) {δ : O} {H : Fam (Op (k + 4))}
    (hδ : δ < psiN 2 1 0) (hH : RefFamJumpExp B (k + 1) δ H)
    {γ : O} (hγ : γ < psiN 2 1 0) {F : Fam (Op (k + 3))}
    (hF : RefFamJumpExp B k (ΩN 1 ^ γ) F) :
    ∀ q < ΩN 1, RefFamJumpExp B k (ΩN 1 ^ (γ + δ * q)) (IterGeN (k + 2) H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine refFamJumpExp_project hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN_loc (k + 2) h base hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
    have hγq_lt : γ + δ * q < psiN 2 1 0 :=
      plus psiN_two_one_zero_E hγ (mul_lt_of_E psiN_two_one_zero_E hδ hq_lt)
    have hstep := hH (γ + δ * q) hγq_lt (IterGeN (k + 2) H F q) (ih hq)
    rw [mul_add, mul_one, ← add_assoc]
    refine refFamJumpExp_project hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom_loc (k + 2) hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [zero_mul, add_zero]
      refine refFamJumpExp_project hF ?_
      rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
      exact ⟨base, hbase, opLe_base_iterOpN_loc (k + 2) h base hy⟩
    · have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (γ + δ * r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right γ)).comp
          (isNormal_mul_right (pos_iff_ne_zero.mpr hδ0))
      have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
      have hγq_lt : γ + δ * q < psiN 2 1 0 :=
        plus psiN_two_one_zero_E hγ (mul_lt_of_E psiN_two_one_zero_E hδ hq_lt)
      have hlt : ΩN 1 ^ (γ + δ * q) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hγq_lt
      refine refFamJumpExp_limit_Iio h1B k (g := fun r => ΩN 1 ^ (γ + δ * r))
        hlim hnorm hlt fun r hr => ?_
      exact refFamJumpExp_subset (ih r hr (hr.trans hq))
        fun g ⟨h, base, y, hh, hbase, hy, hqy, hg⟩ =>
          ⟨h, base, y, hh, hbase, hy, hr.le.trans hqy, hg⟩

theorem refFamJumpExp_diagOpN_zero {B : O} (hEB : E B) (hB_ge : psiN 2 1 0 ≤ B)
    (hgap : ∀ β < psiN 2 1 0, ∀ M < psiN 2 1 0,
      ∀ w : O, psiN 2 1 w < B ^ (β + M) → psiN 2 1 w ≤ B) :
    RefFamJumpExp B 1 1 (one (diagOpN 1)) := by
  intro γ hγ H hH
  have hγ_pow_lt : ΩN 1 ^ γ < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hγ
  have hγ1_lt : ΩN 1 ^ (γ + 1) < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (plus psiN_two_one_zero_E hγ (big psiN_two_one_zero_E))
  let V : Fam (Tree (sig 0) → Op 3) :=
    fun u => ∃ h, H h ∧ u = fun w base => iterOpN 1 h base (askFreeRep (evalM 0 w))
  have hask : RefFamJumpExp B 0 (nestPow [] (ΩN 1 ^ (γ + 1))) (askOpFam 2 V) := by
    refine refFamJumpExp_askOp_nest hEB hB_ge hgap 0 [] V hγ1_lt fun q hq => ?_
    intro β hβ F hF
    have hiter := refFamJumpExp_iterGeN_zero (big hEB) hγ_pow_lt hH hβ hF q hq
    refine refFamJump_subset_loc hiter ?_
    rintro _ ⟨_, f, ⟨u, w, ⟨h, hh, rfl⟩, hw, rfl⟩, hf, rfl⟩
    have hw_lt : evalM 0 w < ΩN 1 := evalM_lt_omegaN_succ 0 w
    have hspec := askFreeRep_spec hw_lt
    exact ⟨h, f, askFreeRep (evalM 0 w), hh, hf, hspec.1, by rw [hspec.2]; exact hw, rfl⟩
  refine refFamJumpExp_subset hask ?_
  rintro _ ⟨_, h, rfl, hh, rfl⟩
  exact ⟨fun w base => iterOpN 1 h base (askFreeRep (evalM 0 w)), ⟨h, hh, rfl⟩, rfl⟩

theorem refFamJumpExp_diagOpN_succ {B : O} (hEB : E B) (hB_ge : psiN 2 1 0 ≤ B)
    (hgap : ∀ β < psiN 2 1 0, ∀ M < psiN 2 1 0,
      ∀ w : O, psiN 2 1 w < B ^ (β + M) → psiN 2 1 w ≤ B)
    (k : ℕ) :
    RefFamJumpExp B (k + 2) 1 (one (diagOpN (k + 2))) := by
  intro δ hδ H hH γ hγ F hF
  have hδ_pow_lt : ΩN 1 ^ δ < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ
  have hδ1_lt : δ + 1 < psiN 2 1 0 :=
    plus psiN_two_one_zero_E hδ (big psiN_two_one_zero_E)
  have hM_lt : nestPow [γ] (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (plus psiN_two_one_zero_E hγ
        (omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ1_lt))
  let V : Fam (Tree (sig 0) → Op (k + 3)) :=
    fun u => ∃ h f, H h ∧ F f ∧ u = fun w => iterOpN (k + 2) h f (askFreeRep (evalM 0 w))
  have hask : RefFamJumpExp B k (nestPow [γ] (ΩN 1 ^ (δ + 1))) (askOpFam (k + 2) V) := by
    refine refFamJumpExp_askOp_nest hEB hB_ge hgap k [γ] V hM_lt fun q hq => ?_
    have hiter := refFamJumpExp_iterGeN (big hEB) k hδ_pow_lt hH hγ hF q hq
    refine refFamJumpExp_subset hiter ?_
    rintro _ ⟨u, x, ⟨h, f, hh, hf, rfl⟩, hx, rfl⟩
    have hx_lt : evalM 0 x < ΩN 1 := evalM_lt_omegaN_succ 0 x
    have hspec := askFreeRep_spec hx_lt
    exact ⟨h, f, askFreeRep (evalM 0 x), hh, hf, hspec.1, by rw [hspec.2]; exact hx, rfl⟩
  refine refFamJumpExp_subset hask ?_
  rintro _ ⟨g, f, ⟨_, h, rfl, hh, rfl⟩, hf, rfl⟩
  exact ⟨fun w => iterOpN (k + 2) h f (askFreeRep (evalM 0 w)), ⟨h, f, hh, hf, rfl⟩, rfl⟩

/-- Canonical base operator at order `k` in the exponential reflection hierarchy:
`refExpBaseOp 0 = refMulPsi21ZeroOp`, `refExpBaseOp (k + 1) = diagOpN (k + 1)`. -/
noncomputable def refExpBaseOp : (k : ℕ) → Op (k + 3)
  | 0 => refMulPsi21ZeroOp
  | k + 1 => diagOpN (k + 1)

private theorem psiN_two_one_zero_exp_gap :
    ∀ β < psiN 2 1 0, ∀ M < psiN 2 1 0,
      ∀ w : O, psiN 2 1 w < psiN 2 1 0 ^ (β + M) → psiN 2 1 w ≤ psiN 2 1 0 := by
  intro β hβ M hM w hw
  have h1_theta : (0 : O) + 1 < thetaPsi21 := by
    rw [zero_add]; exact (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 (0 + 1) := by
    rw [zero_add]
    exact psiN_two_one_strictMono_of_lt_theta zero_lt_one (by rw [zero_add] at h1_theta; exact h1_theta)
  exact gap_no_psiN_opow le_rfl h01 (hβ.trans h01) hM w hw

theorem refFamJumpExp_refExpBaseOp :
    ∀ k : ℕ, RefFamJumpExp (psiN 2 1 0) k 1 (one (refExpBaseOp k))
  | 0 => refFamJumpExp_refMulPsi21ZeroOp
  | 1 => refFamJumpExp_diagOpN_zero psiN_two_one_zero_E le_rfl psiN_two_one_zero_exp_gap
  | k + 2 => refFamJumpExp_diagOpN_succ psiN_two_one_zero_E le_rfl psiN_two_one_zero_exp_gap k

/-- Apply a `(k + 2)`-th order exponential operator down `refExpBaseOp`. -/
noncomputable def refExpApplyChain : (k : ℕ) → Op (k + 3) → Op 3
  | 0, f => f
  | k + 1, H => refExpApplyChain k (H (refExpBaseOp k))

theorem refFamJumpExp_refExpApplyChain :
    ∀ (k : ℕ) (δ : O) (H : Op (k + 3)),
      δ < psiN 2 1 0 →
      RefFamJumpExp (psiN 2 1 0) k δ (one H) →
      RefFamJumpExp (psiN 2 1 0) 0 (iterΩPow k δ) (one (refExpApplyChain k H))
  | 0, _, _, _, hH => hH
  | k + 1, δ, H, hδ, hH => by
      have hbase : RefFamJumpExp (psiN 2 1 0) k (ΩN 1 ^ (0 : O)) (one (refExpBaseOp k)) := by
        rw [Ordinal.opow_zero]
        exact refFamJumpExp_refExpBaseOp k
      have hstep := hH 0 (ep psiN_two_one_zero_E) (one (refExpBaseOp k)) hbase
      rw [zero_add] at hstep
      have hstep1 : RefFamJumpExp (psiN 2 1 0) k (ΩN 1 ^ δ) (one (H (refExpBaseOp k))) :=
        refFamJumpExp_subset hstep fun g hg => ⟨H, refExpBaseOp k, rfl, rfl, hg⟩
      have hΩδ_lt : ΩN 1 ^ δ < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hδ
      exact refFamJumpExp_refExpApplyChain k (ΩN 1 ^ δ) (H (refExpBaseOp k)) hΩδ_lt hstep1

/-- Level-3 operator adding `towerΩ k` to the exponent of `psiN 2 1 0`. -/
noncomputable def refExpTowerStep (k : ℕ) : Op 3 :=
  refExpApplyChain (k + 1) (diagOpN (k + 1))

theorem refFamJumpExp_refExpTowerStep (k : ℕ) :
    RefFamJumpExp (psiN 2 1 0) 0 (towerΩ k) (one (refExpTowerStep k)) := by
  have h1 : (1 : O) < psiN 2 1 0 := big psiN_two_one_zero_E
  have hd : RefFamJumpExp (psiN 2 1 0) (k + 1) 1 (one (diagOpN (k + 1))) :=
    refFamJumpExp_refExpBaseOp (k + 1)
  have hres := refFamJumpExp_refExpApplyChain (k + 1) 1 (diagOpN (k + 1)) h1 hd
  rw [iterΩPow_one_eq_towerΩ_loc k] at hres
  exact hres

/-- **Universal pure level-1 `· * psiN 2 1 0 ^ psiN 2 1 0` exponentiator (`refExpPsi21ZeroOp : Op 3`):**
takes any `F : Op 2` with `RefFamJump 0 (psiN 2 1 0 ^ β)` (`β < psiN 2 1 0`) and returns
a pure level-1 `Op 2` with `RefFamJump 0 (psiN 2 1 0 ^ (β + psiN 2 1 0))`. -/
noncomputable def refExpPsi21ZeroOp : Op 3 :=
  limOp 3 refExpTowerStep

theorem refFamJumpExp_refExpPsi21ZeroOp :
    RefFamJumpExp (psiN 2 1 0) 0 (psiN 2 1 0) (one refExpPsi21ZeroOp) := by
  intro β hβ F hF α hα G hG p s P hs_ge hs_lt hP
  let Q : Fam (Tree (sig 1)) :=
    fun w => ∃ g T, (∃ h g0, (∃ u v, one refExpPsi21ZeroOp u ∧ F v ∧ h = u v) ∧ G g0 ∧ g = h g0) ∧
      P T ∧ w = g T
  have hnorm : Order.IsNormal (fun x => α + psiN 2 1 0 ^ (β + x)) :=
    (isNormal_add_right α).comp
      ((isNormal_opow (big psiN_two_one_zero_E)).comp (isNormal_add_right β))
  have hQ_ge : ∀ k : ℕ, nextRef (α + psiN 2 1 0 ^ (β + towerΩ k)) s ≤ strAtF 2 0 (by omega) p Q := by
    intro k
    have hαk1 : α + psiN 2 1 0 ^ (β + towerΩ (k + 1)) < thetaPsi21 :=
      (hnorm.strictMono (towerΩ_lt_psiN_two_one_zero (k + 1))).trans hα
    have hms := refFamJumpExp_refExpTowerStep (k + 1) β hβ F hF α hαk1 G hG p s P hs_ge hs_lt hP
    have hmsQ : MultiStrongKF 2 0 (by omega) p
        (nextRef (α + psiN 2 1 0 ^ (β + towerΩ (k + 1))) s) Q := by
      refine multiStrongKF_project hms ?_
      rintro x _ _ ⟨_, T, ⟨_, g0, ⟨_, v, rfl, hv, rfl⟩, hg0, rfl⟩, hT, rfl⟩
      exact ⟨refExpTowerStep (k + 1) v g0 T,
        ⟨refExpTowerStep (k + 1) v g0, T,
          ⟨refExpTowerStep (k + 1) v, g0, ⟨refExpTowerStep (k + 1), v, rfl, hv, rfl⟩, hg0, rfl⟩,
          hT, rfl⟩,
        opLe_limOp_loc 3 refExpTowerStep k v g0 T x⟩
    have hle1 : nextRef (α + psiN 2 1 0 ^ (β + towerΩ (k + 1))) s ≤ strAtF 2 0 (by omega) p Q :=
      (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
        (nextRef_spec_all _ hs_lt).2.1 Q).mp hmsQ
    exact (nextRef_mono_left_all hs_lt
      (hnorm.monotone (towerΩ_strictMono (Nat.lt_succ_self k)).le)).trans hle1
  set b : O := ⨆ k : ℕ, nextRef (α + psiN 2 1 0 ^ (β + towerΩ k)) s
  have hstrict : StrictMono (fun k : ℕ => nextRef (α + psiN 2 1 0 ^ (β + towerΩ k)) s) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hk1 : α + psiN 2 1 0 ^ (β + towerΩ (k + 1)) < thetaPsi21 :=
      (hnorm.strictMono (towerΩ_lt_psiN_two_one_zero (k + 1))).trans hα
    exact nextRef_strictMono_left_of_lt_theta
      (hnorm.strictMono (towerΩ_strictMono (Nat.lt_succ_self k))) hk1 hs_ge hs_lt
  have hsb : s < b :=
    (nextRef_spec_all (α + psiN 2 1 0 ^ (β + towerΩ 0)) hs_lt).1.trans_le
      (Ordinal.le_iSup (fun k => nextRef (α + psiN 2 1 0 ^ (β + towerΩ k)) s) 0)
  have hblim : Order.IsSuccLimit b := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt hsb), fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hk ((hstrict (Nat.lt_succ_self k)).trans_le
      (Ordinal.le_iSup (fun j => nextRef (α + psiN 2 1 0 ^ (β + towerΩ j)) s) (k + 1)))
  have hbE : E b := by
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx
      exact (pow (nextRef_E_all (α + psiN 2 1 0 ^ (β + towerΩ k)) hs_lt) hk).le.trans
        (Ordinal.le_iSup (fun j => nextRef (α + psiN 2 1 0 ^ (β + towerΩ j)) s) k)
    · exact Ordinal.right_le_opow _ one_lt_omega0
  have href : GenReflect [baseN 2] (fsN 2 1) b (α + psiN 2 1 0 ^ (β + psiN 2 1 0)) := by
    rw [GenReflect]
    refine ⟨hbE, fun u hu _ x hx => ?_⟩
    have hu_sup : u < ⨆ k : ℕ, (α + psiN 2 1 0 ^ (β + towerΩ k)) := by
      rwa [← Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small,
        iSup_towerΩ_eq_psiN_two_one_zero]
    obtain ⟨k₁, hk₁⟩ := Ordinal.lt_iSup_iff.mp hu_sup
    obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.mp hx
    let k : ℕ := max k₁ k₂ + 1
    have hxc : x < nextRef (α + psiN 2 1 0 ^ (β + towerΩ k)) s :=
      hk₂.trans (hstrict ((le_max_right k₁ k₂).trans_lt (Nat.lt_succ_self _)))
    have hcb : nextRef (α + psiN 2 1 0 ^ (β + towerΩ k)) s < b :=
      (hstrict (Nat.lt_succ_self k)).trans_le
        (Ordinal.le_iSup (fun j => nextRef (α + psiN 2 1 0 ^ (β + towerΩ j)) s) (k + 1))
    have huk : u ≤ α + psiN 2 1 0 ^ (β + towerΩ k) :=
      (hk₁.trans_le (hnorm.monotone
        (towerΩ_strictMono.monotone ((le_max_left k₁ k₂).trans (Nat.le_succ _))))).le
    exact ⟨nextRef (α + psiN 2 1 0 ^ (β + towerΩ k)) s, hxc, hcb,
      (nextRef_spec_all (α + psiN 2 1 0 ^ (β + towerΩ k)) hs_lt).2.2.down huk⟩
  have hle_b : nextRef (α + psiN 2 1 0 ^ (β + psiN 2 1 0)) s ≤ b := nextRef_le hsb href
  exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
    (nextRef_spec_all _ hs_lt).2.1 Q).mpr (hle_b.trans (Ordinal.iSup_le hQ_ge))

end ScaledRefCombinators

/-! ## Section 4: Unconditional `sValAt p` Lower Bounds Through `psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0)` -/

section ConcreteExpSValAtBounds

private theorem psiN_two_one_zero_pow_lt_psiN_two_one_one {β : O} (hβ : β < psiN 2 1 1) :
    psiN 2 1 0 ^ β < psiN 2 1 1 := by
  have h1_theta : (1 : O) < thetaPsi21 := (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 1 := psiN_two_one_strictMono_of_lt_theta zero_lt_one h1_theta
  exact opow_lt_of_E (psiN_E 2 1 1) h01 hβ

private theorem psiN_two_one_zero_pow_lt_theta {β : O} (hβ : β < psiN 2 1 1) :
    psiN 2 1 0 ^ β < thetaPsi21 :=
  (psiN_two_one_zero_pow_lt_psiN_two_one_one hβ).trans psiN_two_one_one_lt_theta

private theorem refFamJump_iterOmega_pow_zero :
    RefFamJump 0 (psiN 2 1 0 ^ (0 : O)) (one iterOmega) := by
  rw [Ordinal.opow_zero]
  exact refFamJump_iterOmega

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (psiN 2 1 0 ^ (n + 1)) ≤ sValAt p (refPowSuccTree n)` at every floor `p : O`. -/
noncomputable def refPowSuccTree (n : ℕ) : Tree (sig 1) :=
  (refMulPsi21ZeroOp^[n + 1] iterOmega) nextEpsOp .z

theorem refFamJump_refMulPsi21ZeroOp_iter (n : ℕ) :
    RefFamJump 0 (psiN 2 1 0 ^ (n : O)) (one (refMulPsi21ZeroOp^[n] iterOmega)) := by
  induction n with
  | zero =>
    simpa [Function.iterate_zero] using refFamJump_iterOmega_pow_zero
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
    have hn_lt : (n : O) < psiN 2 1 0 :=
      (Ordinal.natCast_lt_omega0 n).trans_le (omega0_le_of_E_loc (omegaN_succ_E 0)) |>.trans
        omegaN_one_lt_psiN_two_one_zero
    have hstep := refFamJumpExp_refMulPsi21ZeroOp (n : O) hn_lt (one (refMulPsi21ZeroOp^[n] iterOmega)) ih
    exact refFamJump_subset_loc hstep fun _ hg => ⟨refMulPsi21ZeroOp, refMulPsi21ZeroOp^[n] iterOmega, rfl, rfl, hg⟩

theorem psiN_two_one_pow_succ_le_sValAt (n : ℕ) (p : O) :
    psiN 2 1 (psiN 2 1 0 ^ ((n : O) + 1)) ≤ sValAt p (refPowSuccTree n) := by
  have h1_theta : (1 : O) < thetaPsi21 := (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 1 := psiN_two_one_strictMono_of_lt_theta zero_lt_one h1_theta
  have hn1_lt : ((n : O) + 1) < psiN 2 1 1 := by
    have hnat : ((n + 1 : ℕ) : O) < ω := Ordinal.natCast_lt_omega0 (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at hnat
    exact (hnat.trans_le (omega0_le_of_E_loc (omegaN_succ_E 0))).trans
      (omegaN_one_lt_psiN_two_one_zero.trans h01)
  have hbound : (0 : O) + psiN 2 1 0 ^ ((n : O) + 1) < thetaPsi21 := by
    rw [zero_add]; exact psiN_two_one_zero_pow_lt_theta hn1_lt
  have hjump := refFamJump_refMulPsi21ZeroOp_iter (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at hjump
  have hms := hjump 0 hbound (one nextEpsOp) hasRefFamJump_nextEpsOp
  rw [zero_add] at hms
  have hjump1 : HasRefFamJump (psiN 2 1 0 ^ ((n : O) + 1))
      (one ((refMulPsi21ZeroOp^[n + 1] iterOmega) nextEpsOp)) :=
    hasRefFamJump_subset hms fun _ hg => ⟨refMulPsi21ZeroOp^[n + 1] iterOmega, nextEpsOp, rfl, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (psiN 2 1 0 ^ β) ≤ sValAt p (refPowBetaTree β)` for every `β < ΩN 1` and floor `p : O`. -/
noncomputable def refPowBetaTree (β : O) : Tree (sig 1) :=
  iterOpN 1 refMulPsi21ZeroOp iterOmega (askFreeRep β) nextEpsOp .z

theorem psiN_two_one_pow_beta_le_sValAt {β : O} (hβ : β < ΩN 1) (p : O) :
    psiN 2 1 (psiN 2 1 0 ^ β) ≤ sValAt p (refPowBetaTree β) := by
  have h1_theta : (1 : O) < thetaPsi21 := (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 1 := psiN_two_one_strictMono_of_lt_theta zero_lt_one h1_theta
  have hβ_lt_1 : β < psiN 2 1 1 := hβ.trans (omegaN_one_lt_psiN_two_one_zero.trans h01)
  have hspec := askFreeRep_spec hβ
  have hiter := refFamJumpExp_iterGeN_zero (big psiN_two_one_zero_E) (big psiN_two_one_zero_E)
    refFamJumpExp_refMulPsi21ZeroOp (ep psiN_two_one_zero_E) refFamJump_iterOmega_pow_zero β hβ
  rw [one_mul, zero_add] at hiter
  have hbound : (0 : O) + psiN 2 1 0 ^ β < thetaPsi21 := by
    rw [zero_add]; exact psiN_two_one_zero_pow_lt_theta hβ_lt_1
  have hms := hiter 0 hbound (one nextEpsOp) hasRefFamJump_nextEpsOp
  rw [zero_add] at hms
  have hjump1 : HasRefFamJump (psiN 2 1 0 ^ β)
      (one (iterOpN 1 refMulPsi21ZeroOp iterOmega (askFreeRep β) nextEpsOp)) :=
    hasRefFamJump_subset hms fun _ hg =>
      ⟨iterOpN 1 refMulPsi21ZeroOp iterOmega (askFreeRep β), nextEpsOp,
        ⟨refMulPsi21ZeroOp, iterOmega, askFreeRep β, rfl, rfl, hspec.1, hspec.2.ge, rfl⟩, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (psiN 2 1 0 ^ ω) ≤ sValAt p refPowOmegaTree` at every floor `p : O`. -/
noncomputable def refPowOmegaTree : Tree (sig 1) :=
  refPowBetaTree ω

theorem psiN_two_one_pow_omega_le_sValAt (p : O) :
    psiN 2 1 (psiN 2 1 0 ^ ω) ≤ sValAt p refPowOmegaTree := by
  have hω_lt : ω < ΩN 1 := by
    calc ω = ΩN 0 := (omegaN_zero).symm
      _ < ΩN 1 := omegaN_strictMono (by omega : 0 < 1)
  exact psiN_two_one_pow_beta_le_sValAt hω_lt p

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (psiN 2 1 0 ^ towerΩ k) ≤ sValAt p (refPowTowerTree k)` for every `k : ℕ` and floor `p : O`. -/
noncomputable def refPowTowerTree (k : ℕ) : Tree (sig 1) :=
  refExpTowerStep k iterOmega nextEpsOp .z

theorem psiN_two_one_pow_towerΩ_le_sValAt (k : ℕ) (p : O) :
    psiN 2 1 (psiN 2 1 0 ^ towerΩ k) ≤ sValAt p (refPowTowerTree k) := by
  have h1_theta : (1 : O) < thetaPsi21 := (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 1 := psiN_two_one_strictMono_of_lt_theta zero_lt_one h1_theta
  have htk_lt_1 : towerΩ k < psiN 2 1 1 := (towerΩ_lt_psiN_two_one_zero k).trans h01
  have hstep := refFamJumpExp_refExpTowerStep k 0 (ep psiN_two_one_zero_E) (one iterOmega)
    refFamJump_iterOmega_pow_zero
  rw [zero_add] at hstep
  have hbound : (0 : O) + psiN 2 1 0 ^ towerΩ k < thetaPsi21 := by
    rw [zero_add]; exact psiN_two_one_zero_pow_lt_theta htk_lt_1
  have hms := hstep 0 hbound (one nextEpsOp) hasRefFamJump_nextEpsOp
  rw [zero_add] at hms
  have hjump1 : HasRefFamJump (psiN 2 1 0 ^ towerΩ k)
      (one (refExpTowerStep k iterOmega nextEpsOp)) :=
    hasRefFamJump_subset hms fun _ hg =>
      ⟨refExpTowerStep k iterOmega, nextEpsOp,
        ⟨refExpTowerStep k, iterOmega, rfl, rfl, rfl⟩, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0) ≤ sValAt p refPowPsi21ZeroTree`. -/
noncomputable def refPowPsi21ZeroTree : Tree (sig 1) :=
  refExpPsi21ZeroOp iterOmega nextEpsOp .z

/-- **Main theorem (`psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0)` lower bound in `sValAt p`):**
at every floor `p : O` (including `p = 0`),
`psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0) ≤ sValAt p refPowPsi21ZeroTree`. -/
theorem psiN_two_one_pow_psiN_two_one_zero_le_sValAt (p : O) :
    psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0) ≤ sValAt p refPowPsi21ZeroTree := by
  have h1_theta : (1 : O) < thetaPsi21 := (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 1 := psiN_two_one_strictMono_of_lt_theta zero_lt_one h1_theta
  have hstep := refFamJumpExp_refExpPsi21ZeroOp 0 (ep psiN_two_one_zero_E) (one iterOmega)
    refFamJump_iterOmega_pow_zero
  rw [zero_add] at hstep
  have hbound : (0 : O) + psiN 2 1 0 ^ psiN 2 1 0 < thetaPsi21 := by
    rw [zero_add]; exact psiN_two_one_zero_pow_lt_theta h01
  have hms := hstep 0 hbound (one nextEpsOp) hasRefFamJump_nextEpsOp
  rw [zero_add] at hms
  have hjump1 : HasRefFamJump (psiN 2 1 0 ^ psiN 2 1 0)
      (one (refExpPsi21ZeroOp iterOmega nextEpsOp)) :=
    hasRefFamJump_subset hms fun _ hg =>
      ⟨refExpPsi21ZeroOp iterOmega, nextEpsOp,
        ⟨refExpPsi21ZeroOp, iterOmega, rfl, rfl, rfl⟩, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- **Consequence for `ConeDownSTowerFloorBypass`:**
at every floor `p : O`, `aboveSAt p (psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0))` is nonempty. -/
theorem aboveSAt_psiN_two_one_pow_psiN_two_one_zero_nonempty (p : O) :
    ∃ T : Tree (sig 1), aboveSAt p (psiN 2 1 (psiN 2 1 0 ^ psiN 2 1 0)) T :=
  ⟨refPowPsi21ZeroTree, psiN_two_one_pow_psiN_two_one_zero_le_sValAt p⟩

end ConcreteExpSValAtBounds

/-! ## Section 5: Axiom Audit -/

#print axioms psiN_two_one_succ_eq_iSup_nextRef
#print axioms nextRef_zero_eq_nextEps
#print axioms psiN_two_one_one_eq_iSup_nextEps
#print axioms gap_no_psiN_mul
#print axioms gap_no_psiN_opow
#print axioms mod_mul_nestPow_lt
#print axioms mod_opow_nestPow_lt
#print axioms nextRef_add_mul_nestPow_le_floorJoin
#print axioms nextRef_add_opow_nestPow_le_floorJoin
#print axioms refFamJumpMul_askOp_nest
#print axioms refFamJumpMul_diagOpN_zero
#print axioms refFamJumpMul_diagOpN_succ
#print axioms refFamJump_refMulPsi21ZeroOp
#print axioms refFamJumpExp_refMulPsi21ZeroOp
#print axioms refFamJumpExp_askOp_nest
#print axioms refFamJumpExp_diagOpN_zero
#print axioms refFamJumpExp_diagOpN_succ
#print axioms refFamJumpExp_refExpPsi21ZeroOp
#print axioms psiN_two_one_pow_succ_le_sValAt
#print axioms psiN_two_one_pow_beta_le_sValAt
#print axioms psiN_two_one_pow_omega_le_sValAt
#print axioms psiN_two_one_pow_towerΩ_le_sValAt
#print axioms psiN_two_one_pow_psiN_two_one_zero_le_sValAt
#print axioms aboveSAt_psiN_two_one_pow_psiN_two_one_zero_nonempty

end LogicUnity.CrossRepo.ConeDownSTowerPsi21GapHierarchy
