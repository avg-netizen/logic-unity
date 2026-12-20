import LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero
import LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — General `nextRef` Floor-Join Laws,
# Pure Level-1 Reflection Combinators, and Unconditional `sValAt p` Lower Bounds
# Through `psiN 2 1 (psiN 2 1 0 * ΩN 1)`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStartAt r₀`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy`:

- **Section 1 (Unconditional `nextRef` Specification for All `β : O`, `thetaPsi21 = psiN 2 1 (ΩN 2)`,
  Hull-Gap Lemma, and `nextRef` Floor-Join Diagonalization):**
  - `nextRef_spec_all`: removes the `β < ΩN 1` restriction of `ConeDownQIndexedStrength.nextRef_spec`,
    proving `α < nextRef β α ∧ nextRef β α < ΩN 2 ∧ GenReflect [baseN 2] (fsN 2 1) (nextRef β α) β`
    for ALL `β : O` and `α < ΩN 2`.
  - `thetaPsi21 := ⨆ n : ℕ, (psiN 2 1)^[n + 1] 0` with `iSup_psiN_two_one_iter_eq_omegaN_two :
    thetaPsi21 = psiN 2 1 (ΩN 2)` and strict monotonicity of `nextRef · s` and `psiN 2 1` below `thetaPsi21`.
  - `genHull_lt_psiN_two_one_zero`: exact hull-gap lemma below `psiN 2 1 0`.
  - `nextRef_psiN_two_one_zero_le_floorJoin`, `nextRef_add_nestPow_le_floorJoin`, and
    `nextRef_psiN_two_one_zero_mul_omegaN_one_le_floorJoin`: `nextRef` floor-join diagonalization
    for every `s ∈ [ΩN 1, ΩN 2)` and every floor `p : O`.
- **Section 2 (Pure Level-1 `HasRefFamJump` and Higher-Order `RefFamJump` Combinator Algebra):**
  - `nextEpsOp`, `iterOmega`, `refFamJump_diagOpN`, `refAddTowerStep k`, `refAddPsi21Zero` —
    reusing `ConeDownSTowerPsi21Zero`'s `Op`, `iterOpN`, `askOp`, and `diagOpN` combinators
    with `iterOmega` in place of `Tree.s` (no `pendingK`, no `zeroK 1`).
- **Section 3 (Unconditional `sValAt p` Lower Bounds Through `psiN 2 1 (psiN 2 1 0 * ΩN 1)`):**
  - Uniformly at every floor `p : O`:
    - `psiN 2 1 (psiN 2 1 0) ≤ sValAt p refPsi21ZeroTree`
    - `psiN 2 1 (psiN 2 1 0 + β) ≤ sValAt p (refAddBetaTree β)` for all `β < ΩN 1`
    - `psiN 2 1 (psiN 2 1 0 + towerΩ k) ≤ sValAt p (refAddTowerTree k)` for all `k : ℕ`
    - `psiN 2 1 (psiN 2 1 0 * β) ≤ sValAt p (refMulBetaTree β)` for all `β < ΩN 1`
    - `psiN 2 1 (psiN 2 1 0 * ΩN 1) ≤ sValAt p refPsi21ZeroMulOmega1Tree`
- **Section 4 (`R1Calculator` `< ε₀` Sanity Check & `#print axioms`).**

Honest scope: this module does NOT prove `SStart`, `SStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. `psiN 2 1 (psiN 2 1 0 * ΩN 1)` is strictly below `psiN 2 1 (psiN 2 1 1)`,
`thetaPsi21 = psiN 2 1 (ΩN 2)`, `psiN 2 1 (capN 2)`, and `ΩN 2`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy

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

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

private theorem one_le_of_pos {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

private theorem psiN_two_one_zero_E : E (psiN 2 1 0) := psiN_E 2 1 0

private theorem omegaN_one_lt_psiN_two_one_zero : ΩN 1 < psiN 2 1 0 :=
  (psiN_spec 2 1 0).1

private theorem omegaN_one_opow_lt_of_E_gt {b x : O} (hb : E b) (hΩ : ΩN 1 < b) (hx : x < b) :
    ΩN 1 ^ x < b := by
  have hEq : ΩN 1 ^ x = ω ^ (ΩN 1 * x) := by
    conv_lhs => rw [← omegaN_succ_E 0]
    rw [← Ordinal.opow_mul]
  rw [hEq]
  have h1 : ΩN 1 ≤ ω ^ ΩN 1 := Ordinal.right_le_opow _ one_lt_omega0
  have h2 : x ≤ ω ^ x := Ordinal.right_le_opow _ one_lt_omega0
  have hmul : ΩN 1 * x < b :=
    calc ΩN 1 * x ≤ ω ^ ΩN 1 * ω ^ x := mul_le_mul' h1 h2
      _ = ω ^ (ΩN 1 + x) := (Ordinal.opow_add ..).symm
      _ < b := pow hb (plus hb hΩ hx)
  exact pow hb hmul

/-! ## Section 1: General `nextRef`, `thetaPsi21 = psiN 2 1 (ΩN 2)`, Hull-Gap, and Floor-Join Laws -/

section NextRefGeneral

/-- `thetaPsi21 := ⨆ n : ℕ, (psiN 2 1)^[n + 1] 0`, the first fixed point of `psiN 2 1`
(proved equal to `psiN 2 1 (ΩN 2)` below). -/
noncomputable def thetaPsi21 : O := ⨆ n : ℕ, (psiN 2 1)^[n + 1] 0

/-- Unconditional specification of `nextRef β α` for ALL `β : O` and `α < ΩN 2`,
removing the `β < ΩN 1` restriction of `ConeDownQIndexedStrength.nextRef_spec`. -/
theorem nextRef_spec_all (β : O) {α : O} (hα : α < ΩN 2) :
    α < nextRef β α ∧ nextRef β α < ΩN 2 ∧ GenReflect [baseN 2] (fsN 2 1) (nextRef β α) β := by
  have hspec := genPsi_spec 1 [baseN 2] (fsN 2 1) β hα
  have hne : {x : O | α < x ∧ GenReflect [baseN 2] (fsN 2 1) x β}.Nonempty :=
    ⟨genPsi [baseN 2] (fsN 2 1) β α, hspec.1, hspec.2.2⟩
  have hmem := csInf_mem hne
  exact ⟨hmem.1, (nextRef_le hspec.1 hspec.2.2).trans_lt hspec.2.1, hmem.2⟩

theorem nextRef_E_all (β : O) {α : O} (hα : α < ΩN 2) : E (nextRef β α) :=
  (nextRef_spec_all β hα).2.2.e

theorem nextRef_mono_right_all (β : O) {α₁ α₂ : O} (hα₂ : α₂ < ΩN 2) (h12 : α₁ ≤ α₂) :
    nextRef β α₁ ≤ nextRef β α₂ :=
  nextRef_le (h12.trans_lt (nextRef_spec_all β hα₂).1) (nextRef_spec_all β hα₂).2.2

theorem nextRef_mono_left_all {β₁ β₂ α : O} (hα : α < ΩN 2) (h12 : β₁ ≤ β₂) :
    nextRef β₁ α ≤ nextRef β₂ α :=
  nextRef_le (nextRef_spec_all β₂ hα).1 ((nextRef_spec_all β₂ hα).2.2.down h12)

theorem nextRef_eq_psiN_all (β : O) : nextRef β (ΩN 1) = psiN 2 1 β := by
  apply le_antisymm
  · exact nextRef_le (psiN_spec 2 1 β).1 (psiN_spec 2 1 β).2.2
  · have hspec := nextRef_spec_all β (omegaN_strictMono (Nat.lt_succ_self 1))
    exact genPsi_le hspec.1 hspec.2.2

/-- Every ordinal `b > ΩN 1` that `u`-reflects for `u < thetaPsi21` strictly exceeds `u`. -/
theorem lt_of_genReflect_lt_theta {u b : O} (hu : u < thetaPsi21)
    (hb : ΩN 1 < b) (href : GenReflect [baseN 2] (fsN 2 1) b u) : u < b := by
  by_contra hle
  push Not at hle
  have hb_lt : b < thetaPsi21 := hle.trans_lt hu
  have hex : ∃ n : ℕ, b < (psiN 2 1)^[n + 1] 0 := Ordinal.lt_iSup_iff.mp hb_lt
  classical
  have hn := Nat.find_spec hex
  cases hn_eq : Nat.find hex with
  | zero =>
    rw [hn_eq] at hn
    have hge : psiN 2 1 0 ≤ b := genPsi_le hb (href.down (zero_le (a := u)))
    exact hn.not_ge hge
  | succ m =>
    rw [hn_eq] at hn
    have hnot : ¬ b < (psiN 2 1)^[m + 1] 0 :=
      Nat.find_min hex (hn_eq.symm ▸ Nat.lt_succ_self m)
    have hge_m : (psiN 2 1)^[m + 1] 0 ≤ b := le_of_not_gt hnot
    have href_m : GenReflect [baseN 2] (fsN 2 1) b ((psiN 2 1)^[m + 1] 0) :=
      href.down (hge_m.trans hle)
    have hge_succ : (psiN 2 1)^[m + 2] 0 ≤ b := by
      rw [Function.iterate_succ_apply']
      exact genPsi_le hb href_m
    exact hn.not_ge hge_succ

theorem lt_nextRef_of_lt_theta {u s : O} (hu : u < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2) : u < nextRef u s :=
  lt_of_genReflect_lt_theta hu (hs_ge.trans_lt (nextRef_spec_all u hs_lt).1)
    (nextRef_spec_all u hs_lt).2.2

theorem nextRef_strictMono_left_of_lt_theta {u v s : O} (huv : u < v) (hv : v < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2) : nextRef u s < nextRef v s := by
  have hspec := nextRef_spec_all v hs_lt
  have hu_lt : u < nextRef v s := huv.trans (lt_nextRef_of_lt_theta hv hs_ge hs_lt)
  obtain ⟨c, h1, h2, h3⟩ := hspec.2.2.sub huv (GenHull.old hu_lt) hspec.1
  exact (nextRef_le h1 h3).trans_lt h2

theorem psiN_two_one_lt_nextRef_of_lt {v u s : O} (hvu : v < u) (hu : u < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2) : psiN 2 1 v < nextRef u s := by
  have hspec := nextRef_spec_all u hs_lt
  have hv_lt : v < nextRef u s := hvu.trans (lt_nextRef_of_lt_theta hu hs_ge hs_lt)
  obtain ⟨c, h1, h2, h3⟩ := hspec.2.2.sub hvu (GenHull.old hv_lt) (hs_ge.trans_lt hspec.1)
  exact (genPsi_le h1 h3).trans_lt h2

theorem psiN_two_one_strictMono_of_lt_theta {u v : O} (huv : u < v) (hv : v < thetaPsi21) :
    psiN 2 1 u < psiN 2 1 v := by
  rw [← nextRef_eq_psiN_all u, ← nextRef_eq_psiN_all v]
  exact nextRef_strictMono_left_of_lt_theta huv hv le_rfl (omegaN_strictMono (Nat.lt_succ_self 1))

theorem psiN_two_one_iter_strictMono : StrictMono (fun n : ℕ => (psiN 2 1)^[n + 1] 0) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero =>
    have h0 : (0 : O) < psiN 2 1 0 := ep (psiN_E 2 1 0)
    have hspec := psiN_spec 2 1 (psiN 2 1 0)
    obtain ⟨c, h1, h2, h3⟩ := hspec.2.2.sub h0 (GenHull.old (ep hspec.2.2.e)) hspec.1
    exact (genPsi_le h1 h3).trans_lt h2
  | succ k ih =>
    have hspec := psiN_spec 2 1 ((psiN 2 1)^[k + 2] 0)
    have hge : (psiN 2 1)^[k + 1] 0 < psiN 2 1 ((psiN 2 1)^[k + 2] 0) := by
      have hstep : psiN 2 1 ((psiN 2 1)^[k + 1] 0) ≤ psiN 2 1 ((psiN 2 1)^[k + 2] 0) :=
        genPsi_le hspec.1 (hspec.2.2.down ih.le)
      rw [← Function.iterate_succ_apply' (f := psiN 2 1) (k + 1)] at hstep
      exact ih.trans_le hstep
    rw [Function.iterate_succ_apply' (f := psiN 2 1) (k + 2)]
    have hgoal : psiN 2 1 ((psiN 2 1)^[k + 1] 0) < psiN 2 1 ((psiN 2 1)^[k + 2] 0) := by
      obtain ⟨c, h1, h2, h3⟩ := hspec.2.2.sub ih (GenHull.old hge) hspec.1
      exact (genPsi_le h1 h3).trans_lt h2
    rwa [← Function.iterate_succ_apply' (f := psiN 2 1) (k + 1)] at hgoal

theorem psiN_two_one_iter_lt_theta (n : ℕ) : (psiN 2 1)^[n + 1] 0 < thetaPsi21 :=
  (psiN_two_one_iter_strictMono (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (fun k => (psiN 2 1)^[k + 1] 0) (n + 1))

theorem psiN_two_one_zero_lt_theta : psiN 2 1 0 < thetaPsi21 :=
  psiN_two_one_iter_lt_theta 0

theorem psiN_two_one_one_lt_theta : psiN 2 1 1 < thetaPsi21 := by
  have h1 : (1 : O) < psiN 2 1 0 := big (psiN_E 2 1 0)
  have hlt : psiN 2 1 1 < (psiN 2 1)^[2] 0 := by
    change psiN 2 1 1 < psiN 2 1 (psiN 2 1 0)
    exact psiN_two_one_strictMono_of_lt_theta h1 psiN_two_one_zero_lt_theta
  exact hlt.trans (psiN_two_one_iter_lt_theta 1)

theorem thetaPsi21_lt_omegaN_two : thetaPsi21 < ΩN 2 := by
  have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
    rw [Cardinal.lift_id, Cardinal.mk_nat]
    exact aleph0_lt_aleph_succ 1
  refine iSup_lt_omegaN_succ hnat fun n => ?_
  rw [Function.iterate_succ_apply']
  exact (psiN_spec 2 1 _).2.1

theorem genHull_empty_lt_of_lt_omegaN_two {b x : O} (hb : E b)
    (hx : GenHull [baseN 2] (fsN 2 1) b x) (hx_lt : x < ΩN 2) : x < b := by
  induction hx with
  | old h => exact h
  | c hc =>
    simp only [List.mem_singleton] at hc
    exact False.elim (hx_lt.ne hc)
  | @app _ _ hf _ _ =>
    simp [fsN, psiStack] at hf
  | @add u v _ _ ihu ihv =>
    exact plus hb (ihu (le_self_add.trans_lt hx_lt)) (ihv (le_add_self.trans_lt hx_lt))
  | @exp u _ ihu =>
    have hu_lt : u < ΩN 2 := (Ordinal.right_le_opow u one_lt_omega0).trans_lt hx_lt
    exact pow hb (ihu hu_lt)

/-- **Exact identification of `psiN 2 1 (ΩN 2)` as `thetaPsi21 = ⨆ n, (psiN 2 1)^[n + 1] 0`.** -/
theorem iSup_psiN_two_one_iter_eq_omegaN_two :
    thetaPsi21 = psiN 2 1 (ΩN 2) := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun n => ?_
    induction n with
    | zero =>
      exact genPsi_le (psiN_spec 2 1 (ΩN 2)).1 ((psiN_spec 2 1 (ΩN 2)).2.2.down (zero_le (a := _)))
    | succ k ih =>
      have hk_lt : (psiN 2 1)^[k + 1] 0 < ΩN 2 := by
        rw [Function.iterate_succ_apply']; exact (psiN_spec 2 1 _).2.1
      rw [Function.iterate_succ_apply']
      exact genPsi_le (psiN_spec 2 1 (ΩN 2)).1 ((psiN_spec 2 1 (ΩN 2)).2.2.down hk_lt.le)
  · have hpos : ΩN 1 < thetaPsi21 :=
      (psiN_spec 2 1 0).1.trans_le (Ordinal.le_iSup (fun k => (psiN 2 1)^[k + 1] 0) 0)
    have hlim : Order.IsSuccLimit thetaPsi21 := by
      refine ⟨not_isMin_of_lt ((ep (omegaN_succ_E 0)).trans hpos), fun b hb => ?_⟩
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hb.lt
      exact hb.2 hn ((psiN_two_one_iter_strictMono (Nat.lt_succ_self n)).trans_le
        (Ordinal.le_iSup (fun k => (psiN 2 1)^[k + 1] 0) (n + 1)))
    have hE : E thetaPsi21 := by
      apply le_antisymm
      · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
        refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
        have hEn : E ((psiN 2 1)^[n + 1] 0) := by
          rw [Function.iterate_succ_apply']; exact psiN_E 2 1 _
        exact (pow hEn hn).le.trans (Ordinal.le_iSup (fun k => (psiN 2 1)^[k + 1] 0) n)
      · exact Ordinal.right_le_opow _ one_lt_omega0
    refine genPsi_le hpos ?_
    rw [GenReflect]
    refine ⟨hE, fun u hu hcu x hx => ?_⟩
    have hu_lt : u < thetaPsi21 :=
      genHull_empty_lt_of_lt_omegaN_two hE hcu hu
    obtain ⟨n₁, hn₁⟩ := Ordinal.lt_iSup_iff.mp hu_lt
    obtain ⟨n₂, hn₂⟩ := Ordinal.lt_iSup_iff.mp hx
    let n : ℕ := max n₁ n₂
    have hxc : x < (psiN 2 1)^[n + 2] 0 :=
      hn₂.trans (psiN_two_one_iter_strictMono ((le_max_right n₁ n₂).trans_lt (Nat.lt_succ_self n)))
    have hct : (psiN 2 1)^[n + 2] 0 < thetaPsi21 := psiN_two_one_iter_lt_theta (n + 1)
    have hun : u ≤ (psiN 2 1)^[n + 1] 0 :=
      (hn₁.trans_le (psiN_two_one_iter_strictMono.monotone (le_max_left n₁ n₂))).le
    have href : GenReflect [baseN 2] (fsN 2 1) ((psiN 2 1)^[n + 2] 0) u := by
      rw [Function.iterate_succ_apply']
      exact (psiN_spec 2 1 ((psiN 2 1)^[n + 1] 0)).2.2.down hun
    exact ⟨(psiN 2 1)^[n + 2] 0, hxc, hct, href⟩

/-- **Exact hull-gap lemma below `psiN 2 1 0`:**
for every `E`-number `a < ΩN 1` and every `x ∈ GenHull [baseN 2] (fsN 2 0) a`,
if `x < psiN 2 1 0` then `x < a`. -/
theorem genHull_lt_psiN_two_one_zero {a x : O} (ha : E a)
    (hx : GenHull [baseN 2] (fsN 2 0) a x) (hxl : x < psiN 2 1 0) : x < a := by
  induction hx with
  | old h => exact h
  | c hc =>
    simp only [List.mem_singleton] at hc
    exact False.elim ((hxl.trans (psiN_spec 2 1 0).2.1).ne hc)
  | @app f v hf _ _ =>
    have hf_eq : f = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hf; exact hf
    rw [hf_eq] at hxl
    have hge : psiN 2 1 0 ≤ psiN 2 1 v :=
      genPsi_le (psiN_spec 2 1 v).1 ((psiN_spec 2 1 v).2.2.down (zero_le (a := v)))
    exact False.elim (hxl.not_ge hge)
  | @add u v _ _ ihu ihv =>
    exact plus ha (ihu (le_self_add.trans_lt hxl)) (ihv (le_add_self.trans_lt hxl))
  | @exp u _ ihu =>
    exact pow ha (ihu ((Ordinal.right_le_opow u one_lt_omega0).trans_lt hxl))

/-- Limit continuity of `nextRef · s` along a normal function `u` below `thetaPsi21`. -/
theorem nextRef_limit_iSup {q : O} (hlim : Order.IsSuccLimit q)
    {u : O → O} (hu : Order.IsNormal u) (huq : u q < thetaPsi21)
    {s : O} (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2) :
    nextRef (u q) s ≤ ⨆ r : Set.Iio q, nextRef (u r.val) s := by
  set b : O := ⨆ r : Set.Iio q, nextRef (u r.val) s
  have hsb : s < b :=
    (nextRef_spec_all (u 0) hs_lt).1.trans_le
      (Ordinal.le_iSup (fun r : Set.Iio q => nextRef (u r.val) s) ⟨0, hlim.pos⟩)
  have hstrict : ∀ r₁ r₂ : Set.Iio q, r₁.val < r₂.val →
      nextRef (u r₁.val) s < nextRef (u r₂.val) s := by
    intro r₁ r₂ h12
    exact nextRef_strictMono_left_of_lt_theta (hu.strictMono h12)
      ((hu.strictMono r₂.2).trans huq) hs_ge hs_lt
  have hblim : Order.IsSuccLimit b := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt hsb), fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    let r' : Set.Iio q := ⟨r.val + 1, hlim.succ_lt r.2⟩
    exact hx.2 hr ((hstrict r r' (lt_add_one r.val)).trans_le
      (Ordinal.le_iSup (fun t : Set.Iio q => nextRef (u t.val) s) r'))
  have hbE : E b := by
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨r, hr⟩ := Ordinal.lt_iSup_iff.mp hx
      exact (pow (nextRef_E_all (u r.val) hs_lt) hr).le.trans
        (Ordinal.le_iSup (fun t : Set.Iio q => nextRef (u t.val) s) r)
    · exact Ordinal.right_le_opow _ one_lt_omega0
  refine nextRef_le hsb ?_
  rw [GenReflect]
  refine ⟨hbE, fun v hv _ x hx => ?_⟩
  obtain ⟨r₁, hr₁, hvr₁⟩ := O11Gain2.pre hu hlim.pos hv
  obtain ⟨r₂, hr₂⟩ := Ordinal.lt_iSup_iff.mp hx
  let w : O := max (r₁ + 1) (r₂.val + 1)
  have hw_lt : w < q := max_lt (hlim.succ_lt hr₁) (hlim.succ_lt r₂.2)
  let wr : Set.Iio q := ⟨w, hw_lt⟩
  let wr' : Set.Iio q := ⟨w + 1, hlim.succ_lt hw_lt⟩
  have hxc : x < nextRef (u wr.val) s :=
    hr₂.trans (hstrict r₂ wr ((lt_add_one r₂.val).trans_le (le_max_right _ _)))
  have hcb : nextRef (u wr.val) s < b :=
    (hstrict wr wr' (lt_add_one w)).trans_le
      (Ordinal.le_iSup (fun t : Set.Iio q => nextRef (u t.val) s) wr')
  have hvw : v ≤ u wr.val :=
    (hvr₁ w ((lt_add_one r₁).trans_le (le_max_left _ _))).le
  exact ⟨nextRef (u wr.val) s, hxc, hcb, (nextRef_spec_all (u wr.val) hs_lt).2.2.down hvw⟩

/-- **`nextRef` floor-join diagonalization at `psiN 2 1 0`:**
for every `s ∈ [ΩN 1, ΩN 2)` and floor `p : O`, if `nextRef q s ≤ f q` for all `q ∈ [p, ΩN 1)`,
then `nextRef (psiN 2 1 0) s ≤ floorJoin 2 0 p f`. -/
theorem nextRef_psiN_two_one_zero_le_floorJoin {p s : O} {f : O → O}
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 → nextRef q s ≤ f q) :
    nextRef (psiN 2 1 0) s ≤ floorJoin 2 0 p f := by
  have hspec := nextRef_spec_all (psiN 2 1 0) hs_lt
  refine le_floorJoin ⟨hspec.2.1, fun a ea pa ha_lt z hz hc => ?_⟩
  suffices h : ∃ q, p ≤ q ∧ q < a ∧ z < nextRef q s by
    obtain ⟨q, hpq, hqa, hzq⟩ := h
    exact ⟨q, hqa, hzq.trans_le (hf q hpq (hqa.trans ha_lt))⟩
  induction hc with
  | @old x hx =>
    exact ⟨p, le_rfl, pa, (hx.trans (ha_lt.trans_le hs_ge)).trans (nextRef_spec_all p hs_lt).1⟩
  | @c c hcmem =>
    simp only [List.mem_singleton] at hcmem
    exact False.elim ((hz.trans hspec.2.1).ne hcmem)
  | @add x y _ _ ihx ihy =>
    obtain ⟨q₁, hp₁, hq₁, hxq⟩ := ihx (le_self_add.trans_lt hz)
    obtain ⟨q₂, hp₂, hq₂, hyq⟩ := ihy (le_add_self.trans_lt hz)
    let q : O := max q₁ q₂
    refine ⟨q, hp₁.trans (le_max_left _ _), max_lt hq₁ hq₂, ?_⟩
    exact plus (nextRef_E_all q hs_lt)
      (hxq.trans_le (nextRef_mono_left_all hs_lt (le_max_left _ _)))
      (hyq.trans_le (nextRef_mono_left_all hs_lt (le_max_right _ _)))
  | @exp x _ ihx =>
    obtain ⟨q, hpq, hqa, hxq⟩ := ihx ((Ordinal.right_le_opow x one_lt_omega0).trans_lt hz)
    exact ⟨q, hpq, hqa, pow (nextRef_E_all q hs_lt) hxq⟩
  | @app g v hgf hv _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq] at hz ⊢
    rcases le_or_gt (psiN 2 1 v) s with hle | hgt
    · exact ⟨p, le_rfl, pa, hle.trans_lt (nextRef_spec_all p hs_lt).1⟩
    · have hv_lt : v < psiN 2 1 0 := by
        by_contra hge
        push Not at hge
        exact hz.not_ge (nextRef_le hgt ((psiN_spec 2 1 v).2.2.down hge))
      have hv_lt_a : v < a := genHull_lt_psiN_two_one_zero ea hv hv_lt
      let q : O := max p (v + 1)
      have hqa : q < a := max_lt pa (plus ea hv_lt_a (big ea))
      have hvq : v < q := (lt_add_one v).trans_le (le_max_right _ _)
      have hq_theta : q < thetaPsi21 :=
        ((hqa.trans ha_lt).trans omegaN_one_lt_psiN_two_one_zero).trans psiN_two_one_zero_lt_theta
      exact ⟨q, le_max_left _ _, hqa, psiN_two_one_lt_nextRef_of_lt hvq hq_theta hs_ge hs_lt⟩

private theorem nestPow_strictMono_loc (bs : List O) : StrictMono (nestPow bs) := by
  induction bs with
  | nil => exact fun _ _ h => h
  | cons β bs ih =>
    intro x y hxy
    exact (isNormal_opow (big (omegaN_succ_E 0))).strictMono
      ((isNormal_add_right β).strictMono (ih hxy))

private theorem nestPow_isNormal_loc (bs : List O) : Order.IsNormal (nestPow bs) := by
  induction bs with
  | nil => exact Order.IsNormal.id
  | cons β bs ih =>
    exact ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp ih

private theorem nestPow_eq_opow_loc (bs : List O) (x : O) (hx : ∃ γ : O, x = ΩN 1 ^ γ) :
    ∃ γ : O, nestPow bs x = ΩN 1 ^ γ := by
  cases bs with
  | nil => exact hx
  | cons β bs => exact ⟨β + nestPow bs x, rfl⟩

private theorem le_add_mod_omegaN_one_opow_loc (γ : O) {D z : O} (hz : z < D + ΩN 1 ^ γ) :
    z ≤ D + z % (ΩN 1 ^ γ) := by
  set M : O := ΩN 1 ^ γ
  have hMpos : (0 : O) < M := by
    have h1 : (0 : O) < ΩN 1 := ep (omegaN_succ_E 0)
    exact Ordinal.opow_pos γ h1
  have hq : z / M ≤ D / M := by
    by_contra hlt
    push Not at hlt
    have h1 : D / M + 1 ≤ z / M := Order.add_one_le_of_lt hlt
    have hDlt : D < M * (D / M + 1) := by
      calc D = M * (D / M) + D % M := (Ordinal.div_add_mod D M).symm
        _ < M * (D / M) + M := (isNormal_add_right _).strictMono (Ordinal.mod_lt D hMpos.ne')
        _ = M * (D / M + 1) := by rw [mul_add, mul_one]
    have hDM : D + M ≤ M * (D / M + 1) + M := add_le_add hDlt.le le_rfl
    have hDM2 : M * (D / M + 1) ≤ D + M := by
      have hge : M * (D / M) ≤ D := by
        calc M * (D / M) ≤ M * (D / M) + D % M := le_self_add
          _ = D := Ordinal.div_add_mod D M
      calc M * (D / M + 1) = M * (D / M) + M := by rw [mul_add, mul_one]
        _ ≤ D + M := add_le_add hge le_rfl
    have hle1 : M * (D / M + 1) ≤ z := by
      calc M * (D / M + 1) ≤ M * (z / M) := mul_le_mul_right h1 M
        _ ≤ M * (z / M) + z % M := le_self_add
        _ = z := Ordinal.div_add_mod z M
    -- Actually, we need D + M ≤ M * (z / M) when D / M + 1 ≤ z / M? Wait: D < M * (D/M + 1),
    -- so if D/M + 1 < z/M then D + M < M * (D/M + 1) + M = M * (D/M + 2) ≤ M * (z/M) ≤ z.
    -- Wait: what if z / M = D / M + 1? Then z = M * (D / M + 1) + z % M.
    -- And D + M = M * (D / M) + (D % M + M) = M * (D / M) + M = M * (D / M + 1) (since M is add-principal!).
    -- So M * (D / M + 1) = D + M ≤ z, contradicting z < D + M!
    have hM_prin : Ordinal.IsPrincipal (· + ·) M := by
      have hEq : M = ω ^ (ΩN 1 * γ) := by
        show ΩN 1 ^ γ = ω ^ (ΩN 1 * γ)
        conv_lhs => rw [← omegaN_succ_E 0]
        rw [← Ordinal.opow_mul]
      rw [hEq]
      exact isPrincipal_add_omega0_opow _
    have hDM_eq : D + M = M * (D / M + 1) := by
      calc D + M = M * (D / M) + D % M + M := by rw [Ordinal.div_add_mod D M]
        _ = M * (D / M) + (D % M + M) := add_assoc ..
        _ = M * (D / M) + M := by rw [hM_prin.add_eq_right (Ordinal.mod_lt D hMpos.ne')]
        _ = M * (D / M + 1) := by rw [mul_add, mul_one]
    exact hz.not_ge (hDM_eq ▸ hle1)
  calc z = M * (z / M) + z % M := (Ordinal.div_add_mod z M).symm
    _ ≤ M * (D / M) + z % M := add_le_add (mul_le_mul_right hq M) le_rfl
    _ ≤ D + z % M := add_le_add (by
        calc M * (D / M) ≤ M * (D / M) + D % M := le_self_add
          _ = D := Ordinal.div_add_mod D M) le_rfl

/-- **`nextRef` nested `ΩN 1`-power floor-join diagonalization:**
for every `bs : List O`, `α δ p s : O` with `nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`,
`α + nestPow bs (ΩN 1 ^ (δ + 1)) < thetaPsi21`, and `ΩN 1 ≤ s < ΩN 2`,
if `nextRef (α + nestPow bs (ΩN 1 ^ δ * q)) s ≤ f q` for all `q ∈ [p, ΩN 1)`,
then `nextRef (α + nestPow bs (ΩN 1 ^ (δ + 1))) s ≤ floorJoin 2 0 p f`. -/
theorem nextRef_add_nestPow_le_floorJoin (bs : List O) {α δ p s : O} {f : O → O}
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hαM_theta : α + nestPow bs (ΩN 1 ^ (δ + 1)) < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 → nextRef (α + nestPow bs (ΩN 1 ^ δ * q)) s ≤ f q) :
    nextRef (α + nestPow bs (ΩN 1 ^ (δ + 1))) s ≤ floorJoin 2 0 p f := by
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  obtain ⟨γM, hγM⟩ := nestPow_eq_opow_loc bs (ΩN 1 ^ (δ + 1)) ⟨δ + 1, rfl⟩
  have hspec := nextRef_spec_all (α + M) hs_lt
  refine le_floorJoin ⟨hspec.2.1, fun a ea pa ha_lt z hz hc => ?_⟩
  suffices h : ∃ q, p ≤ q ∧ q < a ∧ z < nextRef (α + nestPow bs (ΩN 1 ^ δ * q)) s by
    obtain ⟨q, hpq, hqa, hzq⟩ := h
    exact ⟨q, hqa, hzq.trans_le (hf q hpq (hqa.trans ha_lt))⟩
  induction hc with
  | @old x hx =>
    exact ⟨p, le_rfl, pa,
      (hx.trans (ha_lt.trans_le hs_ge)).trans (nextRef_spec_all _ hs_lt).1⟩
  | @c c hcmem =>
    simp only [List.mem_singleton] at hcmem
    exact False.elim ((hz.trans hspec.2.1).ne hcmem)
  | @add x y _ _ ihx ihy =>
    obtain ⟨q₁, hp₁, hq₁, hxq⟩ := ihx (le_self_add.trans_lt hz)
    obtain ⟨q₂, hp₂, hq₂, hyq⟩ := ihy (le_add_self.trans_lt hz)
    let q : O := max q₁ q₂
    refine ⟨q, hp₁.trans (le_max_left _ _), max_lt hq₁ hq₂, ?_⟩
    have hm₁ : α + nestPow bs (ΩN 1 ^ δ * q₁) ≤ α + nestPow bs (ΩN 1 ^ δ * q) :=
      add_le_add le_rfl ((nestPow_strictMono_loc bs).monotone (mul_le_mul_right (le_max_left _ _) _))
    have hm₂ : α + nestPow bs (ΩN 1 ^ δ * q₂) ≤ α + nestPow bs (ΩN 1 ^ δ * q) :=
      add_le_add le_rfl ((nestPow_strictMono_loc bs).monotone (mul_le_mul_right (le_max_right _ _) _))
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
    · have hv_lt : v < α + M := by
        by_contra hge
        push Not at hge
        exact hz.not_ge (nextRef_le hgt ((psiN_spec 2 1 v).2.2.down hge))
      have hmod : v % M < nestPow bs (ΩN 1 ^ δ * a) := mod_nestPow_lt bs hM_lt ea ha_lt hv
      have hnorm : Order.IsNormal (fun q => nestPow bs (ΩN 1 ^ δ * q)) :=
        (nestPow_isNormal_loc bs).comp
          (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0))))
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
      have hvm_lt : v % M < nestPow bs (ΩN 1 ^ δ * q) :=
        hq₀_gt q ((lt_add_one q₀).trans_le (le_max_right _ _))
      have hv_le : v ≤ α + v % M := by
        have hM_eq : M = ΩN 1 ^ γM := hγM
        rw [hM_eq] at hv_lt ⊢
        exact le_add_mod_omegaN_one_opow_loc γM hv_lt
      have hv_lt_q : v < α + nestPow bs (ΩN 1 ^ δ * q) :=
        hv_le.trans_lt ((isNormal_add_right α).strictMono hvm_lt)
      have hq_lt_M : nestPow bs (ΩN 1 ^ δ * q) < M := by
        apply nestPow_strictMono_loc bs
        have hq_lt_Ω1 : q < ΩN 1 := hqa.trans ha_lt
        rw [Ordinal.opow_add, Ordinal.opow_one]
        exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono hq_lt_Ω1
      have hαq_theta : α + nestPow bs (ΩN 1 ^ δ * q) < thetaPsi21 :=
        ((isNormal_add_right α).strictMono hq_lt_M).trans hαM_theta
      exact ⟨q, le_max_left _ _, hqa,
        psiN_two_one_lt_nextRef_of_lt hv_lt_q hαq_theta hs_ge hs_lt⟩

theorem psiN_two_one_zero_mul_omegaN_one_lt_psiN_two_one_one :
    psiN 2 1 0 * ΩN 1 < psiN 2 1 1 := by
  have h1_theta : (1 : O) < thetaPsi21 := (big psiN_two_one_zero_E).trans psiN_two_one_zero_lt_theta
  have h01 : psiN 2 1 0 < psiN 2 1 1 :=
    psiN_two_one_strictMono_of_lt_theta zero_lt_one h1_theta
  have hΩ1 : ΩN 1 < psiN 2 1 1 := (psiN_spec 2 1 1).1
  have h1 : psiN 2 1 0 ≤ ω ^ psiN 2 1 0 := Ordinal.right_le_opow _ one_lt_omega0
  have h2 : ΩN 1 ≤ ω ^ ΩN 1 := Ordinal.right_le_opow _ one_lt_omega0
  calc psiN 2 1 0 * ΩN 1 ≤ ω ^ psiN 2 1 0 * ω ^ ΩN 1 := mul_le_mul' h1 h2
    _ = ω ^ (psiN 2 1 0 + ΩN 1) := (Ordinal.opow_add ..).symm
    _ < psiN 2 1 1 := pow (psiN_E 2 1 1) (plus (psiN_E 2 1 1) h01 hΩ1)

theorem psiN_two_one_zero_mul_omegaN_one_lt_theta :
    psiN 2 1 0 * ΩN 1 < thetaPsi21 :=
  psiN_two_one_zero_mul_omegaN_one_lt_psiN_two_one_one.trans psiN_two_one_one_lt_theta

/-- **`GenHull` quotient bound below `psiN 2 1 0 * ΩN 1`:**
for every `E`-number `a < ΩN 1` and `v ∈ GenHull [baseN 2] (fsN 2 0) a` with
`v < psiN 2 1 0 * ΩN 1`, we have `v / psiN 2 1 0 < a`. -/
theorem div_psiN_two_one_zero_lt {a v : O} (ea : E a) (ha_lt : a < ΩN 1)
    (hv : GenHull [baseN 2] (fsN 2 0) a v) (hvl : v < psiN 2 1 0 * ΩN 1) :
    v / psiN 2 1 0 < a := by
  set B : O := psiN 2 1 0
  have hBpos : (0 : O) < B := ep (psiN_E 2 1 0)
  have hB_prin : Ordinal.IsPrincipal (· + ·) B := E_isPrincipal_add (psiN_E 2 1 0)
  induction hv with
  | @old x hx =>
    have hxB : x < B := (hx.trans ha_lt).trans omegaN_one_lt_psiN_two_one_zero
    rw [Ordinal.div_eq_zero_of_lt hxB]
    exact ep ea
  | @c c hcmem =>
    simp only [List.mem_singleton] at hcmem
    have hlt2 : B * ΩN 1 < ΩN 2 :=
      psiN_two_one_zero_mul_omegaN_one_lt_psiN_two_one_one.trans (psiN_spec 2 1 1).2.1
    exact False.elim ((hvl.trans hlt2).ne hcmem)
  | @app g u hgf _ _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq] at hvl ⊢
    have hu0 : u = 0 := by
      by_contra hne
      have h1u : (1 : O) ≤ u := one_le_of_pos (pos_iff_ne_zero.mpr hne)
      have hge : psiN 2 1 1 ≤ psiN 2 1 u :=
        genPsi_le (psiN_spec 2 1 u).1 ((psiN_spec 2 1 u).2.2.down h1u)
      exact (hvl.trans psiN_two_one_zero_mul_omegaN_one_lt_psiN_two_one_one).not_ge hge
    rw [hu0]
    show B / B < a
    rw [Ordinal.div_self hBpos.ne']
    exact big ea
  | @add x y _ _ ihx ihy =>
    have hx : x / B < a := ihx (le_self_add.trans_lt hvl)
    have hy : y / B < a := ihy (le_add_self.trans_lt hvl)
    by_cases hy0 : y / B = 0
    · have hy_lt : y < B := by
        rw [← Ordinal.div_add_mod y B, hy0, mul_zero, zero_add]
        exact Ordinal.mod_lt y hBpos.ne'
      have hrem : x % B + y < B := hB_prin (Ordinal.mod_lt x hBpos.ne') hy_lt
      have hxy : x + y = B * (x / B) + (x % B + y) := by
        rw [← add_assoc, Ordinal.div_add_mod x B]
      rw [hxy, Ordinal.mul_add_div _ hBpos.ne', Ordinal.div_eq_zero_of_lt hrem, add_zero]
      exact hx
    · have hy_pos : (0 : O) < y / B := pos_iff_ne_zero.mpr hy0
      have h1y : (1 : O) ≤ y / B := one_le_of_pos hy_pos
      have hrem_abs : x % B + B * (y / B) = B * (y / B) := by
        have hdecomp : B * (y / B) = B + B * (y / B - 1) := by
          calc B * (y / B) = B * (1 + (y / B - 1)) := by rw [Ordinal.add_sub_cancel_of_le h1y]
            _ = B * 1 + B * (y / B - 1) := mul_add ..
            _ = B + B * (y / B - 1) := by rw [mul_one]
        rw [hdecomp, ← add_assoc, hB_prin.add_eq_right (Ordinal.mod_lt x hBpos.ne')]
      have hxy : x + y = B * (x / B + y / B) + y % B := by
        calc x + y = (B * (x / B) + x % B) + (B * (y / B) + y % B) := by
              rw [Ordinal.div_add_mod x B, Ordinal.div_add_mod y B]
          _ = B * (x / B) + (x % B + B * (y / B)) + y % B := by simp only [add_assoc]
          _ = B * (x / B) + B * (y / B) + y % B := by rw [hrem_abs]
          _ = B * (x / B + y / B) + y % B := by rw [mul_add]
      rw [hxy, Ordinal.mul_add_div _ hBpos.ne',
        Ordinal.div_eq_zero_of_lt (Ordinal.mod_lt y hBpos.ne'), add_zero]
      exact plus ea hx hy
  | @exp x hx _ =>
    rcases lt_or_ge x B with hxB | hBx
    · have hpow_lt : ω ^ x < B := pow (psiN_E 2 1 0) hxB
      rw [Ordinal.div_eq_zero_of_lt hpow_lt]
      exact ep ea
    · have hBΩ : B * ΩN 1 = ω ^ (B + ΩN 1) := by
        have hBE : ω ^ B = B := psiN_E 2 1 0
        conv_lhs => rw [← hBE, ← omegaN_succ_E 0]
        rw [← Ordinal.opow_add]
      have hx_lt : x < B + ΩN 1 := by
        by_contra hge
        push Not at hge
        have hle : B * ΩN 1 ≤ ω ^ x := by
          rw [hBΩ]; exact Ordinal.opow_le_opow_right omega0_pos hge
        exact hvl.not_ge hle
      set r : O := x - B
      have hx_eq : x = B + r := (Ordinal.add_sub_cancel_of_le hBx).symm
      have hr_lt_Ω1 : r < ΩN 1 := by
        by_contra hge; push Not at hge
        exact hx_lt.not_ge (by rw [hx_eq]; exact add_le_add le_rfl hge)
      have hΩ1_dvd_B : ΩN 1 ∣ B := by
        refine ⟨ω ^ B, ?_⟩
        calc B = ω ^ B := (psiN_E 2 1 0).symm
          _ = ω ^ (ΩN 1 + B) := by rw [hB_prin.add_eq_right omegaN_one_lt_psiN_two_one_zero]
          _ = ω ^ (ΩN 1) * ω ^ B := Ordinal.opow_add ..
          _ = ΩN 1 * ω ^ B := by rw [omegaN_succ_E 0]
      obtain ⟨k, hk⟩ := hΩ1_dvd_B
      have hr_mod : r = x % ΩN 1 := by
        rw [hx_eq, hk, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr_lt_Ω1]
      have hr_lt_a : r < a := by
        rw [hr_mod]
        exact mod_omegaN_lt (N := 2) (k := 0) (by omega) ea ha_lt hx
      have hωx_eq : ω ^ x = B * ω ^ r := by
        rw [hx_eq, Ordinal.opow_add, psiN_E 2 1 0]
      rw [hωx_eq, Ordinal.mul_div_cancel _ hBpos.ne']
      exact pow ea hr_lt_a

/-- **`nextRef` floor-join diagonalization at `psiN 2 1 0 * ΩN 1`:**
for every `s ∈ [ΩN 1, ΩN 2)` and floor `p : O`, if `nextRef (psiN 2 1 0 * q) s ≤ f q` for all
`q ∈ [p, ΩN 1)`, then `nextRef (psiN 2 1 0 * ΩN 1) s ≤ floorJoin 2 0 p f`. -/
theorem nextRef_psiN_two_one_zero_mul_omegaN_one_le_floorJoin {p s : O} {f : O → O}
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 → nextRef (psiN 2 1 0 * q) s ≤ f q) :
    nextRef (psiN 2 1 0 * ΩN 1) s ≤ floorJoin 2 0 p f := by
  have hspec := nextRef_spec_all (psiN 2 1 0 * ΩN 1) hs_lt
  refine le_floorJoin ⟨hspec.2.1, fun a ea pa ha_lt z hz hc => ?_⟩
  suffices h : ∃ q, p ≤ q ∧ q < a ∧ z < nextRef (psiN 2 1 0 * q) s by
    obtain ⟨q, hpq, hqa, hzq⟩ := h
    exact ⟨q, hqa, hzq.trans_le (hf q hpq (hqa.trans ha_lt))⟩
  induction hc with
  | @old x hx =>
    exact ⟨p, le_rfl, pa,
      (hx.trans (ha_lt.trans_le hs_ge)).trans (nextRef_spec_all _ hs_lt).1⟩
  | @c c hcmem =>
    simp only [List.mem_singleton] at hcmem
    exact False.elim ((hz.trans hspec.2.1).ne hcmem)
  | @add x y _ _ ihx ihy =>
    obtain ⟨q₁, hp₁, hq₁, hxq⟩ := ihx (le_self_add.trans_lt hz)
    obtain ⟨q₂, hp₂, hq₂, hyq⟩ := ihy (le_add_self.trans_lt hz)
    let q : O := max q₁ q₂
    refine ⟨q, hp₁.trans (le_max_left _ _), max_lt hq₁ hq₂, ?_⟩
    exact plus (nextRef_E_all _ hs_lt)
      (hxq.trans_le (nextRef_mono_left_all hs_lt (mul_le_mul_right (le_max_left _ _) _)))
      (hyq.trans_le (nextRef_mono_left_all hs_lt (mul_le_mul_right (le_max_right _ _) _)))
  | @exp x _ ihx =>
    obtain ⟨q, hpq, hqa, hxq⟩ := ihx ((Ordinal.right_le_opow x one_lt_omega0).trans_lt hz)
    exact ⟨q, hpq, hqa, pow (nextRef_E_all _ hs_lt) hxq⟩
  | @app g v hgf hv _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq] at hz ⊢
    rcases le_or_gt (psiN 2 1 v) s with hle | hgt
    · exact ⟨p, le_rfl, pa, hle.trans_lt (nextRef_spec_all _ hs_lt).1⟩
    · have hv_lt : v < psiN 2 1 0 * ΩN 1 := by
        by_contra hge
        push Not at hge
        exact hz.not_ge (nextRef_le hgt ((psiN_spec 2 1 v).2.2.down hge))
      have hq0 : v / psiN 2 1 0 < a := div_psiN_two_one_zero_lt ea ha_lt hv hv_lt
      let q : O := max p (v / psiN 2 1 0 + 1)
      have hqa : q < a := max_lt pa (plus ea hq0 (big ea))
      have hBpos : (0 : O) < psiN 2 1 0 := ep (psiN_E 2 1 0)
      have hv_lt_q : v < psiN 2 1 0 * q := by
        calc v = psiN 2 1 0 * (v / psiN 2 1 0) + v % psiN 2 1 0 :=
              (Ordinal.div_add_mod v (psiN 2 1 0)).symm
          _ < psiN 2 1 0 * (v / psiN 2 1 0) + psiN 2 1 0 :=
              (isNormal_add_right _).strictMono (Ordinal.mod_lt v hBpos.ne')
          _ = psiN 2 1 0 * (v / psiN 2 1 0 + 1) := by rw [mul_add, mul_one]
          _ ≤ psiN 2 1 0 * q := mul_le_mul_right (le_max_right _ _) _
      have hq_theta : psiN 2 1 0 * q < thetaPsi21 :=
        ((isNormal_mul_right hBpos).strictMono (hqa.trans ha_lt)).trans
          psiN_two_one_zero_mul_omegaN_one_lt_theta
      exact ⟨q, le_max_left _ _, hqa,
        psiN_two_one_lt_nextRef_of_lt hv_lt_q hq_theta hs_ge hs_lt⟩

end NextRefGeneral

/-! ## Section 2: Pure Level-1 `HasRefFamJump` and Higher-Order `RefFamJump` Combinators -/

section RefJumpHierarchy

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

/-- Level-1 family reflection-jump predicate: `F : Fam (Op 1)` uniformly jumps every
`s`-strong family `P` (with `ΩN 1 ≤ s < ΩN 2`) at every floor `p : O` to `nextRef α s`. -/
def HasRefFamJump (α : O) (F : Fam (Op 1)) : Prop :=
  ∀ (p s : O) (P : Fam (Tree (sig 1))),
    ΩN 1 ≤ s → s < ΩN 2 →
    MultiStrongKF 2 0 (by omega) p s P →
    MultiStrongKF 2 0 (by omega) p (nextRef α s) (fun w => ∃ f T, F f ∧ P T ∧ w = f T)

theorem hasRefFamJump_mono_le {α₁ α₂ : O} {F : Fam (Op 1)}
    (h12 : α₁ ≤ α₂) (hF : HasRefFamJump α₂ F) : HasRefFamJump α₁ F := by
  intro p s P hs_ge hs_lt hP
  exact multiStrongKF_weaken (hF p s P hs_ge hs_lt hP) le_rfl (nextRef_mono_left_all hs_lt h12)

theorem hasRefFamJump_project {α : O} {F G : Fam (Op 1)}
    (hF : HasRefFamJump α F) (hdom : ∀ g, G g → ∃ f, F f ∧ OpLe 1 f g) :
    HasRefFamJump α G := by
  intro p s P hs_ge hs_lt hP
  refine multiStrongKF_project (hF p s P hs_ge hs_lt hP) ?_
  rintro x _ _ ⟨g, T, hg, hT, rfl⟩
  obtain ⟨f, hf, hfg⟩ := hdom g hg
  exact ⟨f T, ⟨f, T, hf, hT, rfl⟩, hfg T x⟩

theorem hasRefFamJump_subset {α : O} {F G : Fam (Op 1)}
    (hF : HasRefFamJump α F) (hsub : ∀ g, G g → F g) : HasRefFamJump α G :=
  hasRefFamJump_project hF fun g hg => ⟨g, hsub g hg, opLe_refl_loc 1 g⟩

theorem hasRefFamJump_limit_Iio {q : O} (hlim : Order.IsSuccLimit q)
    {u : O → O} (hu : Order.IsNormal u) (huq : u q < thetaPsi21)
    {F : Fam (Op 1)} (hF : ∀ r < q, HasRefFamJump (u r) F) :
    HasRefFamJump (u q) F := by
  intro p s P hs_ge hs_lt hP
  set Q : Fam (Tree (sig 1)) := fun w => ∃ f T, F f ∧ P T ∧ w = f T
  refine (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
    (nextRef_spec_all (u q) hs_lt).2.1 Q).mpr ?_
  refine (nextRef_limit_iSup hlim hu huq hs_ge hs_lt).trans ?_
  refine Ordinal.iSup_le fun r => ?_
  exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
    (nextRef_spec_all (u r.val) hs_lt).2.1 Q).mp (hF r.val r.2 p s P hs_ge hs_lt hP)

/-- Pure level-1 next-epsilon combinator: `nextEpsOp T = .lim fun n => (seedK 1)^[n] T`. -/
def nextEpsOp (T : Tree (sig 1)) : Tree (sig 1) :=
  .lim fun n => (seedK 1)^[n] T

private theorem bill_self_lt_omegaN_two {x : O} (hx : x < ΩN 2) : O13Gain2.bill x x < ΩN 2 :=
  plus (omegaN_succ_E 1) hx (pow (omegaN_succ_E 1) hx)

/-- `nextEpsOp` unconditionally satisfies `HasRefFamJump 0 (one nextEpsOp)`. -/
theorem hasRefFamJump_nextEpsOp : HasRefFamJump 0 (one nextEpsOp) := by
  intro p s P hs_ge hs_lt hP
  set Q : Fam (Tree (sig 1)) := fun w => ∃ f T, one nextEpsOp f ∧ P T ∧ w = f T
  let g : O → O := fun x => O13Gain2.bill x x
  have hg_lt : ∀ n : ℕ, g^[n] s < ΩN 2 := by
    intro n
    induction n with
    | zero => exact hs_lt
    | succ n ih => rw [Function.iterate_succ_apply']; exact bill_self_lt_omegaN_two ih
  have hg_step : ∀ n : ℕ, g^[n] s < g^[n + 1] s := by
    intro n
    rw [Function.iterate_succ_apply']
    change g^[n] s < g^[n] s + ω ^ (g^[n] s)
    simpa [add_zero] using (isNormal_add_right (g^[n] s)).strictMono (Ordinal.opow_pos (g^[n] s) omega0_pos)
  have hiter : ∀ n : ℕ,
      MultiStrongKF 2 0 (by omega) p (g^[n] s)
        (fun w => ∃ T, P T ∧ w = (seedK 1)^[n] T) := by
    intro n
    induction n with
    | zero =>
      refine multiStrongKF_project hP ?_
      rintro x _ w ⟨T, hT, hw⟩
      rw [hw]
      exact ⟨T, hT, (MTest 2 0 (by omega)).refl x T⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hms := multiStrongKF_algsK_i ih ih
      refine multiStrongKF_project hms ?_
      rintro x _ _ ⟨T, hT, rfl⟩
      exact ⟨seedK 1 ((seedK 1)^[n] T),
        ⟨(seedK 1)^[n] T, ⟨T, hT, rfl⟩, (seedK 1)^[n] T, ⟨T, hT, rfl⟩, rfl⟩,
        by rw [Function.iterate_succ_apply']; exact (MTest 2 0 (by omega)).refl x _⟩
  set b : O := ⨆ n : ℕ, g^[n + 1] s
  have hsb : s < b := (hg_step 0).trans_le (Ordinal.le_iSup (fun n => g^[n + 1] s) 0)
  have hblim : Order.IsSuccLimit b := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt hsb), fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hn ((hg_step (n + 1)).trans_le (Ordinal.le_iSup (fun k => g^[k + 1] s) (n + 1)))
  have hbE : E b := by
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
      have h1 : ω ^ x ≤ g^[n + 2] s := by
        rw [Function.iterate_succ_apply']
        change ω ^ x ≤ g^[n + 1] s + ω ^ (g^[n + 1] s)
        exact (Ordinal.opow_le_opow_right omega0_pos hn.le).trans le_add_self
      exact h1.trans (Ordinal.le_iSup (fun k => g^[k + 1] s) (n + 1))
    · exact Ordinal.right_le_opow _ one_lt_omega0
  have href0 : GenReflect [baseN 2] (fsN 2 1) b 0 := by
    rw [GenReflect]
    exact ⟨hbE, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
  have hle_b : nextRef 0 s ≤ b := nextRef_le hsb href0
  have hb_le_Q : b ≤ strAtF 2 0 (by omega) p Q := by
    refine Ordinal.iSup_le fun n => ?_
    have hms : MultiStrongKF 2 0 (by omega) p (g^[n + 1] s) Q := by
      refine multiStrongKF_project (hiter (n + 1)) ?_
      rintro x _ _ ⟨_, T, rfl, hT, rfl⟩
      exact ⟨(seedK 1)^[n + 1] T, ⟨T, hT, rfl⟩, stageRel_lim_branch x (fun k => (seedK 1)^[k] T) n⟩
    exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) (hg_lt (n + 1)) Q).mp hms
  exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
    (nextRef_spec_all 0 hs_lt).2.1 Q).mpr (hle_b.trans hb_le_Q)

/-- Pure level-1 `ω`-iteration combinator: `iterOmega F T = .lim fun n => F^[n] T`. -/
def iterOmega (F : Op 1) : Op 1 :=
  fun T => .lim fun n => F^[n] T

private def iterFamOp (F : Fam (Op 1)) (P : Fam (Tree (sig 1))) : ℕ → Fam (Tree (sig 1))
  | 0 => P
  | n + 1 => fun w => ∃ f u, F f ∧ iterFamOp F P n u ∧ w = f u

/-- `iterOmega` unconditionally lifts `HasRefFamJump α F` to `HasRefFamJump (α + 1)` on
`{iterOmega f | f ∈ F}` for EVERY `α : O`. -/
theorem hasRefFamJump_iterOmega {α : O} {F : Fam (Op 1)} (hF : HasRefFamJump α F) :
    HasRefFamJump (α + 1) (fun g => ∃ f, F f ∧ g = iterOmega f) := by
  intro p s P hs_ge hs_lt hP
  set Q : Fam (Tree (sig 1)) :=
    fun w => ∃ g T, (∃ f, F f ∧ g = iterOmega f) ∧ P T ∧ w = g T
  have hiter_lt : ∀ n : ℕ, (nextRef α)^[n] s < ΩN 2 := by
    intro n
    induction n with
    | zero => exact hs_lt
    | succ n ih => rw [Function.iterate_succ_apply']; exact (nextRef_spec_all α ih).2.1
  have hiter_ge : ∀ n : ℕ, ΩN 1 ≤ (nextRef α)^[n] s := by
    intro n
    induction n with
    | zero => exact hs_ge
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (nextRef_spec_all α (hiter_lt n)).1.le
  have hiter_step : ∀ n : ℕ, (nextRef α)^[n] s < (nextRef α)^[n + 1] s := by
    intro n
    rw [Function.iterate_succ_apply']
    exact (nextRef_spec_all α (hiter_lt n)).1
  have hPn : ∀ n : ℕ, MultiStrongKF 2 0 (by omega) p ((nextRef α)^[n] s) (iterFamOp F P n) := by
    intro n
    induction n with
    | zero => exact hP
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hF p ((nextRef α)^[n] s) (iterFamOp F P n) (hiter_ge n) (hiter_lt n) ih
  have hmem_Pn : ∀ (n : ℕ) {f : Op 1} {T : Tree (sig 1)},
      F f → P T → iterFamOp F P n (f^[n] T) := by
    intro n f T hf hT
    induction n with
    | zero => exact hT
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨f, f^[n] T, hf, ih, rfl⟩
  set b : O := ⨆ n : ℕ, (nextRef α)^[n + 1] s
  have hsb : s < b := (hiter_step 0).trans_le (Ordinal.le_iSup (fun n => (nextRef α)^[n + 1] s) 0)
  have hblim : Order.IsSuccLimit b := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt hsb), fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hn ((hiter_step (n + 1)).trans_le
      (Ordinal.le_iSup (fun k => (nextRef α)^[k + 1] s) (n + 1)))
  have hbE : E b := by
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
      have hEn : E ((nextRef α)^[n + 1] s) := by
        rw [Function.iterate_succ_apply']; exact nextRef_E_all α (hiter_lt n)
      exact (pow hEn hn).le.trans (Ordinal.le_iSup (fun k => (nextRef α)^[k + 1] s) n)
    · exact Ordinal.right_le_opow _ one_lt_omega0
  have href : GenReflect [baseN 2] (fsN 2 1) b (α + 1) := by
    rw [GenReflect]
    refine ⟨hbE, fun u hu _ x hx => ?_⟩
    have huα : u ≤ α := Order.le_of_lt_add_one hu
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
    have hcb : (nextRef α)^[n + 1] s < b :=
      (hiter_step (n + 1)).trans_le (Ordinal.le_iSup (fun k => (nextRef α)^[k + 1] s) (n + 1))
    have hrefn : GenReflect [baseN 2] (fsN 2 1) ((nextRef α)^[n + 1] s) α := by
      rw [Function.iterate_succ_apply']; exact (nextRef_spec_all α (hiter_lt n)).2.2
    exact ⟨(nextRef α)^[n + 1] s, hn, hcb, hrefn.down huα⟩
  have hle_b : nextRef (α + 1) s ≤ b := nextRef_le hsb href
  have hb_le_Q : b ≤ strAtF 2 0 (by omega) p Q := by
    refine Ordinal.iSup_le fun n => ?_
    have hms : MultiStrongKF 2 0 (by omega) p ((nextRef α)^[n + 1] s) Q := by
      refine multiStrongKF_project (hPn (n + 1)) ?_
      rintro x _ _ ⟨_, T, ⟨f, hf, rfl⟩, hT, rfl⟩
      exact ⟨f^[n + 1] T, hmem_Pn (n + 1) hf hT,
        stageRel_lim_branch x (fun k => f^[k] T) n⟩
    exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) (hiter_lt (n + 1)) Q).mp hms
  exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
    (nextRef_spec_all (α + 1) hs_lt).2.1 Q).mpr (hle_b.trans hb_le_Q)

/-- Higher-order reflection-argument family-jump predicate on `Op (k + 2)`:
- `k = 0`: `H : Fam (Op 2)` shifts any `HasRefFamJump α F` (with `α + γ < thetaPsi21`)
  to `HasRefFamJump (α + γ)` on `{h f | h ∈ H, f ∈ F}`.
- `k + 1`: `H : Fam (Op (k + 3))` maps any `RefFamJump k (ΩN 1 ^ β) F` (`β < psiN 2 1 0`)
  to `RefFamJump k (ΩN 1 ^ (β + γ))` on `{h f | h ∈ H, f ∈ F}`. -/
def RefFamJump : (k : ℕ) → O → Fam (Op (k + 2)) → Prop
  | 0, γ, H =>
      ∀ (α : O), α + γ < thetaPsi21 →
        ∀ F : Fam (Op 1), HasRefFamJump α F →
          HasRefFamJump (α + γ) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)
  | k + 1, γ, H =>
      ∀ β < psiN 2 1 0, ∀ F : Fam (Op (k + 2)),
        RefFamJump k (ΩN 1 ^ β) F →
        RefFamJump k (ΩN 1 ^ (β + γ)) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)

private theorem refFamJump_project :
    ∀ {k : ℕ} {γ : O} {F G : Fam (Op (k + 2))},
      RefFamJump k γ F →
      (∀ g, G g → ∃ f, F f ∧ OpLe (k + 2) f g) →
      RefFamJump k γ G
  | 0, γ, F, G, hF, hdom => by
      intro α hα A hA
      refine hasRefFamJump_project (hF α hα A hA) ?_
      rintro _ ⟨g, a, hg, ha, rfl⟩
      obtain ⟨f, hf, hfg⟩ := hdom g hg
      exact ⟨f a, ⟨f, a, hf, ha, rfl⟩, hfg a⟩
  | k + 1, γ, F, G, hF, hdom => by
      intro β hβ A hA
      refine refFamJump_project (hF β hβ A hA) ?_
      rintro _ ⟨g, a, hg, ha, rfl⟩
      obtain ⟨f, hf, hfg⟩ := hdom g hg
      exact ⟨f a, ⟨f, a, hf, ha, rfl⟩, hfg a⟩

private theorem refFamJump_subset {k : ℕ} {γ : O} {F G : Fam (Op (k + 2))}
    (hF : RefFamJump k γ F) (hsub : ∀ g, G g → F g) : RefFamJump k γ G :=
  refFamJump_project hF fun g hg => ⟨g, hsub g hg, opLe_refl_loc (k + 2) g⟩

private theorem refFamJump_limit_Iio :
    ∀ (k : ℕ) {q : O}, Order.IsSuccLimit q →
      ∀ {u : O → O}, Order.IsNormal u →
      ∀ {F : Fam (Op (k + 2))},
      u q < psiN 2 1 0 →
      (∀ r < q, RefFamJump k (u r) F) →
      RefFamJump k (u q) F
  | 0, q, hlim, u, hu_norm, F, _, hF => by
      intro α hα A hA
      have hnorm : Order.IsNormal (fun r => α + u r) :=
        (isNormal_add_right α).comp hu_norm
      refine hasRefFamJump_limit_Iio hlim hnorm hα fun r hr => ?_
      have hαr : α + u r < thetaPsi21 :=
        ((isNormal_add_right α).strictMono (hu_norm.strictMono hr)).trans hα
      exact hF r hr α hαr A hA
  | k + 1, q, hlim, u, hu_norm, H, huq, hH => by
      intro β hβ F hF
      have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (β + u r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp hu_norm
      have hlt : ΩN 1 ^ (β + u q) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hβ huq)
      exact refFamJump_limit_Iio k hlim hnorm hlt fun r hr => hH r hr β hβ F hF

/-- **Uniform higher-order nested `ΩN 1`-power diagonalization for `RefFamJump`:**
by induction on `k`, any `V : Fam (Tree (sig 0) → Op (k + 2))` whose `q`-branches satisfy
`RefFamJump k (nestPow bs (ΩN 1 ^ δ * q))` lifts to `RefFamJump k (nestPow bs (ΩN 1 ^ (δ + 1)))`
on `askOpFam (k + 1) V`. -/
theorem refFamJump_askOp_nest :
    ∀ (k : ℕ) (bs : List O) {δ : O} (V : Fam (Tree (sig 0) → Op (k + 2))),
      nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 →
      (∀ q < ΩN 1, RefFamJump k (nestPow bs (ΩN 1 ^ δ * q)) (branchOpFam (k + 1) V q)) →
      RefFamJump k (nestPow bs (ΩN 1 ^ (δ + 1))) (askOpFam (k + 1) V)
  | 0, bs, δ, V, hM_lt, hV => by
      intro α hαM F hF p s P hs_ge hs_lt hP
      let G : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
        fun g => ∃ u f T, V u ∧ F f ∧ P T ∧
          g = fun w => u (cast (newSlot_get (sig 0)) w) f T
      have hle : nextRef (α + nestPow bs (ΩN 1 ^ (δ + 1))) s ≤
          floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam G q)) := by
        refine nextRef_add_nestPow_le_floorJoin bs hM_lt hαM hs_ge hs_lt fun q hpq hq => ?_
        have hq_lt : ΩN 1 ^ δ * q < ΩN 1 ^ (δ + 1) := by
          rw [Ordinal.opow_add, Ordinal.opow_one]
          exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono hq
        have hαq : α + nestPow bs (ΩN 1 ^ δ * q) < thetaPsi21 :=
          ((isNormal_add_right α).strictMono (nestPow_strictMono_loc bs hq_lt)).trans hαM
        have hPq : MultiStrongKF 2 0 (by omega) q s P := multiStrongKF_weaken hP hpq le_rfl
        have hbrV := hV q hq α hαq F hF q s P hs_ge hs_lt hPq
        have hbrG : MultiStrongKF 2 0 (by omega) q
            (nextRef (α + nestPow bs (ΩN 1 ^ δ * q)) s) (branchFam G q) := by
          refine multiStrongKF_project hbrV ?_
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
          (nextRef (α + nestPow bs (ΩN 1 ^ (δ + 1))) s) (askFam G) :=
        multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p G)
          le_rfl hle
      refine multiStrongKF_project hask ?_
      rintro x _ _ ⟨_, T, ⟨h, f, ⟨u, hu, rfl⟩, hf, rfl⟩, hT, rfl⟩
      exact ⟨askOp 2 u f T, ⟨_, ⟨u, f, T, hu, hf, hT, rfl⟩, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩
  | k + 1, bs, δ, V, hM_lt, hV => by
      intro β hβ F hF
      let V' : Fam (Tree (sig 0) → Op (k + 2)) :=
        fun u' => ∃ u f, V u ∧ F f ∧ u' = fun w => u w f
      have hM'_lt : nestPow (β :: bs) (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
          (plus psiN_two_one_zero_E hβ hM_lt)
      have hIH : RefFamJump k (nestPow (β :: bs) (ΩN 1 ^ (δ + 1))) (askOpFam (k + 1) V') := by
        refine refFamJump_askOp_nest k (β :: bs) V' hM'_lt fun q hq => ?_
        have hbr := hV q hq β hβ F hF
        refine refFamJump_subset hbr ?_
        rintro _ ⟨u', x, ⟨u, f, hu, hf, rfl⟩, hx, rfl⟩
        exact ⟨u x, f, ⟨u, x, hu, hx, rfl⟩, hf, rfl⟩
      refine refFamJump_subset hIH ?_
      rintro _ ⟨h, f, ⟨u, hu, rfl⟩, hf, rfl⟩
      exact ⟨fun w => u w f, ⟨u, f, hu, hf, rfl⟩, rfl⟩

/-- Transfinite level-0 iteration on `Op 1`: if `RefFamJump 0 γ H` and `HasRefFamJump α F`,
then for every `q < ΩN 1` with `α + γ * q < thetaPsi21`,
`HasRefFamJump (α + γ * q) (IterGeN 0 H F q)`. -/
theorem hasRefFamJump_iterGeN_zero {γ : O} {H : Fam (Op 2)} (hH : RefFamJump 0 γ H)
    {α : O} {F : Fam (Op 1)} (hF : HasRefFamJump α F) :
    ∀ q < ΩN 1, α + γ * q < thetaPsi21 →
      HasRefFamJump (α + γ * q) (IterGeN 0 H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _ _
    rw [mul_zero, add_zero]
    refine hasRefFamJump_project hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN_loc 0 h base hy⟩
  | add_one q ih =>
    intro hq1 hαq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hαq : α + γ * q < thetaPsi21 :=
      (add_le_add le_rfl (mul_le_mul_right (lt_add_one q).le γ)).trans_lt hαq1
    have hαq_plus : α + γ * q + γ < thetaPsi21 := by
      rwa [add_assoc, show γ * q + γ = γ * (q + 1) by rw [mul_add, mul_one]]
    have hstep := hH (α + γ * q) hαq_plus (IterGeN 0 H F q) (ih hq hαq)
    rw [mul_add, mul_one, ← add_assoc]
    refine hasRefFamJump_project hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom_loc 0 hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq hαq
    rcases eq_or_ne γ 0 with rfl | hγ0
    · rw [zero_mul, add_zero]
      refine hasRefFamJump_project hF ?_
      rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
      exact ⟨base, hbase, opLe_base_iterOpN_loc 0 h base hy⟩
    · have hnorm : Order.IsNormal (fun r => α + γ * r) :=
        (isNormal_add_right α).comp (isNormal_mul_right (pos_iff_ne_zero.mpr hγ0))
      refine hasRefFamJump_limit_Iio hlim hnorm hαq fun r hr => ?_
      have hαr : α + γ * r < thetaPsi21 := (hnorm.strictMono hr).trans hαq
      exact hasRefFamJump_subset (ih r hr (hr.trans hq) hαr)
        fun g ⟨h, base, y, hh, hbase, hy, hqy, hg⟩ =>
          ⟨h, base, y, hh, hbase, hy, hr.le.trans hqy, hg⟩

/-- Transfinite higher-order iteration for `RefFamJump`: for every `k : ℕ`, if
`RefFamJump (k + 1) γ H` (`γ < psiN 2 1 0`) and `RefFamJump k (ΩN 1 ^ β) F` (`β < psiN 2 1 0`),
then for every `q < ΩN 1`, `RefFamJump k (ΩN 1 ^ (β + γ * q)) (IterGeN (k + 1) H F q)`. -/
theorem refFamJump_iterGeN (k : ℕ) {γ : O} {H : Fam (Op (k + 3))}
    (hγ : γ < psiN 2 1 0) (hH : RefFamJump (k + 1) γ H)
    {β : O} (hβ : β < psiN 2 1 0) {F : Fam (Op (k + 2))}
    (hF : RefFamJump k (ΩN 1 ^ β) F) :
    ∀ q < ΩN 1, RefFamJump k (ΩN 1 ^ (β + γ * q)) (IterGeN (k + 1) H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine refFamJump_project hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN_loc (k + 1) h base hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hq_lt : q < psiN 2 1 0 := hq.trans omegaN_one_lt_psiN_two_one_zero
    have hβq_lt : β + γ * q < psiN 2 1 0 := by
      have h1 : γ ≤ ω ^ γ := Ordinal.right_le_opow γ one_lt_omega0
      have h2 : q ≤ ω ^ q := Ordinal.right_le_opow q one_lt_omega0
      have hγq : γ * q < psiN 2 1 0 :=
        calc γ * q ≤ ω ^ γ * ω ^ q := mul_le_mul' h1 h2
          _ = ω ^ (γ + q) := (Ordinal.opow_add ..).symm
          _ < psiN 2 1 0 := pow psiN_two_one_zero_E (plus psiN_two_one_zero_E hγ hq_lt)
      exact plus psiN_two_one_zero_E hβ hγq
    have hstep := hH (β + γ * q) hβq_lt (IterGeN (k + 1) H F q) (ih hq)
    rw [mul_add, mul_one, ← add_assoc]
    refine refFamJump_project hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom_loc (k + 1) hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    rcases eq_or_ne γ 0 with rfl | hγ0
    · rw [zero_mul, add_zero]
      refine refFamJump_project hF ?_
      rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
      exact ⟨base, hbase, opLe_base_iterOpN_loc (k + 1) h base hy⟩
    · have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (β + γ * r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp
          (isNormal_mul_right (pos_iff_ne_zero.mpr hγ0))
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
      refine refFamJump_limit_Iio k hlim hnorm hlt fun r hr => ?_
      exact refFamJump_subset (ih r hr (hr.trans hq))
        fun g ⟨h, base, y, hh, hbase, hy, hqy, hg⟩ =>
          ⟨h, base, y, hh, hbase, hy, hr.le.trans hqy, hg⟩

theorem refFamJump_iterOmega : RefFamJump 0 1 (one iterOmega) := by
  intro α _ F hF
  refine hasRefFamJump_subset (hasRefFamJump_iterOmega hF) ?_
  rintro _ ⟨h, f, rfl, hf, rfl⟩
  exact ⟨f, hf, rfl⟩

/-- **`diagOpN 0` lifts `RefFamJump 0 (ΩN 1 ^ β)` to `RefFamJump 0 (ΩN 1 ^ (β + 1))`:**
directly reuses `ConeDownSTowerPsi21Zero.diagOpN 0` with zero new combinator code. -/
theorem refFamJump_diagOpN_zero : RefFamJump 1 1 (one (diagOpN 0)) := by
  intro β hβ H hH
  have hβ1_lt : ΩN 1 ^ (β + 1) < psiN 2 1 0 :=
    omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero
      (plus psiN_two_one_zero_E hβ (big psiN_two_one_zero_E))
  let V : Fam (Tree (sig 0) → Op 2) :=
    fun u => ∃ h, H h ∧ u = fun w base => iterOpN 0 h base (askFreeRep (evalM 0 w))
  have hask : RefFamJump 0 (nestPow [] (ΩN 1 ^ (β + 1))) (askOpFam 1 V) := by
    refine refFamJump_askOp_nest 0 [] V hβ1_lt fun q hq => ?_
    intro α hαq F hF
    have hiter := hasRefFamJump_iterGeN_zero hH hF q hq hαq
    refine hasRefFamJump_subset hiter ?_
    rintro _ ⟨_, f, ⟨u, w, ⟨h, hh, rfl⟩, hw, rfl⟩, hf, rfl⟩
    have hw_lt : evalM 0 w < ΩN 1 := evalM_lt_omegaN_succ 0 w
    have hspec := askFreeRep_spec hw_lt
    exact ⟨h, f, askFreeRep (evalM 0 w), hh, hf, hspec.1, by rw [hspec.2]; exact hw, rfl⟩
  refine refFamJump_subset hask ?_
  rintro _ ⟨_, h, rfl, hh, rfl⟩
  exact ⟨fun w base => iterOpN 0 h base (askFreeRep (evalM 0 w)), ⟨h, hh, rfl⟩, rfl⟩

/-- **`diagOpN (k + 1)` lifts `RefFamJump (k + 1) (ΩN 1 ^ δ)` to `RefFamJump (k + 1) (ΩN 1 ^ (δ + 1))`:**
directly reuses `ConeDownSTowerPsi21Zero.diagOpN (k + 1)` for all `k : ℕ`. -/
theorem refFamJump_diagOpN_succ (k : ℕ) : RefFamJump (k + 2) 1 (one (diagOpN (k + 1))) := by
  intro δ hδ H hH β hβ F hF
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
  have hask : RefFamJump k (nestPow [β] (ΩN 1 ^ (δ + 1))) (askOpFam (k + 1) V) := by
    refine refFamJump_askOp_nest k [β] V hM_lt fun q hq => ?_
    have hiter := refFamJump_iterGeN k hδ_pow_lt hH hβ hF q hq
    refine refFamJump_subset hiter ?_
    rintro _ ⟨u, x, ⟨h, f, hh, hf, rfl⟩, hx, rfl⟩
    have hx_lt : evalM 0 x < ΩN 1 := evalM_lt_omegaN_succ 0 x
    have hspec := askFreeRep_spec hx_lt
    exact ⟨h, f, askFreeRep (evalM 0 x), hh, hf, hspec.1, by rw [hspec.2]; exact hx, rfl⟩
  refine refFamJump_subset hask ?_
  rintro _ ⟨g, f, ⟨_, h, rfl, hh, rfl⟩, hf, rfl⟩
  exact ⟨fun w => iterOpN (k + 1) h f (askFreeRep (evalM 0 w)), ⟨h, f, hh, hf, rfl⟩, rfl⟩

/-- Canonical base operator at order `k` in the reflection hierarchy:
`refBaseOp 0 = iterOmega`, `refBaseOp (k + 1) = diagOpN k`. -/
noncomputable def refBaseOp : (k : ℕ) → Op (k + 2)
  | 0 => iterOmega
  | k + 1 => diagOpN k

theorem refFamJump_refBaseOp : ∀ k : ℕ, RefFamJump k 1 (one (refBaseOp k))
  | 0 => refFamJump_iterOmega
  | 1 => refFamJump_diagOpN_zero
  | k + 2 => refFamJump_diagOpN_succ k

/-- Apply a `(k + 1)`-th order reflection operator `H : Op (k + 2)` down `refBaseOp`. -/
noncomputable def refApplyChain : (k : ℕ) → Op (k + 2) → Op 2
  | 0, f => f
  | k + 1, H => refApplyChain k (H (refBaseOp k))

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

theorem refFamJump_refApplyChain :
    ∀ (k : ℕ) {γ : O} {H : Op (k + 2)},
      γ < psiN 2 1 0 →
      RefFamJump k γ (one H) →
      RefFamJump 0 (iterΩPow k γ) (one (refApplyChain k H))
  | 0, _, _, _, hH => hH
  | k + 1, γ, H, hγ, hH => by
      have h0 : (0 : O) < psiN 2 1 0 := ep psiN_two_one_zero_E
      have hbase : RefFamJump k (ΩN 1 ^ (0 : O)) (one (refBaseOp k)) := by
        simpa [Ordinal.opow_zero] using refFamJump_refBaseOp k
      have happ := hH 0 h0 (one (refBaseOp k)) hbase
      rw [zero_add] at happ
      have happ1 : RefFamJump k (ΩN 1 ^ γ) (one (H (refBaseOp k))) :=
        refFamJump_subset happ fun g hg => ⟨H, refBaseOp k, rfl, rfl, hg⟩
      have hpow_lt : ΩN 1 ^ γ < psiN 2 1 0 :=
        omegaN_one_opow_lt_of_E_gt psiN_two_one_zero_E omegaN_one_lt_psiN_two_one_zero hγ
      exact refFamJump_refApplyChain k hpow_lt happ1

/-- Pure level-1 reflection-argument tower-step operator `refAddTowerStep k : Op 2`:
shifts any `HasRefFamJump α F` (with `α + towerΩ k < thetaPsi21`) to `HasRefFamJump (α + towerΩ k)`. -/
noncomputable def refAddTowerStep (k : ℕ) : Op 2 :=
  refApplyChain (k + 1) (refBaseOp (k + 1))

theorem refFamJump_refAddTowerStep (k : ℕ) :
    RefFamJump 0 (towerΩ k) (one (refAddTowerStep k)) := by
  have h := refFamJump_refApplyChain (k + 1) (big psiN_two_one_zero_E)
    (refFamJump_refBaseOp (k + 1))
  rwa [iterΩPow_one_eq_towerΩ_loc k] at h

/-- Pure level-1 reflection-argument `+ psiN 2 1 0` operator `refAddPsi21Zero : Op 2`:
`refAddPsi21Zero f T = .lim fun k => refAddTowerStep k f T`. -/
noncomputable def refAddPsi21Zero : Op 2 :=
  fun f T => .lim fun k => refAddTowerStep k f T

theorem refFamJump_refAddPsi21Zero :
    RefFamJump 0 (psiN 2 1 0) (one refAddPsi21Zero) := by
  intro α hα F hF p s P hs_ge hs_lt hP
  set Q : Fam (Tree (sig 1)) :=
    fun w => ∃ g T, (∃ h f, one refAddPsi21Zero h ∧ F f ∧ g = h f) ∧ P T ∧ w = g T
  have hQ_ge : ∀ k : ℕ, nextRef (α + towerΩ k) s ≤ strAtF 2 0 (by omega) p Q := by
    intro k
    have hk_lt : α + towerΩ (k + 1) < thetaPsi21 :=
      ((isNormal_add_right α).strictMono (towerΩ_lt_psiN_two_one_zero (k + 1))).trans hα
    have hstep := refFamJump_refAddTowerStep (k + 1) α hk_lt F hF p s P hs_ge hs_lt hP
    have hms : MultiStrongKF 2 0 (by omega) p (nextRef (α + towerΩ (k + 1)) s) Q := by
      refine multiStrongKF_project hstep ?_
      rintro x _ _ ⟨_, T, ⟨_, f, rfl, hf, rfl⟩, hT, rfl⟩
      exact ⟨refAddTowerStep (k + 1) f T,
        ⟨refAddTowerStep (k + 1) f, T, ⟨refAddTowerStep (k + 1), f, rfl, hf, rfl⟩, hT, rfl⟩,
        stageRel_lim_branch x (fun j => refAddTowerStep j f T) k⟩
    have hle1 : nextRef (α + towerΩ (k + 1)) s ≤ strAtF 2 0 (by omega) p Q :=
      (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
        (nextRef_spec_all _ hs_lt).2.1 Q).mp hms
    exact (nextRef_mono_left_all hs_lt
      (add_le_add le_rfl (towerΩ_strictMono (Nat.lt_succ_self k)).le)).trans hle1
  -- `b := ⨆ k, nextRef (α + towerΩ k) s` reflects `α + psiN 2 1 0`
  set b : O := ⨆ k : ℕ, nextRef (α + towerΩ k) s
  have hstrict : StrictMono (fun k : ℕ => nextRef (α + towerΩ k) s) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hk1 : α + towerΩ (k + 1) < thetaPsi21 :=
      ((isNormal_add_right α).strictMono (towerΩ_lt_psiN_two_one_zero (k + 1))).trans hα
    exact nextRef_strictMono_left_of_lt_theta
      ((isNormal_add_right α).strictMono (towerΩ_strictMono (Nat.lt_succ_self k)))
      hk1 hs_ge hs_lt
  have hsb : s < b :=
    (nextRef_spec_all (α + towerΩ 0) hs_lt).1.trans_le
      (Ordinal.le_iSup (fun k => nextRef (α + towerΩ k) s) 0)
  have hblim : Order.IsSuccLimit b := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt hsb), fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hk ((hstrict (Nat.lt_succ_self k)).trans_le
      (Ordinal.le_iSup (fun j => nextRef (α + towerΩ j) s) (k + 1)))
  have hbE : E b := by
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx
      exact (pow (nextRef_E_all (α + towerΩ k) hs_lt) hk).le.trans
        (Ordinal.le_iSup (fun j => nextRef (α + towerΩ j) s) k)
    · exact Ordinal.right_le_opow _ one_lt_omega0
  have href : GenReflect [baseN 2] (fsN 2 1) b (α + psiN 2 1 0) := by
    rw [GenReflect]
    refine ⟨hbE, fun u hu _ x hx => ?_⟩
    have hu_sup : u < ⨆ k : ℕ, (α + towerΩ k) := by
      rwa [← Order.IsNormal.map_iSup (isNormal_add_right α) Ordinal.bddAbove_of_small,
        iSup_towerΩ_eq_psiN_two_one_zero]
    obtain ⟨k₁, hk₁⟩ := Ordinal.lt_iSup_iff.mp hu_sup
    obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.mp hx
    let k : ℕ := max k₁ k₂ + 1
    have hxc : x < nextRef (α + towerΩ k) s :=
      hk₂.trans (hstrict ((le_max_right k₁ k₂).trans_lt (Nat.lt_succ_self _)))
    have hcb : nextRef (α + towerΩ k) s < b :=
      (hstrict (Nat.lt_succ_self k)).trans_le
        (Ordinal.le_iSup (fun j => nextRef (α + towerΩ j) s) (k + 1))
    have huk : u ≤ α + towerΩ k :=
      (hk₁.trans_le (add_le_add le_rfl
        (towerΩ_strictMono.monotone ((le_max_left k₁ k₂).trans (Nat.le_succ _))))).le
    exact ⟨nextRef (α + towerΩ k) s, hxc, hcb,
      (nextRef_spec_all (α + towerΩ k) hs_lt).2.2.down huk⟩
  have hle_b : nextRef (α + psiN 2 1 0) s ≤ b := nextRef_le hsb href
  exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
    (nextRef_spec_all _ hs_lt).2.1 Q).mpr (hle_b.trans (Ordinal.iSup_le hQ_ge))

end RefJumpHierarchy

/-! ## Section 3: Unconditional `sValAt p` Lower Bounds Through `psiN 2 1 (psiN 2 1 0 * ΩN 1)` -/

section ConcreteSValAtBounds

/-- Helper: any `F : Op 1` with `HasRefFamJump α (one F)` yields `psiN 2 1 α ≤ sValAt p (F .z)`
at every floor `p : O`. -/
theorem psiN_two_one_le_sValAt_of_hasRefFamJump {α : O} {F : Op 1}
    (hF : HasRefFamJump α (one F)) (p : O) :
    psiN 2 1 α ≤ sValAt p (F .z) := by
  have hP0 : MultiStrongKF 2 0 (by omega) p (ΩN 1) (one .z) :=
    multiStrongKF_omegaN_all (N := 2) (k := 0) (by omega) p (one .z)
  have hstep := hF p (ΩN 1) (one .z) le_rfl (omegaN_strictMono (Nat.lt_succ_self 1)) hP0
  rw [nextRef_eq_psiN_all α] at hstep
  have h1 : MultiStrongKF 2 0 (by omega) p (psiN 2 1 α) (one (F .z)) := by
    refine multiStrongKF_project hstep ?_
    rintro x _ _ rfl
    exact ⟨F .z, ⟨F, .z, rfl, rfl, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩
  exact (multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) (psiN_spec 2 1 α).2.1 _).mp h1

/-- Explicit pure level-1 tree witnessing `psiN 2 1 (psiN 2 1 0) ≤ sValAt p refPsi21ZeroTree`. -/
noncomputable def refPsi21ZeroTree : Tree (sig 1) :=
  refAddPsi21Zero nextEpsOp .z

/-- **Unconditional `psiN 2 1 (psiN 2 1 0) ≤ sValAt p refPsi21ZeroTree` at every floor `p : O`.** -/
theorem psiN_two_one_psiN_two_one_zero_le_sValAt (p : O) :
    psiN 2 1 (psiN 2 1 0) ≤ sValAt p refPsi21ZeroTree := by
  have h0 : (0 : O) + psiN 2 1 0 < thetaPsi21 := by
    rw [zero_add]; exact psiN_two_one_zero_lt_theta
  have hjump := refFamJump_refAddPsi21Zero 0 h0 (one nextEpsOp) hasRefFamJump_nextEpsOp
  rw [zero_add] at hjump
  have hjump1 : HasRefFamJump (psiN 2 1 0) (one (refAddPsi21Zero nextEpsOp)) :=
    hasRefFamJump_subset hjump fun g hg => ⟨refAddPsi21Zero, nextEpsOp, rfl, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Explicit pure level-1 tree witnessing `psiN 2 1 (psiN 2 1 0 + β) ≤ sValAt p (refAddBetaTree β)`
for every `β < ΩN 1`. -/
noncomputable def refAddBetaTree (β : O) : Tree (sig 1) :=
  iterOpN 0 iterOmega (refAddPsi21Zero nextEpsOp) (askFreeRep β) .z

/-- **Unconditional `psiN 2 1 (psiN 2 1 0 + β) ≤ sValAt p (refAddBetaTree β)`
for every `β < ΩN 1` and every floor `p : O`.** -/
theorem psiN_two_one_psiN_two_one_zero_add_beta_le_sValAt {β : O} (hβ : β < ΩN 1) (p : O) :
    psiN 2 1 (psiN 2 1 0 + β) ≤ sValAt p (refAddBetaTree β) := by
  have h0 : (0 : O) + psiN 2 1 0 < thetaPsi21 := by
    rw [zero_add]; exact psiN_two_one_zero_lt_theta
  have hbase : HasRefFamJump (psiN 2 1 0) (one (refAddPsi21Zero nextEpsOp)) := by
    have h := refFamJump_refAddPsi21Zero 0 h0 (one nextEpsOp) hasRefFamJump_nextEpsOp
    rw [zero_add] at h
    exact hasRefFamJump_subset h fun g hg => ⟨refAddPsi21Zero, nextEpsOp, rfl, rfl, hg⟩
  have hbound : psiN 2 1 0 + 1 * β < thetaPsi21 := by
    rw [one_mul]
    have h1 : psiN 2 1 0 + β < psiN 2 1 0 + psiN 2 1 0 :=
      (isNormal_add_right _).strictMono (hβ.trans omegaN_one_lt_psiN_two_one_zero)
    have h2 : psiN 2 1 0 + psiN 2 1 0 ≤ psiN 2 1 0 * ΩN 1 := by
      have h2le : (1 : O) + 1 ≤ ΩN 1 := Order.add_one_le_of_lt (big (omegaN_succ_E 0))
      calc psiN 2 1 0 + psiN 2 1 0 = psiN 2 1 0 * ((1 : O) + 1) := by rw [mul_add, mul_one]
        _ ≤ psiN 2 1 0 * ΩN 1 := mul_le_mul_right h2le _
    exact (h1.trans_le h2).trans psiN_two_one_zero_mul_omegaN_one_lt_theta
  have hiter := hasRefFamJump_iterGeN_zero refFamJump_iterOmega hbase β hβ hbound
  rw [one_mul] at hiter
  have hspec := askFreeRep_spec hβ
  have hjump1 : HasRefFamJump (psiN 2 1 0 + β)
      (one (iterOpN 0 iterOmega (refAddPsi21Zero nextEpsOp) (askFreeRep β))) :=
    hasRefFamJump_subset hiter fun g hg =>
      ⟨iterOmega, refAddPsi21Zero nextEpsOp, askFreeRep β, rfl, rfl, hspec.1, hspec.2.ge, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Explicit pure level-1 tree witnessing `psiN 2 1 (psiN 2 1 0 + towerΩ k) ≤ sValAt p (refAddTowerTree k)`. -/
noncomputable def refAddTowerTree (k : ℕ) : Tree (sig 1) :=
  refAddTowerStep k (refAddPsi21Zero nextEpsOp) .z

/-- **Unconditional `psiN 2 1 (psiN 2 1 0 + towerΩ k) ≤ sValAt p (refAddTowerTree k)`
for every `k : ℕ` and every floor `p : O`.** -/
theorem psiN_two_one_psiN_two_one_zero_add_towerΩ_le_sValAt (k : ℕ) (p : O) :
    psiN 2 1 (psiN 2 1 0 + towerΩ k) ≤ sValAt p (refAddTowerTree k) := by
  have h0 : (0 : O) + psiN 2 1 0 < thetaPsi21 := by
    rw [zero_add]; exact psiN_two_one_zero_lt_theta
  have hbase : HasRefFamJump (psiN 2 1 0) (one (refAddPsi21Zero nextEpsOp)) := by
    have h := refFamJump_refAddPsi21Zero 0 h0 (one nextEpsOp) hasRefFamJump_nextEpsOp
    rw [zero_add] at h
    exact hasRefFamJump_subset h fun g hg => ⟨refAddPsi21Zero, nextEpsOp, rfl, rfl, hg⟩
  have hbound : psiN 2 1 0 + towerΩ k < thetaPsi21 := by
    have h1 : psiN 2 1 0 + towerΩ k < psiN 2 1 0 + psiN 2 1 0 :=
      (isNormal_add_right _).strictMono (towerΩ_lt_psiN_two_one_zero k)
    have h2 : psiN 2 1 0 + psiN 2 1 0 ≤ psiN 2 1 0 * ΩN 1 := by
      have h2le : (1 : O) + 1 ≤ ΩN 1 := Order.add_one_le_of_lt (big (omegaN_succ_E 0))
      calc psiN 2 1 0 + psiN 2 1 0 = psiN 2 1 0 * ((1 : O) + 1) := by rw [mul_add, mul_one]
        _ ≤ psiN 2 1 0 * ΩN 1 := mul_le_mul_right h2le _
    exact (h1.trans_le h2).trans psiN_two_one_zero_mul_omegaN_one_lt_theta
  have hstep := refFamJump_refAddTowerStep k (psiN 2 1 0) hbound _ hbase
  have hjump1 : HasRefFamJump (psiN 2 1 0 + towerΩ k)
      (one (refAddTowerStep k (refAddPsi21Zero nextEpsOp))) :=
    hasRefFamJump_subset hstep fun g hg =>
      ⟨refAddTowerStep k, refAddPsi21Zero nextEpsOp, rfl, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Explicit pure level-1 tree witnessing `psiN 2 1 (psiN 2 1 0 * β) ≤ sValAt p (refMulBetaTree β)`
for every `β < ΩN 1`. -/
noncomputable def refMulBetaTree (β : O) : Tree (sig 1) :=
  iterOpN 0 refAddPsi21Zero nextEpsOp (askFreeRep β) .z

/-- **Unconditional `psiN 2 1 (psiN 2 1 0 * β) ≤ sValAt p (refMulBetaTree β)`
for every `β < ΩN 1` and every floor `p : O`.** -/
theorem psiN_two_one_psiN_two_one_zero_mul_beta_le_sValAt {β : O} (hβ : β < ΩN 1) (p : O) :
    psiN 2 1 (psiN 2 1 0 * β) ≤ sValAt p (refMulBetaTree β) := by
  have hbound : (0 : O) + psiN 2 1 0 * β < thetaPsi21 := by
    rw [zero_add]
    exact ((isNormal_mul_right (ep (psiN_E 2 1 0))).strictMono hβ).trans
      psiN_two_one_zero_mul_omegaN_one_lt_theta
  have hiter := hasRefFamJump_iterGeN_zero refFamJump_refAddPsi21Zero hasRefFamJump_nextEpsOp
    β hβ hbound
  rw [zero_add] at hiter
  have hspec := askFreeRep_spec hβ
  have hjump1 : HasRefFamJump (psiN 2 1 0 * β)
      (one (iterOpN 0 refAddPsi21Zero nextEpsOp (askFreeRep β))) :=
    hasRefFamJump_subset hiter fun g hg =>
      ⟨refAddPsi21Zero, nextEpsOp, askFreeRep β, rfl, rfl, hspec.1, hspec.2.ge, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Pure level-1 operator `refPsi21ZeroMulOmega1Op := diagOpN 0 refAddPsi21Zero nextEpsOp`
achieving `HasRefFamJump (psiN 2 1 0 * ΩN 1)`. -/
noncomputable def refPsi21ZeroMulOmega1Op : Op 1 :=
  diagOpN 0 refAddPsi21Zero nextEpsOp

theorem hasRefFamJump_refPsi21ZeroMulOmega1Op :
    HasRefFamJump (psiN 2 1 0 * ΩN 1) (one refPsi21ZeroMulOmega1Op) := by
  intro p s P hs_ge hs_lt hP
  let G : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
    fun g => ∃ T, P T ∧
      g = fun w => iterOpN 0 refAddPsi21Zero nextEpsOp
        (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) w))) T
  have hle : nextRef (psiN 2 1 0 * ΩN 1) s ≤
      floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam G q)) := by
    refine nextRef_psiN_two_one_zero_mul_omegaN_one_le_floorJoin hs_ge hs_lt fun q hpq hq => ?_
    have hbound : (0 : O) + psiN 2 1 0 * q < thetaPsi21 := by
      rw [zero_add]
      exact ((isNormal_mul_right (ep (psiN_E 2 1 0))).strictMono hq).trans
        psiN_two_one_zero_mul_omegaN_one_lt_theta
    have hiter := hasRefFamJump_iterGeN_zero refFamJump_refAddPsi21Zero hasRefFamJump_nextEpsOp
      q hq hbound
    rw [zero_add] at hiter
    have hPq : MultiStrongKF 2 0 (by omega) q s P := multiStrongKF_weaken hP hpq le_rfl
    have hms := hiter q s P hs_ge hs_lt hPq
    have hbr : MultiStrongKF 2 0 (by omega) q (nextRef (psiN 2 1 0 * q) s) (branchFam G q) := by
      refine multiStrongKF_project hms ?_
      rintro x _ v ⟨g, ⟨T, hT, rfl⟩, w, hw, rfl⟩
      have hw_lt : evalM 0 w < ΩN 1 := evalM_lt_omegaN_succ 0 w
      have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
        cast_cast _ _ w
      have hspec := askFreeRep_spec hw_lt
      refine ⟨iterOpN 0 refAddPsi21Zero nextEpsOp (askFreeRep (evalM 0 w)) T,
        ⟨iterOpN 0 refAddPsi21Zero nextEpsOp (askFreeRep (evalM 0 w)), T,
          ⟨refAddPsi21Zero, nextEpsOp, askFreeRep (evalM 0 w), rfl, rfl, hspec.1,
            by rw [hspec.2]; exact hw, rfl⟩, hT, rfl⟩, ?_⟩
      have heq : iterOpN 0 refAddPsi21Zero nextEpsOp
            (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)))) T =
          iterOpN 0 refAddPsi21Zero nextEpsOp (askFreeRep (evalM 0 w)) T :=
        congrArg (fun t => iterOpN 0 refAddPsi21Zero nextEpsOp (askFreeRep (evalM 0 t)) T) hcast
      change stageRel 0 x
        (iterOpN 0 refAddPsi21Zero nextEpsOp (askFreeRep (evalM 0 w)) T)
        (iterOpN 0 refAddPsi21Zero nextEpsOp
          (askFreeRep (evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)))) T)
      rw [heq]
      exact (MTest 2 0 (by omega)).refl x _
    exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
      (nextRef_spec_all _ hs_lt).2.1 _).mp hbr
  have hask : MultiStrongKF 2 0 (by omega) p (nextRef (psiN 2 1 0 * ΩN 1) s) (askFam G) :=
    multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p G) le_rfl hle
  refine multiStrongKF_project hask ?_
  rintro x _ _ ⟨_, T, rfl, hT, rfl⟩
  exact ⟨refPsi21ZeroMulOmega1Op T, ⟨_, ⟨T, hT, rfl⟩, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (psiN 2 1 0 * ΩN 1) ≤ sValAt p refPsi21ZeroMulOmega1Tree`. -/
noncomputable def refPsi21ZeroMulOmega1Tree : Tree (sig 1) :=
  refPsi21ZeroMulOmega1Op .z

/-- **Main theorem (`psiN 2 1 (psiN 2 1 0 * ΩN 1)` lower bound in `sValAt p`):**
at every floor `p : O` (including `p = 0`),
`psiN 2 1 (psiN 2 1 0 * ΩN 1) ≤ sValAt p refPsi21ZeroMulOmega1Tree`. -/
theorem psiN_two_one_psiN_two_one_zero_mul_omegaN_one_le_sValAt (p : O) :
    psiN 2 1 (psiN 2 1 0 * ΩN 1) ≤ sValAt p refPsi21ZeroMulOmega1Tree :=
  psiN_two_one_le_sValAt_of_hasRefFamJump hasRefFamJump_refPsi21ZeroMulOmega1Op p

/-- **Consequence for `ConeDownSTowerFloorBypass`:**
at every floor `p : O`, `aboveSAt p (psiN 2 1 (psiN 2 1 0 * ΩN 1))` is nonempty. -/
theorem aboveSAt_psiN_two_one_psiN_two_one_zero_mul_omegaN_one_nonempty (p : O) :
    ∃ T : Tree (sig 1), aboveSAt p (psiN 2 1 (psiN 2 1 0 * ΩN 1)) T :=
  ⟨refPsi21ZeroMulOmega1Tree, psiN_two_one_psiN_two_one_zero_mul_omegaN_one_le_sValAt p⟩

end ConcreteSValAtBounds

/-! ## Section 4: Axiom Audit -/

#print axioms nextRef_spec_all
#print axioms lt_of_genReflect_lt_theta
#print axioms iSup_psiN_two_one_iter_eq_omegaN_two
#print axioms genHull_lt_psiN_two_one_zero
#print axioms nextRef_limit_iSup
#print axioms nextRef_psiN_two_one_zero_le_floorJoin
#print axioms nextRef_add_nestPow_le_floorJoin
#print axioms div_psiN_two_one_zero_lt
#print axioms nextRef_psiN_two_one_zero_mul_omegaN_one_le_floorJoin
#print axioms hasRefFamJump_nextEpsOp
#print axioms hasRefFamJump_iterOmega
#print axioms refFamJump_askOp_nest
#print axioms hasRefFamJump_iterGeN_zero
#print axioms refFamJump_iterGeN
#print axioms refFamJump_diagOpN_zero
#print axioms refFamJump_diagOpN_succ
#print axioms refFamJump_refAddTowerStep
#print axioms refFamJump_refAddPsi21Zero
#print axioms psiN_two_one_psiN_two_one_zero_le_sValAt
#print axioms psiN_two_one_psiN_two_one_zero_add_beta_le_sValAt
#print axioms psiN_two_one_psiN_two_one_zero_add_towerΩ_le_sValAt
#print axioms psiN_two_one_psiN_two_one_zero_mul_beta_le_sValAt
#print axioms hasRefFamJump_refPsi21ZeroMulOmega1Op
#print axioms psiN_two_one_psiN_two_one_zero_mul_omegaN_one_le_sValAt
#print axioms aboveSAt_psiN_two_one_psiN_two_one_zero_mul_omegaN_one_nonempty

end LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy
