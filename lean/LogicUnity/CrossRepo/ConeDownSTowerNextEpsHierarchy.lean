import LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy

/-!
# CONE (Down Direction, Level 2) — General `HullExhausts` / `nextRef` Commutation Law,
# Arbitrary-Height Nested-Exponential `GenHull` Remainder Laws, and Uniform All-Level
# Pure Level-1 Combinators Reaching `psiN 2 1 (nextEps (psiN 2 1 0))`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` /
`SStartAt r₀`) under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerNextEpsHierarchy`,
directly extending `LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy` (repo HEAD `72b45d1`):

- **Section 1 (`HullExhausts`, `nextRef`–`floorJoin` Commutation, and `.ask 0` Lifting):**
  - `HullExhausts b g`: general `GenHull [baseN 2] (fsN 2 0) a`-exhaustion predicate for
    ordinals `b < ΩN 2`.
  - `hullExhausts_psiN_two_one_zero`: `HullExhausts (psiN 2 1 0) id`.
  - `hullExhausts_nextRef`: `HullExhausts b g → HullExhausts (nextRef b s) (fun q => nextRef (g q) s)`
    for every `s ∈ [ΩN 1, ΩN 2)` and monotone `g` below `thetaPsi21`.
  - `hullExhausts_psiN_two_one_iter`: for every `n : ℕ`,
    `HullExhausts ((psiN 2 1)^[n + 1] 0) (fun q => (psiN 2 1)^[n] q)`.
  - `nextRef_le_floorJoin_of_hullExhausts` and `hasRefFamJump_ask_of_hullExhausts`:
    general `.ask (newSlot (sig 0))` lifting theorem for `HasRefFamJump` at any hull-exhausted
    reflection target `b`.

- **Section 2 (`nextEps`, `towerB`, `nestExp`, and Arbitrary-Height Nested-Exponential
  `GenHull` Remainder & `nextRef` Floor-Join Laws Across Every `psiN 2 1`-Gap):**
  - `nextEps s := ⨆ n : ℕ, (fun x => x + ω ^ x)^[n + 1] s` and `towerB B m`
    (`towerB B 0 = B`, `towerB B (m + 1) = B ^ towerB B m`), with
    `nextEps_eq_iSup_towerB : nextEps B = ⨆ m : ℕ, towerB B m` for every epsilon `B` and
    `nextEps_psiN_two_one_lt_succ : nextEps (psiN 2 1 u) < psiN 2 1 (u + 1)` for every
    `u < thetaPsi21`.
  - `nestExp B cs x`: arbitrary finite nested base-`B` exponential tower with arbitrary additive
    offsets `cs : List O`.
  - `mod_mul_nestPow_lt` and `mod_nestExp_mul_nestPow_lt`: for every `u < thetaPsi21`
    (`B := psiN 2 1 u`), every `cs : List O`, every power of `ω` `γ < nextEps B` (with
    `u = 0 ∨ cs ≠ [] ∨ B ≤ γ`), every `bs : List O`, `δ : O` with
    `nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`, and every `y ∈ GenHull [baseN 2] (fsN 2 0) a`
    (`E a`, `a < ΩN 1`),
    `y % nestExp B cs (γ * nestPow bs (ΩN 1 ^ (δ + 1))) < nestExp B cs (γ * nestPow bs (ΩN 1 ^ δ * a))`.
  - `nextRef_add_nestExp_mul_nestPow_le_floorJoin`: unconditional `nextRef` floor-join
    diagonalization for `α + nestExp B cs (γ * nestPow bs (ΩN 1 ^ (δ + 1)))` across every
    `psiN 2 1`-gap `[psiN 2 1 u, psiN 2 1 (u + 1))` below `thetaPsi21`.

- **Section 3 (Uniform All-Level `m : ℕ` Pure Level-1 Exponential-Tower Combinators Reaching
  `psiN 2 1 (nextEps (psiN 2 1 0))` in `sValAt p`):**
  - `RefExpJump m δ H` and `RefExpMulJump m γ k δ H`: uniform `(m + k + 2)`-th order
    reflection-jump hierarchy reusing `ConeDownSTowerPsi21Zero.diagOpN` at all orders `m + k`.
  - `mulBOp m : Op (m + 3)` with `RefExpJump (m + 1) 1 (one (mulBOp m))` for every `m : ℕ`.
  - `refAddTowerBStep m : Op 2` with `RefFamJump 0 (towerB (psiN 2 1 0) m) (one (refAddTowerBStep m))`
    for every `m : ℕ`.
  - `refAddNextEpsPsi21Zero : Op 2` with
    `RefFamJump 0 (nextEps (psiN 2 1 0)) (one refAddNextEpsPsi21Zero)`.
  - `psiN_two_one_nextEps_psiN_two_one_zero_le_sValAt`: at every floor `p : O` (including `p = 0`),
    `psiN 2 1 (nextEps (psiN 2 1 0)) ≤ sValAt p refNextEpsPsi21ZeroTree`,
    and `aboveSAt_psiN_two_one_nextEps_psiN_two_one_zero_nonempty`.

Honest scope: this module does NOT prove `SStart`, `SStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. `psiN 2 1 (nextEps (psiN 2 1 0))` is strictly above `psiN 2 1 (psiN 2 1 0 * ΩN 1)`
and every finite base-`psiN 2 1 0` exponential tower `psiN 2 1 (towerB (psiN 2 1 0) m)`, but is
still strictly below `psiN 2 1 (psiN 2 1 1)`, `thetaPsi21`, and `ΩN 2`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerNextEpsHierarchy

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
open LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero
open LogicUnity.CrossRepo.ConeDownSTowerNextRefHierarchy

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

/-! ## Section 1: General `HullExhausts` Predicate, `nextRef` Commutation, and `.ask 0` Lifting -/

section HullExhaustion

/-- `HullExhausts b g` means `b < ΩN 2` and every `v < b` in `GenHull [baseN 2] (fsN 2 0) a`
(for epsilon `a` with `p < a < ΩN 1`) is dominated by `g q` for some `q ∈ [p, a)`. -/
def HullExhausts (b : O) (g : O → O) : Prop :=
  b < ΩN 2 ∧
    ∀ p a, E a → p < a → a < ΩN 1 →
      ∀ v < b, GenHull [baseN 2] (fsN 2 0) a v →
        ∃ q, p ≤ q ∧ q < a ∧ v < g q

/-- Base case: `psiN 2 1 0` is hull-exhausted by `id`. -/
theorem hullExhausts_psiN_two_one_zero : HullExhausts (psiN 2 1 0) id := by
  refine ⟨(psiN_spec 2 1 0).2.1, fun p a ea pa ha_lt v hv_lt hv => ?_⟩
  have hva : v < a := genHull_lt_psiN_two_one_zero ea hv hv_lt
  let q : O := max p (v + 1)
  exact ⟨q, le_max_left _ _, max_lt pa (plus ea hva (big ea)),
    (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_max_right _ _)⟩

/-- **`nextRef`–`HullExhausts` commutation law:**
if `b` is hull-exhausted by a monotone `g` below `thetaPsi21`, then for every
`s ∈ [ΩN 1, ΩN 2)`, `nextRef b s` is hull-exhausted by `fun q => nextRef (g q) s`. -/
theorem hullExhausts_nextRef {b s : O} {g : O → O}
    (hb : HullExhausts b g) (hg_mono : Monotone g)
    (hg_theta : ∀ q < ΩN 1, g q < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2) :
    HullExhausts (nextRef b s) (fun q => nextRef (g q) s) := by
  have hspec := nextRef_spec_all b hs_lt
  refine ⟨hspec.2.1, fun p a ea pa ha_lt z hz hc => ?_⟩
  induction hc with
  | @old x hx =>
    exact ⟨p, le_rfl, pa,
      (hx.trans (ha_lt.trans_le hs_ge)).trans (nextRef_spec_all (g p) hs_lt).1⟩
  | @c c hcmem =>
    simp only [List.mem_singleton] at hcmem
    exact False.elim ((hz.trans hspec.2.1).ne hcmem)
  | @add x y _ _ ihx ihy =>
    obtain ⟨q₁, hp₁, hq₁, hxq⟩ := ihx (le_self_add.trans_lt hz)
    obtain ⟨q₂, hp₂, hq₂, hyq⟩ := ihy (le_add_self.trans_lt hz)
    let q : O := max q₁ q₂
    refine ⟨q, hp₁.trans (le_max_left _ _), max_lt hq₁ hq₂, ?_⟩
    exact plus (nextRef_E_all (g q) hs_lt)
      (hxq.trans_le (nextRef_mono_left_all hs_lt (hg_mono (le_max_left _ _))))
      (hyq.trans_le (nextRef_mono_left_all hs_lt (hg_mono (le_max_right _ _))))
  | @exp x _ ihx =>
    obtain ⟨q, hpq, hqa, hxq⟩ := ihx ((Ordinal.right_le_opow x one_lt_omega0).trans_lt hz)
    exact ⟨q, hpq, hqa, pow (nextRef_E_all (g q) hs_lt) hxq⟩
  | @app f v hgf hv _ =>
    have hf_eq : f = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hf_eq] at hz ⊢
    rcases le_or_gt (psiN 2 1 v) s with hle | hgt
    · exact ⟨p, le_rfl, pa, hle.trans_lt (nextRef_spec_all (g p) hs_lt).1⟩
    · have hv_lt : v < b := by
        by_contra hge
        push Not at hge
        exact hz.not_ge (nextRef_le hgt ((psiN_spec 2 1 v).2.2.down hge))
      obtain ⟨q, hpq, hqa, hvq⟩ := hb.2 p a ea pa ha_lt v hv_lt hv
      exact ⟨q, hpq, hqa,
        psiN_two_one_lt_nextRef_of_lt hvq (hg_theta q (hqa.trans ha_lt)) hs_ge hs_lt⟩

private theorem psiN_two_one_mono : Monotone (psiN 2 1) := by
  intro x y hxy
  rw [← nextRef_eq_psiN_all x, ← nextRef_eq_psiN_all y]
  exact nextRef_mono_left_all (omegaN_strictMono (Nat.lt_succ_self 1)) hxy

private theorem psiN_two_one_iter_mono (n : ℕ) : Monotone (fun q => (psiN 2 1)^[n] q) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro x y hxy
    simp only [Function.iterate_succ_apply']
    exact psiN_two_one_mono (ih hxy)

private theorem psiN_two_one_iter_lt_succ_zero (n : ℕ) {q : O} (hq : q < ΩN 1) :
    (psiN 2 1)^[n] q < (psiN 2 1)^[n + 1] 0 := by
  induction n with
  | zero =>
    simpa [baseN] using hq.trans (psiN_spec 2 1 0).1
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact psiN_two_one_strictMono_of_lt_theta
      (by simpa only [Function.iterate_succ_apply'] using ih)
      (by simpa only [Function.iterate_succ_apply'] using psiN_two_one_iter_lt_theta n)

/-- **Iterated `psiN 2 1` tower hull exhaustion:**
for every `n : ℕ`, `(psiN 2 1)^[n + 1] 0` is hull-exhausted by `fun q => (psiN 2 1)^[n] q`. -/
theorem hullExhausts_psiN_two_one_iter (n : ℕ) :
    HullExhausts ((psiN 2 1)^[n + 1] 0) (fun q => (psiN 2 1)^[n] q) := by
  induction n with
  | zero => exact hullExhausts_psiN_two_one_zero
  | succ n ih =>
    have hnext := hullExhausts_nextRef ih (psiN_two_one_iter_mono n)
      (fun q hq => (psiN_two_one_iter_lt_succ_zero n hq).trans (psiN_two_one_iter_lt_theta n))
      le_rfl (omegaN_strictMono (Nat.lt_succ_self 1))
    simpa [Function.iterate_succ_apply', nextRef_eq_psiN_all] using hnext

/-- **`nextRef`–`floorJoin` diagonalization from `HullExhausts`:**
if `HullExhausts b g` with monotone `g` below `thetaPsi21`, then for every `s ∈ [ΩN 1, ΩN 2)`
and floor `p : O`, `nextRef b s ≤ floorJoin 2 0 p f` whenever `nextRef (g q) s ≤ f q` for all
`q ∈ [p, ΩN 1)`. -/
theorem nextRef_le_floorJoin_of_hullExhausts {b s p : O} {g f : O → O}
    (hb : HullExhausts b g) (hg_mono : Monotone g)
    (hg_theta : ∀ q < ΩN 1, g q < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 → nextRef (g q) s ≤ f q) :
    nextRef b s ≤ floorJoin 2 0 p f := by
  have hnext := hullExhausts_nextRef hb hg_mono hg_theta hs_ge hs_lt
  refine le_floorJoin ⟨hnext.1, fun a ea pa ha_lt z hz hc => ?_⟩
  obtain ⟨q, hpq, hqa, hzq⟩ := hnext.2 p a ea pa ha_lt z hz hc
  exact ⟨q, hqa, hzq.trans_le (hf q hpq (hqa.trans ha_lt))⟩

/-- **General `.ask 0` lifting theorem for `HasRefFamJump` at any hull-exhausted `b`:**
if `HullExhausts b g` (with monotone `g` below `thetaPsi21`) and `V : Fam (Tree (sig 0) → Op 1)`
satisfies `HasRefFamJump (g q)` on its `q`-branches for every `q < ΩN 1`, then
`HasRefFamJump b` holds on `{fun T => .ask (newSlot (sig 0)) (fun w => u (cast _ w) T) | u ∈ V}`. -/
theorem hasRefFamJump_ask_of_hullExhausts {b : O} {g : O → O}
    (hb : HullExhausts b g) (hg_mono : Monotone g)
    (hg_theta : ∀ q < ΩN 1, g q < thetaPsi21)
    (V : Fam (Tree (sig 0) → Op 1))
    (hV : ∀ q < ΩN 1, HasRefFamJump (g q) (fun h => ∃ u w, V u ∧ q ≤ evalM 0 w ∧ h = u w)) :
    HasRefFamJump b
      (fun h => ∃ u, V u ∧
        h = fun T => .ask (newSlot (sig 0)) (fun w => u (cast (newSlot_get (sig 0)) w) T)) := by
  intro p s P hs_ge hs_lt hP
  let G : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
    fun fn => ∃ u T, V u ∧ P T ∧ fn = fun w => u (cast (newSlot_get (sig 0)) w) T
  have hle : nextRef b s ≤ floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam G q)) := by
    refine nextRef_le_floorJoin_of_hullExhausts hb hg_mono hg_theta hs_ge hs_lt fun q hpq hq => ?_
    have hPq : MultiStrongKF 2 0 (by omega) q s P := multiStrongKF_weaken hP hpq le_rfl
    have hms := hV q hq q s P hs_ge hs_lt hPq
    have hbr : MultiStrongKF 2 0 (by omega) q (nextRef (g q) s) (branchFam G q) := by
      refine multiStrongKF_project hms ?_
      rintro x _ _ ⟨fn, ⟨u, T, hu, hT, rfl⟩, w, hw, rfl⟩
      have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
        cast_cast _ _ w
      refine ⟨u w T, ⟨u w, T, ⟨u, w, hu, hw, rfl⟩, hT, rfl⟩, ?_⟩
      have heq : u (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) T = u w T :=
        congrArg (fun t => u t T) hcast
      change stageRel 0 x (u w T)
        (u (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) T)
      rw [heq]
      exact (MTest 2 0 (by omega)).refl x _
    exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
      (nextRef_spec_all (g q) hs_lt).2.1 _).mp hbr
  have hask : MultiStrongKF 2 0 (by omega) p (nextRef b s) (askFam G) :=
    multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p G) le_rfl hle
  refine multiStrongKF_project hask ?_
  rintro x _ _ ⟨_, T, ⟨u, hu, rfl⟩, hT, rfl⟩
  exact ⟨.ask (newSlot (sig 0)) (fun w => u (cast (newSlot_get (sig 0)) w) T),
    ⟨_, ⟨u, T, hu, hT, rfl⟩, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩

end HullExhaustion

/-! ## Section 2: `nextEps`, `towerB`, `nestExp`, and Arbitrary-Height Nested-Exponential
`GenHull` Remainder & `nextRef` Floor-Join Laws Across Every `psiN 2 1`-Gap -/

section NestedExpGenHull

private theorem one_le_of_pos_loc {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

private theorem mul_lt_of_E {t x y : O} (ht : E t) (hx : x < t) (hy : y < t) : x * y < t :=
  calc x * y ≤ ω ^ x * ω ^ y := mul_le_mul' (Ordinal.right_le_opow x one_lt_omega0)
        (Ordinal.right_le_opow y one_lt_omega0)
    _ = ω ^ (x + y) := (Ordinal.opow_add ..).symm
    _ < t := pow ht (plus ht hx hy)

private theorem opow_lt_of_E {t b x : O} (ht : E t) (hb : E b) (hbt : b < t) (hx : x < t) :
    b ^ x < t := by
  have heq : b ^ x = ω ^ (b * x) := by
    conv_lhs => rw [← hb]
    rw [← Ordinal.opow_mul]
  rw [heq]
  exact pow ht (mul_lt_of_E ht hbt hx)

private theorem omega0_opow_dvd_of_E_gt {t η : O} (ht : E t) (hη : ω ^ η < t) :
    ω ^ η ∣ t := by
  have hη_le : η ≤ t := (Ordinal.right_le_opow η one_lt_omega0).trans hη.le
  refine ⟨ω ^ (t - η), ?_⟩
  calc t = ω ^ t := ht.symm
    _ = ω ^ (η + (t - η)) := by rw [Ordinal.add_sub_cancel_of_le hη_le]
    _ = ω ^ η * ω ^ (t - η) := Ordinal.opow_add ..

private theorem add_mod_omega0_opow_loc (η x y : O) :
    (x + y) % ω ^ η =
      if y / ω ^ η = 0 then x % ω ^ η + y % ω ^ η
      else y % ω ^ η := by
  set M : O := ω ^ η
  have hMpos : (0 : O) < M := Ordinal.opow_pos η omega0_pos
  have hx_eq : x = M * (x / M) + x % M := (Ordinal.div_add_mod ..).symm
  have hy_eq : y = M * (y / M) + y % M := (Ordinal.div_add_mod ..).symm
  split_ifs with hq0
  · have hyr : y = y % M := by conv_lhs => rw [hy_eq, hq0, mul_zero, zero_add]
    have hsum : x % M + y % M < M :=
      Ordinal.isPrincipal_add_omega0_opow η (Ordinal.mod_lt x hMpos.ne')
        (Ordinal.mod_lt y hMpos.ne')
    have hxy : x + y = M * (x / M) + (x % M + y % M) := by
      conv_lhs => rw [hx_eq, hyr, add_assoc]
    rw [hxy, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hsum]
  · have hqpos : 0 < y / M := pos_iff_ne_zero.mpr hq0
    have hq1 : (1 : O) ≤ y / M := one_le_of_pos_loc hqpos
    have hM_add : x % M + M * (y / M) = M * (y / M) := by
      calc x % M + M * (y / M)
          = x % M + M * (1 + (y / M - 1)) := by rw [Ordinal.add_sub_cancel_of_le hq1]
        _ = (x % M + M) + M * (y / M - 1) := by rw [mul_add, mul_one, add_assoc]
        _ = M + M * (y / M - 1) := by rw [add_omega0_opow (Ordinal.mod_lt x hMpos.ne')]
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

private theorem le_add_mod_omega0_opow_loc (η : O) {D z : O} (hz : z < D + ω ^ η) :
    z ≤ D + z % ω ^ η := by
  set M : O := ω ^ η
  have hMpos : (0 : O) < M := Ordinal.opow_pos η omega0_pos
  have hD_eq : D = M * (D / M) + D % M := (Ordinal.div_add_mod ..).symm
  have hDM : D + M = M * (D / M + 1) := by
    calc D + M = M * (D / M) + (D % M + M) := by conv_lhs => rw [hD_eq, add_assoc]
      _ = M * (D / M) + M := by rw [add_omega0_opow (Ordinal.mod_lt D hMpos.ne')]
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

private theorem one_add_add_omega0_opow (β : O) {ξ : O} (hξ : 1 ≤ ξ) :
    (1 : O) + (β + ω ^ ξ) = β + ω ^ ξ := by
  rcases lt_or_ge β ω with hβ | hβ
  · have hω_le : ω ≤ ω ^ ξ := by
      simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right omega0_pos hξ
    have h1_lt : (1 : O) < ω ^ ξ := one_lt_omega0.trans_le hω_le
    rw [add_omega0_opow (hβ.trans_le hω_le), add_omega0_opow h1_lt]
  · have h1β : (1 : O) + β = β := by
      calc (1 : O) + β = 1 + (ω + (β - ω)) := by rw [Ordinal.add_sub_cancel_of_le hβ]
        _ = (1 + ω) + (β - ω) := (add_assoc ..).symm
        _ = ω + (β - ω) := by
          rw [show (1 : O) + ω = ω by simp]
        _ = β := Ordinal.add_sub_cancel_of_le hβ
    rw [← add_assoc, h1β]

/-- Next epsilon number strictly above `s`:
`nextEps s = ⨆ n : ℕ, (fun x => x + ω ^ x)^[n + 1] s`. -/
noncomputable def nextEps (s : O) : O :=
  ⨆ n : ℕ, (fun x => x + ω ^ x)^[n + 1] s

/-- Finite base-`B` exponential tower: `towerB B 0 = B`, `towerB B (m + 1) = B ^ towerB B m`. -/
noncomputable def towerB (B : O) : ℕ → O
  | 0 => B
  | m + 1 => B ^ towerB B m

theorem lt_nextEps (s : O) : s < nextEps s := by
  have h0 : s < s + ω ^ s := by
    simpa [add_zero] using (isNormal_add_right s).strictMono (Ordinal.opow_pos s omega0_pos)
  exact h0.trans_le (Ordinal.le_iSup (fun n : ℕ => (fun x => x + ω ^ x)^[n + 1] s) 0)

theorem nextEps_E (s : O) : E (nextEps s) := by
  let g : O → O := fun x => x + ω ^ x
  have hstep : ∀ n : ℕ, g^[n] s < g^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']
    change g^[n] s < g^[n] s + ω ^ (g^[n] s)
    simpa [add_zero] using (isNormal_add_right (g^[n] s)).strictMono
      (Ordinal.opow_pos (g^[n] s) omega0_pos)
  have hlim : Order.IsSuccLimit (nextEps s) := by
    refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt (lt_nextEps s)), fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hn ((hstep (n + 1)).trans_le (Ordinal.le_iSup (fun k => g^[k + 1] s) (n + 1)))
  apply le_antisymm
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
    have h1 : ω ^ x ≤ g^[n + 2] s := by
      rw [Function.iterate_succ_apply']
      exact (Ordinal.opow_le_opow_right omega0_pos hn.le).trans le_add_self
    exact h1.trans (Ordinal.le_iSup (fun k => g^[k + 1] s) (n + 1))
  · exact Ordinal.right_le_opow _ one_lt_omega0

theorem nextEps_le_of_E {s t : O} (ht : E t) (hst : s < t) : nextEps s ≤ t := by
  let g : O → O := fun x => x + ω ^ x
  have hiter : ∀ n : ℕ, g^[n] s < t := by
    intro n
    induction n with
    | zero => exact hst
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact plus ht ih (pow ht ih)
  exact Ordinal.iSup_le fun n => (hiter (n + 1)).le

theorem nextEps_psiN_two_one_lt_succ {u : O} (hu : u < thetaPsi21) :
    nextEps (psiN 2 1 u) < psiN 2 1 (u + 1) := by
  have hu1 : u + 1 < thetaPsi21 := by
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hu
    have hlt : u + 1 < (psiN 2 1)^[n + 1] 0 :=
      plus (by rw [Function.iterate_succ_apply']; exact psiN_E 2 1 _)
        hn (big (by rw [Function.iterate_succ_apply']; exact psiN_E 2 1 _))
    exact hlt.trans (psiN_two_one_iter_lt_theta n)
  have hlt : psiN 2 1 u < psiN 2 1 (u + 1) :=
    psiN_two_one_strictMono_of_lt_theta (lt_add_one u) hu1
  have href := (psiN_spec 2 1 (u + 1)).2.2
  rw [GenReflect] at href
  have h0_lt : (0 : O) < u + 1 := Order.lt_add_one_iff.mpr (zero_le (a := u))
  have h0_hull : GenHull [baseN 2] (fsN 2 1) (psiN 2 1 (u + 1)) 0 :=
    GenHull.old (ep (psiN_E 2 1 (u + 1)))
  obtain ⟨c, hbc, hclt, hrefc⟩ := href.2 0 h0_lt h0_hull (psiN 2 1 u) hlt
  rw [GenReflect] at hrefc
  exact (nextEps_le_of_E hrefc.1 hbc).trans_lt hclt

theorem nextEps_psiN_two_one_lt_theta {u : O} (hu : u < thetaPsi21) :
    nextEps (psiN 2 1 u) < thetaPsi21 := by
  have hu1 : u + 1 < thetaPsi21 := by
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hu
    have hlt : u + 1 < (psiN 2 1)^[n + 1] 0 :=
      plus (by rw [Function.iterate_succ_apply']; exact psiN_E 2 1 _)
        hn (big (by rw [Function.iterate_succ_apply']; exact psiN_E 2 1 _))
    exact hlt.trans (psiN_two_one_iter_lt_theta n)
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hu1
  have h1 : psiN 2 1 (u + 1) < (psiN 2 1)^[n + 2] 0 := by
    rw [Function.iterate_succ_apply']
    exact psiN_two_one_strictMono_of_lt_theta hn (psiN_two_one_iter_lt_theta n)
  exact (nextEps_psiN_two_one_lt_succ hu).trans (h1.trans (psiN_two_one_iter_lt_theta (n + 1)))

theorem towerB_strictMono {B : O} (hB : E B) : StrictMono (towerB B) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  induction m with
  | zero =>
    change B < B ^ B
    simpa [Ordinal.opow_one] using (isNormal_opow (big hB)).strictMono (big hB)
  | succ m ih =>
    change B ^ towerB B m < B ^ towerB B (m + 1)
    exact (isNormal_opow (big hB)).strictMono ih

theorem towerB_lt_nextEps {B : O} (hB : E B) (m : ℕ) : towerB B m < nextEps B := by
  induction m with
  | zero => exact lt_nextEps B
  | succ m ih => exact opow_lt_of_E (nextEps_E B) hB (lt_nextEps B) ih

theorem nextEps_eq_iSup_towerB {B : O} (hB : E B) :
    nextEps B = ⨆ m : ℕ, towerB B m := by
  set L : O := ⨆ m : ℕ, towerB B m
  have hBL : B < L :=
    (towerB_strictMono hB (Nat.lt_succ_self 0)).trans_le (Ordinal.le_iSup (towerB B) 1)
  have hlim : Order.IsSuccLimit L := by
    refine ⟨not_isMin_of_lt ((zero_le (a := B)).trans_lt hBL), fun x hx => ?_⟩
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hx.lt
    exact hx.2 hm ((towerB_strictMono hB (Nat.lt_succ_self m)).trans_le
      (Ordinal.le_iSup (towerB B) (m + 1)))
  have hEL : E L := by
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hx
      have hωB : ω ≤ B := by
        calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
          _ ≤ ω ^ B := Ordinal.opow_le_opow_right omega0_pos (one_le_of_pos_loc (ep hB))
          _ = B := hB
      have h1 : ω ^ x ≤ B ^ x := Ordinal.opow_le_opow_left x hωB
      have h2 : B ^ x < towerB B (m + 1) := (isNormal_opow (big hB)).strictMono hm
      exact (h1.trans h2.le).trans (Ordinal.le_iSup (towerB B) (m + 1))
    · exact Ordinal.right_le_opow _ one_lt_omega0
  exact le_antisymm (nextEps_le_of_E hEL hBL) (Ordinal.iSup_le fun m => (towerB_lt_nextEps hB m).le)

/-- No `psiN 2 1 v` lies strictly between `psiN 2 1 u` and `nextEps (psiN 2 1 u)`. -/
theorem psiN_two_one_le_or_gt_nextEps {u : O} (hu : u < thetaPsi21) (v : O) :
    psiN 2 1 v ≤ psiN 2 1 u ∨ nextEps (psiN 2 1 u) < psiN 2 1 v := by
  rcases le_or_gt (psiN 2 1 v) (psiN 2 1 u) with hle | hgt
  · exact Or.inl hle
  · right
    have huv : u < v := by
      by_contra h
      push Not at h
      exact hgt.not_ge (psiN_two_one_mono h)
    exact (nextEps_psiN_two_one_lt_succ hu).trans_le
      (psiN_two_one_mono (Order.add_one_le_of_lt huv))

/-- Arbitrary finite nested base-`B` exponential tower with additive offsets `cs : List O`:
`nestExp B [] x = x`, `nestExp B (β :: cs) x = B ^ (β + nestExp B cs x)`. -/
noncomputable def nestExp (B : O) : List O → O → O
  | [], x => x
  | β :: cs, x => B ^ (β + nestExp B cs x)

theorem nestExp_isNormal {B : O} (hB : E B) (cs : List O) :
    Order.IsNormal (nestExp B cs) := by
  induction cs with
  | nil => exact Order.IsNormal.id
  | cons β cs ih =>
    exact ((isNormal_opow (big hB)).comp (isNormal_add_right β)).comp ih

theorem nestExp_strictMono {B : O} (hB : E B) (cs : List O) :
    StrictMono (nestExp B cs) :=
  (nestExp_isNormal hB cs).strictMono

private theorem nestPow_isNormal_loc (bs : List O) : Order.IsNormal (nestPow bs) := by
  induction bs with
  | nil => exact Order.IsNormal.id
  | cons b bs ih =>
    exact ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right b)).comp ih

private theorem nestPow_omega0_opow_of_E (bs : List O) (δ : O) {a : O} (ha : E a) :
    ∃ ξ : O, 1 ≤ ξ ∧ nestPow bs (ΩN 1 ^ δ * a) = ω ^ ξ := by
  induction bs with
  | nil =>
    refine ⟨ΩN 1 * δ + a, ?_, ?_⟩
    · exact (one_le_of_pos_loc (ep ha)).trans le_add_self
    · conv_lhs => rw [nestPow, ← omegaN_succ_E 0, ← Ordinal.opow_mul, ← ha]
      rw [← Ordinal.opow_add]
  | cons b bs ih =>
    obtain ⟨ξ, hξ, heq⟩ := ih
    refine ⟨ΩN 1 * (b + nestPow bs (ΩN 1 ^ δ * a)), ?_, ?_⟩
    · have hpos : (0 : O) < b + nestPow bs (ΩN 1 ^ δ * a) := by
        rw [heq]; exact (Ordinal.opow_pos ξ omega0_pos).trans_le le_add_self
      have h1 : (1 : O) ≤ ΩN 1 := one_le_of_pos_loc (ep (omegaN_succ_E 0))
      calc (1 : O) = 1 * 1 := (mul_one 1).symm
        _ ≤ ΩN 1 * (b + nestPow bs (ΩN 1 ^ δ * a)) := mul_le_mul' h1 (one_le_of_pos_loc hpos)
    · calc nestPow (b :: bs) (ΩN 1 ^ δ * a)
          = (ω ^ ΩN 1) ^ (b + nestPow bs (ΩN 1 ^ δ * a)) := by rw [nestPow, omegaN_succ_E 0]
        _ = ω ^ (ΩN 1 * (b + nestPow bs (ΩN 1 ^ δ * a))) := (Ordinal.opow_mul ..).symm

private theorem nestPow_omega0_opow_succ (bs : List O) (δ : O) :
    ∃ ξ : O, 1 ≤ ξ ∧ nestPow bs (ΩN 1 ^ (δ + 1)) = ω ^ ξ := by
  induction bs with
  | nil =>
    refine ⟨ΩN 1 * (δ + 1), ?_, ?_⟩
    · have h1 : (1 : O) ≤ ΩN 1 := one_le_of_pos_loc (ep (omegaN_succ_E 0))
      have h2 : (1 : O) ≤ δ + 1 := one_le_of_pos_loc (Order.lt_add_one_iff.mpr (zero_le (a := δ)))
      calc (1 : O) = 1 * 1 := (mul_one 1).symm
        _ ≤ ΩN 1 * (δ + 1) := mul_le_mul' h1 h2
    · calc nestPow [] (ΩN 1 ^ (δ + 1))
          = (ω ^ ΩN 1) ^ (δ + 1) := by rw [nestPow, omegaN_succ_E 0]
        _ = ω ^ (ΩN 1 * (δ + 1)) := (Ordinal.opow_mul ..).symm
  | cons b bs ih =>
    obtain ⟨ξ, _, heq⟩ := ih
    refine ⟨ΩN 1 * (b + nestPow bs (ΩN 1 ^ (δ + 1))), ?_, ?_⟩
    · have hpos : (0 : O) < b + nestPow bs (ΩN 1 ^ (δ + 1)) := by
        rw [heq]; exact (Ordinal.opow_pos ξ omega0_pos).trans_le le_add_self
      have h1 : (1 : O) ≤ ΩN 1 := one_le_of_pos_loc (ep (omegaN_succ_E 0))
      calc (1 : O) = 1 * 1 := (mul_one 1).symm
        _ ≤ ΩN 1 * (b + nestPow bs (ΩN 1 ^ (δ + 1))) := mul_le_mul' h1 (one_le_of_pos_loc hpos)
    · calc nestPow (b :: bs) (ΩN 1 ^ (δ + 1))
          = (ω ^ ΩN 1) ^ (b + nestPow bs (ΩN 1 ^ (δ + 1))) := by rw [nestPow, omegaN_succ_E 0]
        _ = ω ^ (ΩN 1 * (b + nestPow bs (ΩN 1 ^ (δ + 1)))) := (Ordinal.opow_mul ..).symm

private theorem nestExp_omega0_opow {B : O} (hB : E B) (cs : List O) {ξ : O} (hξ : 1 ≤ ξ) :
    ∃ ζ : O, 1 ≤ ζ ∧ nestExp B cs (ω ^ ξ) = ω ^ ζ := by
  induction cs with
  | nil => exact ⟨ξ, hξ, rfl⟩
  | cons β cs ih =>
    obtain ⟨ζ, _, heq⟩ := ih
    refine ⟨B * (β + nestExp B cs (ω ^ ξ)), ?_, ?_⟩
    · have hpos : (0 : O) < β + nestExp B cs (ω ^ ξ) := by
        rw [heq]; exact (Ordinal.opow_pos ζ omega0_pos).trans_le le_add_self
      calc (1 : O) = 1 * 1 := (mul_one 1).symm
        _ ≤ B * (β + nestExp B cs (ω ^ ξ)) :=
          mul_le_mul' (one_le_of_pos_loc (ep hB)) (one_le_of_pos_loc hpos)
    · calc nestExp B (β :: cs) (ω ^ ξ)
          = (ω ^ B) ^ (β + nestExp B cs (ω ^ ξ)) := by rw [nestExp, hB]
        _ = ω ^ (B * (β + nestExp B cs (ω ^ ξ))) := (Ordinal.opow_mul ..).symm

private theorem nestPow_omegaN_one_opow_lt_of_cons (b : O) (bs : List O) {δ : O}
    (h : nestPow (b :: bs) (ΩN 1 ^ (δ + 1)) < psiN 2 1 0) :
    nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0 := by
  have h1 : nestPow bs (ΩN 1 ^ (δ + 1)) ≤ b + nestPow bs (ΩN 1 ^ (δ + 1)) := le_add_self
  have h2 : b + nestPow bs (ΩN 1 ^ (δ + 1)) ≤ ΩN 1 ^ (b + nestPow bs (ΩN 1 ^ (δ + 1))) :=
    Ordinal.right_le_opow _ (big (omegaN_succ_E 0))
  exact (h1.trans h2).trans_lt h

private theorem opow_mul_left_add_one {a b : O} : a * a ^ b = a ^ ((1 : O) + b) := by
  calc a * a ^ b = a ^ (1 : O) * a ^ b := by rw [Ordinal.opow_one]
    _ = a ^ ((1 : O) + b) := (Ordinal.opow_add ..).symm

/-- **Base (`cs = []`) multiplicative `GenHull` remainder law across every `psiN 2 1`-gap:**
for every `u < thetaPsi21` (`B := psiN 2 1 u`), every `η : O` with `ω ^ η < nextEps B` and
(`u = 0 ∨ B ≤ ω ^ η`), every `bs : List O`, `δ : O` with `nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0`,
and every `y ∈ GenHull [baseN 2] (fsN 2 0) a` (`E a`, `a < ΩN 1`),
`y % (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < ω ^ η * nestPow bs (ΩN 1 ^ δ * a)`. -/
theorem mod_mul_nestPow_lt {u η : O} (hu : u < thetaPsi21)
    (hγ_lt : ω ^ η < nextEps (psiN 2 1 u))
    (hγ_ge : u = 0 ∨ psiN 2 1 u ≤ ω ^ η)
    (bs : List O) {δ a y : O}
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (ha : E a) (ha_lt : a < ΩN 1)
    (hy : GenHull [baseN 2] (fsN 2 0) a y) :
    y % (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) <
      ω ^ η * nestPow bs (ΩN 1 ^ δ * a) := by
  set B : O := psiN 2 1 u
  set γ : O := ω ^ η
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  set Ma : O := nestPow bs (ΩN 1 ^ δ * a)
  obtain ⟨ξM, hξM1, hMeq⟩ := nestPow_omega0_opow_succ bs δ
  obtain ⟨ξMa, hξMa1, hMaeq⟩ := nestPow_omega0_opow_of_E bs δ ha
  change M = ω ^ ξM at hMeq
  change Ma = ω ^ ξMa at hMaeq
  have hγM_eq : γ * M = ω ^ (η + ξM) := by rw [hMeq, ← Ordinal.opow_add]
  have hγMa_eq : γ * Ma = ω ^ (η + ξMa) := by rw [hMaeq, ← Ordinal.opow_add]
  have hγMa_pos : (0 : O) < γ * Ma := by rw [hγMa_eq]; exact Ordinal.opow_pos _ omega0_pos
  have hMa_lt_M : Ma < M := by
    refine (nestPow_isNormal_loc bs).strictMono ?_
    rw [Ordinal.opow_add, Ordinal.opow_one]
    exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono ha_lt
  have hγMa_lt_γM : γ * Ma < γ * M :=
    (isNormal_mul_right (Ordinal.opow_pos η omega0_pos)).strictMono hMa_lt_M
  have hM_lt_nextEps : M < nextEps B :=
    (hM_lt.trans_le (psiN_two_one_mono (zero_le (a := u)))).trans (lt_nextEps B)
  have hγM_lt_nextEps : γ * M < nextEps B := mul_lt_of_E (nextEps_E B) hγ_lt hM_lt_nextEps
  have hγM_lt_Ω2 : γ * M < ΩN 2 :=
    hγM_lt_nextEps.trans ((nextEps_psiN_two_one_lt_theta hu).trans thetaPsi21_lt_omegaN_two)
  induction hy with
  | @old z hz =>
    have hz_lt_Ma : z < Ma := by
      have h1 : a ≤ ΩN 1 ^ δ * a := by
        simpa [one_mul] using mul_le_mul_left (one_le_of_pos_loc (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))) a
      have h2 : ΩN 1 ^ δ * a ≤ Ma := by
        clear hMeq hMaeq hγM_eq hγMa_eq hγMa_pos hMa_lt_M hγMa_lt_γM hM_lt_nextEps hγM_lt_nextEps hγM_lt_Ω2 hM_lt
        induction bs with
        | nil => exact le_rfl
        | cons b bs ih =>
          exact ih.trans (le_add_self.trans (Ordinal.right_le_opow _ (big (omegaN_succ_E 0))))
      exact hz.trans_le (h1.trans h2)
    have hz_lt_γMa : z < γ * Ma := by
      calc z < Ma := hz_lt_Ma
        _ = 1 * Ma := (one_mul Ma).symm
        _ ≤ γ * Ma := mul_le_mul_left (one_le_of_pos_loc (Ordinal.opow_pos η omega0_pos)) Ma
    rw [Ordinal.mod_eq_of_lt (hz_lt_γMa.trans hγMa_lt_γM)]
    exact hz_lt_γMa
  | @c c hc =>
    have hc_eq : c = ΩN 2 := by simp only [List.mem_singleton, baseN] at hc; exact hc
    rw [hc_eq, hγM_eq]
    have hdvd : ω ^ (η + ξM) ∣ ΩN 2 := omega0_opow_dvd_of_E_gt (omegaN_succ_E 1) (by rwa [← hγM_eq])
    rw [Ordinal.mod_eq_zero_of_dvd hdvd]
    exact hγMa_pos
  | @add x y _ _ ihx ihy =>
    rw [hγM_eq, add_mod_omega0_opow_loc]
    rw [← hγM_eq]
    split_ifs
    · rw [hγMa_eq]
      exact Ordinal.isPrincipal_add_omega0_opow (η + ξMa) (by rwa [← hγMa_eq]) (by rwa [← hγMa_eq])
    · exact ihy
  | @exp x hx _ =>
    rcases le_or_gt (η + ξM) x with hle | hlt
    · rw [hγM_eq]
      have hdvd : ω ^ (η + ξM) ∣ ω ^ x := by
        refine ⟨ω ^ (x - (η + ξM)), ?_⟩
        rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hle]
      rw [Ordinal.mod_eq_zero_of_dvd hdvd]
      exact hγMa_pos
    · rw [hγM_eq, Ordinal.mod_eq_of_lt ((isNormal_opow one_lt_omega0).strictMono hlt), hγMa_eq]
      refine (isNormal_opow one_lt_omega0).strictMono ?_
      -- Case-split on `bs` to reduce `x < η + ξM` to `x < η + ξMa`
      cases bs with
      | nil =>
        have hξM_eq : ξM = ΩN 1 * δ + ΩN 1 := by
          have h1 : ω ^ ξM = ω ^ (ΩN 1 * δ + ΩN 1) := by
            calc ω ^ ξM = ΩN 1 ^ (δ + 1) := hMeq.symm
              _ = (ω ^ ΩN 1) ^ (δ + 1) := by rw [omegaN_succ_E 0]
              _ = ω ^ (ΩN 1 * (δ + 1)) := (Ordinal.opow_mul ..).symm
              _ = ω ^ (ΩN 1 * δ + ΩN 1) := by rw [mul_add, mul_one]
          exact (isNormal_opow one_lt_omega0).strictMono.injective h1
        have hξMa_eq : ξMa = ΩN 1 * δ + a := by
          have h1 : ω ^ ξMa = ω ^ (ΩN 1 * δ + a) := by
            calc ω ^ ξMa = ΩN 1 ^ δ * a := hMaeq.symm
              _ = (ω ^ ΩN 1) ^ δ * ω ^ a := by rw [omegaN_succ_E 0, ha]
              _ = ω ^ (ΩN 1 * δ) * ω ^ a := by rw [← Ordinal.opow_mul]
              _ = ω ^ (ΩN 1 * δ + a) := (Ordinal.opow_add ..).symm
          exact (isNormal_opow one_lt_omega0).strictMono.injective h1
        rw [hξM_eq, ← add_assoc] at hlt
        rw [hξMa_eq, ← add_assoc]
        have hx_le : x ≤ (η + ΩN 1 * δ) + x % ΩN 1 := by
          have hlt' : x < (η + ΩN 1 * δ) + ω ^ (ΩN 1) := by rwa [omegaN_succ_E 0]
          simpa [omegaN_succ_E 0] using le_add_mod_omega0_opow_loc (ΩN 1) hlt'
        exact hx_le.trans_lt ((isNormal_add_right _).strictMono
          (mod_omegaN_lt (N := 2) (k := 0) (by omega) ha ha_lt hx))
      | cons b bs' =>
        cases bs' with
        | nil =>
          have hξM_eq : ξM = ΩN 1 * b + ΩN 1 ^ ((1 + δ) + 1) := by
            have h1 : ω ^ ξM = ω ^ (ΩN 1 * b + ΩN 1 ^ ((1 + δ) + 1)) := by
              calc ω ^ ξM = ΩN 1 ^ (b + ΩN 1 ^ (δ + 1)) := hMeq.symm
                _ = (ω ^ ΩN 1) ^ (b + ΩN 1 ^ (δ + 1)) := by rw [omegaN_succ_E 0]
                _ = ω ^ (ΩN 1 * (b + ΩN 1 ^ (δ + 1))) := (Ordinal.opow_mul ..).symm
                _ = ω ^ (ΩN 1 * b + ΩN 1 * ΩN 1 ^ (δ + 1)) := by rw [mul_add]
                _ = ω ^ (ΩN 1 * b + ΩN 1 ^ ((1 + δ) + 1)) := by rw [opow_mul_left_add_one, add_assoc]
            exact (isNormal_opow one_lt_omega0).strictMono.injective h1
          have hξMa_eq : ξMa = ΩN 1 * b + ΩN 1 ^ (1 + δ) * a := by
            have h1 : ω ^ ξMa = ω ^ (ΩN 1 * b + ΩN 1 ^ (1 + δ) * a) := by
              calc ω ^ ξMa = ΩN 1 ^ (b + ΩN 1 ^ δ * a) := hMaeq.symm
                _ = (ω ^ ΩN 1) ^ (b + ΩN 1 ^ δ * a) := by rw [omegaN_succ_E 0]
                _ = ω ^ (ΩN 1 * (b + ΩN 1 ^ δ * a)) := (Ordinal.opow_mul ..).symm
                _ = ω ^ (ΩN 1 * b + ΩN 1 * (ΩN 1 ^ δ * a)) := by rw [mul_add]
                _ = ω ^ (ΩN 1 * b + ΩN 1 ^ (1 + δ) * a) := by rw [← mul_assoc, opow_mul_left_add_one]
            exact (isNormal_opow one_lt_omega0).strictMono.injective h1
          rw [hξM_eq, ← add_assoc] at hlt
          rw [hξMa_eq, ← add_assoc]
          have hpow_lt : ΩN 1 ^ ((1 + δ) + 1) < psiN 2 1 0 := by
            have hδ_lt : δ < psiN 2 1 0 :=
              ((Ordinal.right_le_opow δ (big (omegaN_succ_E 0))).trans
                (Ordinal.opow_le_opow_right (ep (omegaN_succ_E 0)) (lt_add_one δ).le)).trans_lt
                (nestPow_omegaN_one_opow_lt_of_cons b [] hM_lt)
            have h1δ1 : (1 + δ) + 1 < psiN 2 1 0 :=
              plus (psiN_E 2 1 0) (plus (psiN_E 2 1 0) (big (psiN_E 2 1 0)) hδ_lt) (big (psiN_E 2 1 0))
            exact opow_lt_of_E (psiN_E 2 1 0) (omegaN_succ_E 0)
              (by simpa [baseN] using (psiN_spec 2 1 0).1) h1δ1
          have hx_le : x ≤ (η + ΩN 1 * b) + x % ΩN 1 ^ ((1 + δ) + 1) := by
            obtain ⟨ζ, _, hζ⟩ := nestPow_omega0_opow_succ [] (1 + δ)
            change ΩN 1 ^ ((1 + δ) + 1) = ω ^ ζ at hζ
            have hlt' : x < (η + ΩN 1 * b) + ω ^ ζ := by rwa [← hζ]
            have hle' := le_add_mod_omega0_opow_loc ζ hlt'
            rwa [← hζ] at hle'
          have hmod : x % ΩN 1 ^ ((1 + δ) + 1) < ΩN 1 ^ (1 + δ) * a := by
            simpa [nestPow] using mod_nestPow_lt [] hpow_lt ha ha_lt hx
          exact hx_le.trans_lt ((isNormal_add_right _).strictMono hmod)
        | cons b' bs'' =>
          set M' : O := nestPow (b' :: bs'') (ΩN 1 ^ (δ + 1))
          set Ma' : O := nestPow (b' :: bs'') (ΩN 1 ^ δ * a)
          obtain ⟨ζM, hζM1, hζMeq⟩ := nestPow_omega0_opow_succ bs'' δ
          obtain ⟨ζMa, hζMa1, hζMaeq⟩ := nestPow_omega0_opow_of_E bs'' δ ha
          have hmulM : ΩN 1 * M' = M' := by
            calc ΩN 1 * M'
                = ΩN 1 * ΩN 1 ^ (b' + nestPow bs'' (ΩN 1 ^ (δ + 1))) := rfl
              _ = ΩN 1 ^ ((1 : O) + (b' + nestPow bs'' (ΩN 1 ^ (δ + 1)))) := opow_mul_left_add_one
              _ = ΩN 1 ^ (b' + nestPow bs'' (ΩN 1 ^ (δ + 1))) := by
                    rw [hζMeq, one_add_add_omega0_opow b' hζM1]
          have hmulMa : ΩN 1 * Ma' = Ma' := by
            calc ΩN 1 * Ma'
                = ΩN 1 * ΩN 1 ^ (b' + nestPow bs'' (ΩN 1 ^ δ * a)) := rfl
              _ = ΩN 1 ^ ((1 : O) + (b' + nestPow bs'' (ΩN 1 ^ δ * a))) := opow_mul_left_add_one
              _ = ΩN 1 ^ (b' + nestPow bs'' (ΩN 1 ^ δ * a)) := by
                    rw [hζMaeq, one_add_add_omega0_opow b' hζMa1]
          have hξM_eq : ξM = ΩN 1 * b + M' := by
            have h1 : ω ^ ξM = ω ^ (ΩN 1 * b + M') := by
              calc ω ^ ξM = ΩN 1 ^ (b + M') := hMeq.symm
                _ = (ω ^ ΩN 1) ^ (b + M') := by rw [omegaN_succ_E 0]
                _ = ω ^ (ΩN 1 * (b + M')) := (Ordinal.opow_mul ..).symm
                _ = ω ^ (ΩN 1 * b + ΩN 1 * M') := by rw [mul_add]
                _ = ω ^ (ΩN 1 * b + M') := by rw [hmulM]
            exact (isNormal_opow one_lt_omega0).strictMono.injective h1
          have hξMa_eq : ξMa = ΩN 1 * b + Ma' := by
            have h1 : ω ^ ξMa = ω ^ (ΩN 1 * b + Ma') := by
              calc ω ^ ξMa = ΩN 1 ^ (b + Ma') := hMaeq.symm
                _ = (ω ^ ΩN 1) ^ (b + Ma') := by rw [omegaN_succ_E 0]
                _ = ω ^ (ΩN 1 * (b + Ma')) := (Ordinal.opow_mul ..).symm
                _ = ω ^ (ΩN 1 * b + ΩN 1 * Ma') := by rw [mul_add]
                _ = ω ^ (ΩN 1 * b + Ma') := by rw [hmulMa]
            exact (isNormal_opow one_lt_omega0).strictMono.injective h1
          rw [hξM_eq, ← add_assoc] at hlt
          rw [hξMa_eq, ← add_assoc]
          obtain ⟨ζM', _, hζM'eq⟩ := nestPow_omega0_opow_succ (b' :: bs'') δ
          change M' = ω ^ ζM' at hζM'eq
          have hx_le : x ≤ (η + ΩN 1 * b) + x % M' := by
            have hlt' : x < (η + ΩN 1 * b) + ω ^ ζM' := by rwa [← hζM'eq]
            have hle' := le_add_mod_omega0_opow_loc ζM' hlt'
            rwa [← hζM'eq] at hle'
          have hM'_lt : M' < psiN 2 1 0 := nestPow_omegaN_one_opow_lt_of_cons b (b' :: bs'') hM_lt
          have hmod : x % M' < Ma' := mod_nestPow_lt (b' :: bs'') hM'_lt ha ha_lt hx
          exact hx_le.trans_lt ((isNormal_add_right _).strictMono hmod)
  | @app f v hgf hv _ =>
    have hf_eq : f = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hf_eq]
    rcases psiN_two_one_le_or_gt_nextEps hu v with hle | hgt
    · rcases hγ_ge with rfl | hBγ
      · have hv_eq : psiN 2 1 v = psiN 2 1 0 :=
          le_antisymm hle (psiN_two_one_mono (zero_le (a := v)))
        rw [hv_eq]
        rcases lt_or_ge (γ * M) (psiN 2 1 0) with hlt | hge
        · rw [hγM_eq]
          have hdvd : ω ^ (η + ξM) ∣ psiN 2 1 0 :=
            omega0_opow_dvd_of_E_gt (psiN_E 2 1 0) (by rwa [← hγM_eq])
          rw [Ordinal.mod_eq_zero_of_dvd hdvd]
          exact hγMa_pos
        · have hB_le_γ : psiN 2 1 0 ≤ γ := by
            by_contra hltγ
            push Not at hltγ
            exact hge.not_gt (mul_lt_of_E (psiN_E 2 1 0) hltγ hM_lt)
          have h1_lt_Ma : (1 : O) < Ma := by
            rw [hMaeq]
            exact one_lt_omega0.trans_le
              (by simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right omega0_pos hξMa1)
          have hB_lt_γMa : psiN 2 1 0 < γ * Ma := by
            calc psiN 2 1 0 ≤ γ := hB_le_γ
              _ = γ * 1 := (mul_one γ).symm
              _ < γ * Ma := (isNormal_mul_right (Ordinal.opow_pos η omega0_pos)).strictMono h1_lt_Ma
          rw [Ordinal.mod_eq_of_lt (hB_lt_γMa.trans hγMa_lt_γM)]
          exact hB_lt_γMa
      · have h1_lt_Ma : (1 : O) < Ma := by
          rw [hMaeq]
          exact one_lt_omega0.trans_le
            (by simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right omega0_pos hξMa1)
        have hlt_γMa : psiN 2 1 v < γ * Ma := by
          calc psiN 2 1 v ≤ B := hle
            _ ≤ γ := hBγ
            _ = γ * 1 := (mul_one γ).symm
            _ < γ * Ma := (isNormal_mul_right (Ordinal.opow_pos η omega0_pos)).strictMono h1_lt_Ma
        rw [Ordinal.mod_eq_of_lt (hlt_γMa.trans hγMa_lt_γM)]
        exact hlt_γMa
    · rw [hγM_eq]
      have hdvd : ω ^ (η + ξM) ∣ psiN 2 1 v :=
        omega0_opow_dvd_of_E_gt (psiN_E 2 1 v) (by rw [← hγM_eq]; exact hγM_lt_nextEps.trans hgt)
      rw [Ordinal.mod_eq_zero_of_dvd hdvd]
      exact hγMa_pos

/-- **Arbitrary-height nested-exponential `GenHull` remainder law across every `psiN 2 1`-gap:**
for every `u < thetaPsi21` (`B := psiN 2 1 u`), every `cs : List O`, every `η : O` with
`ω ^ η < nextEps B` and (`u = 0 ∨ cs ≠ [] ∨ B ≤ ω ^ η`), every `bs : List O`, `δ : O` with
`nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0` and
`nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nextEps B`, and every
`y ∈ GenHull [baseN 2] (fsN 2 0) a` (`E a`, `a < ΩN 1`),
`y % nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * a))`. -/
theorem mod_nestExp_mul_nestPow_lt {u η : O} (hu : u < thetaPsi21)
    (cs : List O)
    (hγ_lt : ω ^ η < nextEps (psiN 2 1 u))
    (hγ_ge : u = 0 ∨ cs ≠ [] ∨ psiN 2 1 u ≤ ω ^ η)
    (bs : List O) {δ a y : O}
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hN_lt : nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nextEps (psiN 2 1 u))
    (ha : E a) (ha_lt : a < ΩN 1)
    (hy : GenHull [baseN 2] (fsN 2 0) a y) :
    y % nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) <
      nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * a)) := by
  set B : O := psiN 2 1 u
  have hBE : E B := psiN_E 2 1 u
  induction cs generalizing y with
  | nil =>
    have hge' : u = 0 ∨ B ≤ ω ^ η := by
      rcases hγ_ge with h | h | h
      · exact Or.inl h
      · exact False.elim (h rfl)
      · exact Or.inr h
    exact mod_mul_nestPow_lt hu hγ_lt hge' bs hM_lt ha ha_lt hy
  | cons β cs' ih =>
    set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
    set Ma : O := nestPow bs (ΩN 1 ^ δ * a)
    set Y : O := nestExp B cs' (ω ^ η * M)
    set Ya : O := nestExp B cs' (ω ^ η * Ma)
    set N : O := B ^ (β + Y)
    set Na : O := B ^ (β + Ya)
    obtain ⟨ξM, hξM1, hMeq⟩ := nestPow_omega0_opow_succ bs δ
    obtain ⟨ξMa, hξMa1, hMaeq⟩ := nestPow_omega0_opow_of_E bs δ ha
    change M = ω ^ ξM at hMeq
    change Ma = ω ^ ξMa at hMaeq
    have hγM_eq : ω ^ η * M = ω ^ (η + ξM) := by rw [hMeq, ← Ordinal.opow_add]
    have hγMa_eq : ω ^ η * Ma = ω ^ (η + ξMa) := by rw [hMaeq, ← Ordinal.opow_add]
    have hηξM1 : (1 : O) ≤ η + ξM := hξM1.trans le_add_self
    have hηξMa1 : (1 : O) ≤ η + ξMa := hξMa1.trans le_add_self
    obtain ⟨ζY, hζY1, hYeq⟩ := nestExp_omega0_opow hBE cs' hηξM1
    obtain ⟨ζYa, hζYa1, hYaeq⟩ := nestExp_omega0_opow hBE cs' hηξMa1
    rw [← hγM_eq] at hYeq
    rw [← hγMa_eq] at hYaeq
    change Y = ω ^ ζY at hYeq
    change Ya = ω ^ ζYa at hYaeq
    have hNeq : N = ω ^ (B * (β + Y)) := by
      calc N = (ω ^ B) ^ (β + Y) := by rw [hBE]
        _ = ω ^ (B * (β + Y)) := (Ordinal.opow_mul ..).symm
    have hNaeq : Na = ω ^ (B * (β + Ya)) := by
      calc Na = (ω ^ B) ^ (β + Ya) := by rw [hBE]
        _ = ω ^ (B * (β + Ya)) := (Ordinal.opow_mul ..).symm
    have hNa_pos : (0 : O) < Na := by rw [hNaeq]; exact Ordinal.opow_pos _ omega0_pos
    have hMa_lt_M : Ma < M := by
      refine (nestPow_isNormal_loc bs).strictMono ?_
      rw [Ordinal.opow_add, Ordinal.opow_one]
      exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono ha_lt
    have hYa_lt_Y : Ya < Y :=
      (nestExp_strictMono hBE cs')
        ((isNormal_mul_right (Ordinal.opow_pos η omega0_pos)).strictMono hMa_lt_M)
    have hNa_lt_N : Na < N :=
      (isNormal_opow (big hBE)).strictMono ((isNormal_add_right β).strictMono hYa_lt_Y)
    have hY_lt_nextEps : Y < nextEps B :=
      (le_add_self.trans (Ordinal.right_le_opow (β + Y) (big hBE))).trans_lt hN_lt
    have hN_lt_Ω2 : N < ΩN 2 :=
      hN_lt.trans ((nextEps_psiN_two_one_lt_theta hu).trans thetaPsi21_lt_omegaN_two)
    have hB_lt_Na : B < Na := by
      have h1_lt_Ya : (1 : O) < Ya := by
        rw [hYaeq]
        exact one_lt_omega0.trans_le
          (by simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right omega0_pos hζYa1)
      have h1_lt_exp : (1 : O) < β + Ya := h1_lt_Ya.trans_le le_add_self
      simpa [Ordinal.opow_one] using (isNormal_opow (big hBE)).strictMono h1_lt_exp
    change y % N < Na
    induction hy with
    | @old z hz =>
      have hΩ1_lt_B : ΩN 1 < B :=
        (by simpa [baseN] using (psiN_spec 2 1 0).1 : ΩN 1 < psiN 2 1 0).trans_le
          (psiN_two_one_mono (zero_le (a := u)))
      have hz_lt_Na : z < Na := (hz.trans (ha_lt.trans hΩ1_lt_B)).trans hB_lt_Na
      rw [Ordinal.mod_eq_of_lt (hz_lt_Na.trans hNa_lt_N)]
      exact hz_lt_Na
    | @c c hc =>
      have hc_eq : c = ΩN 2 := by simp only [List.mem_singleton, baseN] at hc; exact hc
      rw [hc_eq, hNeq]
      have hdvd : ω ^ (B * (β + Y)) ∣ ΩN 2 :=
        omega0_opow_dvd_of_E_gt (omegaN_succ_E 1) (by rwa [← hNeq])
      rw [Ordinal.mod_eq_zero_of_dvd hdvd]
      exact hNa_pos
    | @add x y _ _ ihx ihy =>
      rw [hNeq, add_mod_omega0_opow_loc, ← hNeq]
      split_ifs
      · rw [hNaeq]
        exact Ordinal.isPrincipal_add_omega0_opow (B * (β + Ya))
          (by rwa [← hNaeq]) (by rwa [← hNaeq])
      · exact ihy
    | @exp x hx _ =>
      rcases le_or_gt (B * (β + Y)) x with hle | hlt
      · rw [hNeq]
        have hdvd : ω ^ (B * (β + Y)) ∣ ω ^ x := by
          refine ⟨ω ^ (x - B * (β + Y)), ?_⟩
          rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hle]
        rw [Ordinal.mod_eq_zero_of_dvd hdvd]
        exact hNa_pos
      · rw [hNeq, Ordinal.mod_eq_of_lt ((isNormal_opow one_lt_omega0).strictMono hlt), hNaeq]
        refine (isNormal_opow one_lt_omega0).strictMono ?_
        rw [mul_add] at hlt ⊢
        cases cs' with
        | nil =>
          change x < B * β + B * (ω ^ η * M) at hlt
          change x < B * β + B * (ω ^ η * Ma)
          have hBγ_eq : B * ω ^ η = ω ^ (B + η) := by
            conv_lhs => rw [← hBE]
            rw [← Ordinal.opow_add]
          rw [← mul_assoc, hBγ_eq] at hlt ⊢
          have hBγ_lt : ω ^ (B + η) < nextEps B := by
            rw [← hBγ_eq]; exact mul_lt_of_E (nextEps_E B) (lt_nextEps B) hγ_lt
          have hB_le_Bγ : B ≤ ω ^ (B + η) := by
            rw [← hBγ_eq]
            simpa [mul_one] using mul_le_mul_right (one_le_of_pos_loc (Ordinal.opow_pos η omega0_pos)) B
          have hx_le : x ≤ B * β + x % (ω ^ (B + η) * M) := by
            have heq : ω ^ (B + η) * M = ω ^ ((B + η) + ξM) := by rw [hMeq, ← Ordinal.opow_add]
            have hlt' : x < B * β + ω ^ ((B + η) + ξM) := by rwa [← heq]
            simpa [← heq] using le_add_mod_omega0_opow_loc ((B + η) + ξM) hlt'
          have hmod := mod_mul_nestPow_lt hu hBγ_lt (Or.inr hB_le_Bγ) bs hM_lt ha ha_lt hx
          exact hx_le.trans_lt ((isNormal_add_right _).strictMono hmod)
        | cons β' cs'' =>
          obtain ⟨ζZ, hζZ1, hZeq⟩ := nestExp_omega0_opow hBE cs'' hηξM1
          obtain ⟨ζZa, hζZa1, hZaeq⟩ := nestExp_omega0_opow hBE cs'' hηξMa1
          rw [← hγM_eq] at hZeq
          rw [← hγMa_eq] at hZaeq
          have hmulY : B * Y = Y := by
            calc B * Y = B * B ^ (β' + nestExp B cs'' (ω ^ η * M)) := rfl
              _ = B ^ ((1 : O) + (β' + nestExp B cs'' (ω ^ η * M))) := opow_mul_left_add_one
              _ = B ^ (β' + nestExp B cs'' (ω ^ η * M)) := by
                    rw [hZeq, one_add_add_omega0_opow β' hζZ1]
          have hmulYa : B * Ya = Ya := by
            calc B * Ya = B * B ^ (β' + nestExp B cs'' (ω ^ η * Ma)) := rfl
              _ = B ^ ((1 : O) + (β' + nestExp B cs'' (ω ^ η * Ma))) := opow_mul_left_add_one
              _ = B ^ (β' + nestExp B cs'' (ω ^ η * Ma)) := by
                    rw [hZaeq, one_add_add_omega0_opow β' hζZa1]
          rw [hmulY] at hlt
          rw [hmulYa]
          have hx_le : x ≤ B * β + x % Y := by
            have hlt' : x < B * β + ω ^ ζY := by rwa [← hYeq]
            have hle' := le_add_mod_omega0_opow_loc ζY hlt'
            rwa [← hYeq] at hle'
          have hmod : x % Y < Ya :=
            ih hx (Or.inr (Or.inl (List.cons_ne_nil β' cs''))) hY_lt_nextEps
          exact hx_le.trans_lt ((isNormal_add_right _).strictMono hmod)
    | @app f v hgf hv _ =>
      have hf_eq : f = psiN 2 1 := by
        simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
      rw [hf_eq]
      rcases psiN_two_one_le_or_gt_nextEps hu v with hle | hgt
      · have hlt_Na : psiN 2 1 v < Na := hle.trans_lt hB_lt_Na
        rw [Ordinal.mod_eq_of_lt (hlt_Na.trans hNa_lt_N)]
        exact hlt_Na
      · rw [hNeq]
        have hdvd : ω ^ (B * (β + Y)) ∣ psiN 2 1 v :=
          omega0_opow_dvd_of_E_gt (psiN_E 2 1 v) (by rw [← hNeq]; exact hN_lt.trans hgt)
        rw [Ordinal.mod_eq_zero_of_dvd hdvd]
        exact hNa_pos

/-- **`nextRef` floor-join diagonalization for `α + nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1)))`:**
for every `u < thetaPsi21`, `cs : List O`, `η : O`, `bs : List O`, `δ : O`, `α : O`,
`s ∈ [ΩN 1, ΩN 2)`, and floor `p : O`, if `nextRef (α + nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q))) s ≤ f q`
for all `q ∈ [p, ΩN 1)`, then
`nextRef (α + nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1)))) s ≤ floorJoin 2 0 p f`. -/
theorem nextRef_add_nestExp_mul_nestPow_le_floorJoin
    {u η α p s : O} {f : O → O} (hu : u < thetaPsi21)
    (cs : List O)
    (hγ_lt : ω ^ η < nextEps (psiN 2 1 u))
    (hγ_ge : u = 0 ∨ cs ≠ [] ∨ psiN 2 1 u ≤ ω ^ η)
    (bs : List O) {δ : O}
    (hM_lt : nestPow bs (ΩN 1 ^ (δ + 1)) < psiN 2 1 0)
    (hN_lt : nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nextEps (psiN 2 1 u))
    (hαN : α + nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < thetaPsi21)
    (hs_ge : ΩN 1 ≤ s) (hs_lt : s < ΩN 2)
    (hf : ∀ q, p ≤ q → q < ΩN 1 →
      nextRef (α + nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q))) s ≤ f q) :
    nextRef (α + nestExp (psiN 2 1 u) cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1)))) s ≤
      floorJoin 2 0 p f := by
  set B : O := psiN 2 1 u
  have hBE : E B := psiN_E 2 1 u
  set M : O := nestPow bs (ΩN 1 ^ (δ + 1))
  set N : O := nestExp B cs (ω ^ η * M)
  have hspec := nextRef_spec_all (α + N) hs_lt
  obtain ⟨ξM, hξM1, hMeq⟩ := nestPow_omega0_opow_succ bs δ
  change M = ω ^ ξM at hMeq
  have hγM_eq : ω ^ η * M = ω ^ (η + ξM) := by rw [hMeq, ← Ordinal.opow_add]
  obtain ⟨ζN, _, hNeq⟩ := nestExp_omega0_opow hBE cs (hξM1.trans le_add_self)
  rw [← hγM_eq] at hNeq
  change N = ω ^ ζN at hNeq
  refine le_floorJoin ⟨hspec.2.1, fun a ea pa ha_lt z hz hc => ?_⟩
  suffices h : ∃ q, p ≤ q ∧ q < a ∧
      z < nextRef (α + nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q))) s by
    obtain ⟨q, hpq, hqa, hzq⟩ := h
    exact ⟨q, hqa, hzq.trans_le (hf q hpq (hqa.trans ha_lt))⟩
  have hmono_q : Monotone (fun q => α + nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q))) := by
    intro q₁ q₂ hq
    exact add_le_add le_rfl ((nestExp_strictMono hBE cs).monotone
      (mul_le_mul_right ((nestPow_isNormal_loc bs).monotone (mul_le_mul_right hq _)) _))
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
      (hxq.trans_le (nextRef_mono_left_all hs_lt (hmono_q (le_max_left _ _))))
      (hyq.trans_le (nextRef_mono_left_all hs_lt (hmono_q (le_max_right _ _))))
  | @exp x _ ihx =>
    obtain ⟨q, hpq, hqa, hxq⟩ := ihx ((Ordinal.right_le_opow x one_lt_omega0).trans_lt hz)
    exact ⟨q, hpq, hqa, pow (nextRef_E_all _ hs_lt) hxq⟩
  | @app g v hgf hv _ =>
    have hg_eq : g = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hgf; exact hgf
    rw [hg_eq] at hz ⊢
    rcases le_or_gt (psiN 2 1 v) s with hle | hgt
    · exact ⟨p, le_rfl, pa, hle.trans_lt (nextRef_spec_all _ hs_lt).1⟩
    · have hv_lt : v < α + N := by
        by_contra hge
        push Not at hge
        exact hz.not_ge (nextRef_le hgt ((psiN_spec 2 1 v).2.2.down hge))
      have hv_le : v ≤ α + v % N := by
        have hlt' : v < α + ω ^ ζN := by rwa [← hNeq]
        simpa [← hNeq] using le_add_mod_omega0_opow_loc ζN hlt'
      have hmod : v % N < nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * a)) :=
        mod_nestExp_mul_nestPow_lt hu cs hγ_lt hγ_ge bs hM_lt hN_lt ea ha_lt hv
      have ha_lim : Order.IsSuccLimit a := by
        have h1 : (0 : O) < a := ep ea
        refine ⟨not_isMin_of_lt h1, fun x hx => ?_⟩
        exact hx.2 (Order.lt_add_one_iff.mpr le_rfl) (plus ea hx.lt (big ea))
      have hnorm : Order.IsNormal (fun q => nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q))) :=
        ((nestExp_isNormal hBE cs).comp (isNormal_mul_right (Ordinal.opow_pos η omega0_pos))).comp
          ((nestPow_isNormal_loc bs).comp
            (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))))
      rw [hnorm.apply_of_isSuccLimit ha_lim] at hmod
      obtain ⟨⟨q₀, hq₀a⟩, hq₀⟩ := Ordinal.lt_iSup_iff.mp hmod
      let q : O := max p q₀
      have hqa : q < a := max_lt pa hq₀a
      have hv_lt_q : v < α + nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q)) :=
        hv_le.trans_lt ((isNormal_add_right α).strictMono
          (hq₀.trans_le (hnorm.monotone (le_max_right p q₀))))
      have hq_theta : α + nestExp B cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q)) < thetaPsi21 := by
        have hq_lt_M : nestPow bs (ΩN 1 ^ δ * q) < M := by
          refine (nestPow_isNormal_loc bs).strictMono ?_
          rw [Ordinal.opow_add, Ordinal.opow_one]
          exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono
            (hqa.trans ha_lt)
        exact ((isNormal_add_right α).strictMono
          ((nestExp_strictMono hBE cs)
            ((isNormal_mul_right (Ordinal.opow_pos η omega0_pos)).strictMono hq_lt_M))).trans hαN
      exact ⟨q, le_max_left p q₀, hqa,
        psiN_two_one_lt_nextRef_of_lt hv_lt_q hq_theta hs_ge hs_lt⟩

end NestedExpGenHull

/-! ## Section 3: Uniform All-Level (`m : ℕ`) Pure Level-1 Exponential-Tower Combinators
Reaching `psiN 2 1 (nextEps (psiN 2 1 0))` in `sValAt p` -/

section UniformExpTowerCombinators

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

/-- Local base `B := psiN 2 1 0`. -/
private noncomputable abbrev B0 : O := psiN 2 1 0

private theorem B0_E : E B0 := psiN_E 2 1 0

private theorem omegaN_one_lt_B0 : ΩN 1 < B0 := by
  simpa [B0, baseN] using (psiN_spec 2 1 0).1

/-- Uniform `m`-th order base-`B0` exponential reflection-jump predicate on `Op (m + 2)`:
- `m = 0`: `RefFamJump 0 δ H`.
- `m + 1`: `H` maps `RefExpJump m (B0 ^ β) F` (`β < nextEps B0`) to
  `RefExpJump m (B0 ^ (β + δ)) (H · F)`. -/
def RefExpJump : (m : ℕ) → O → Fam (Op (m + 2)) → Prop
  | 0, δ, H => RefFamJump 0 δ H
  | m + 1, δ, H =>
      ∀ β < nextEps B0, ∀ F : Fam (Op (m + 2)),
        RefExpJump m (B0 ^ β) F →
        RefExpJump m (B0 ^ (β + δ)) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)

/-- `γ`-scaled `Ω₁`-tower reflection-jump predicate at base-`B0` level `m` and `Ω₁`-order `k`:
- `k = 0`: `RefExpJump m (γ * δ) H`.
- `k + 1`: `H` maps `RefExpMulJump m γ k (ΩN 1 ^ β) F` (`β < B0`) to
  `RefExpMulJump m γ k (ΩN 1 ^ (β + δ)) (H · F)`. -/
def RefExpMulJump (m : ℕ) (γ : O) : (k : ℕ) → O → Fam (Op (m + k + 2)) → Prop
  | 0, δ, H => RefExpJump m (γ * δ) H
  | k + 1, δ, H =>
      ∀ β < B0, ∀ F : Fam (Op (m + k + 2)),
        RefExpMulJump m γ k (ΩN 1 ^ β) F →
        RefExpMulJump m γ k (ΩN 1 ^ (β + δ)) (fun g => ∃ h f, H h ∧ F f ∧ g = h f)

private theorem refExpJump_project :
    ∀ {m : ℕ} {δ : O} {F G : Fam (Op (m + 2))},
      RefExpJump m δ F →
      (∀ g, G g → ∃ f, F f ∧ OpLe (m + 2) f g) →
      RefExpJump m δ G
  | 0, δ, F, G, hF, hdom => by
      intro α hα A hA
      refine hasRefFamJump_project (hF α hα A hA) ?_
      rintro _ ⟨g, a, hg, ha, rfl⟩
      obtain ⟨f, hf, hfg⟩ := hdom g hg
      exact ⟨f a, ⟨f, a, hf, ha, rfl⟩, hfg a⟩
  | m + 1, δ, F, G, hF, hdom => by
      intro β hβ A hA
      refine refExpJump_project (hF β hβ A hA) ?_
      rintro _ ⟨g, a, hg, ha, rfl⟩
      obtain ⟨f, hf, hfg⟩ := hdom g hg
      exact ⟨f a, ⟨f, a, hf, ha, rfl⟩, hfg a⟩

private theorem refExpJump_subset {m : ℕ} {δ : O} {F G : Fam (Op (m + 2))}
    (hF : RefExpJump m δ F) (hsub : ∀ g, G g → F g) : RefExpJump m δ G :=
  refExpJump_project hF fun g hg => ⟨g, hsub g hg, opLe_refl_loc (m + 2) g⟩

private theorem refExpMulJump_project :
    ∀ {m k : ℕ} {γ δ : O} {F G : Fam (Op (m + k + 2))},
      RefExpMulJump m γ k δ F →
      (∀ g, G g → ∃ f, F f ∧ OpLe (m + k + 2) f g) →
      RefExpMulJump m γ k δ G
  | m, 0, γ, δ, F, G, hF, hdom => refExpJump_project hF hdom
  | m, k + 1, γ, δ, F, G, hF, hdom => by
      intro β hβ A hA
      refine refExpMulJump_project (hF β hβ A hA) ?_
      rintro _ ⟨g, a, hg, ha, rfl⟩
      obtain ⟨f, hf, hfg⟩ := hdom g hg
      exact ⟨f a, ⟨f, a, hf, ha, rfl⟩, hfg a⟩

private theorem refExpMulJump_subset {m k : ℕ} {γ δ : O} {F G : Fam (Op (m + k + 2))}
    (hF : RefExpMulJump m γ k δ F) (hsub : ∀ g, G g → F g) : RefExpMulJump m γ k δ G :=
  refExpMulJump_project hF fun g hg => ⟨g, hsub g hg, opLe_refl_loc (m + k + 2) g⟩

private theorem refExpJump_limit_Iio :
    ∀ (m : ℕ) {q : O}, Order.IsSuccLimit q →
      ∀ {u : O → O}, Order.IsNormal u →
      ∀ {F : Fam (Op (m + 2))},
      u q < nextEps B0 →
      (∀ r < q, RefExpJump m (u r) F) →
      RefExpJump m (u q) F
  | 0, q, hlim, u, hu_norm, F, _, hF => by
      intro α hα A hA
      have hnorm : Order.IsNormal (fun r => α + u r) :=
        (isNormal_add_right α).comp hu_norm
      refine hasRefFamJump_limit_Iio hlim hnorm hα fun r hr => ?_
      have hαr : α + u r < thetaPsi21 :=
        ((isNormal_add_right α).strictMono (hu_norm.strictMono hr)).trans hα
      exact hF r hr α hαr A hA
  | m + 1, q, hlim, u, hu_norm, H, huq, hH => by
      intro β hβ F hF
      have hnorm : Order.IsNormal (fun r => B0 ^ (β + u r)) :=
        ((isNormal_opow (big B0_E)).comp (isNormal_add_right β)).comp hu_norm
      have hlt : B0 ^ (β + u q) < nextEps B0 :=
        opow_lt_of_E (nextEps_E B0) B0_E (lt_nextEps B0) (plus (nextEps_E B0) hβ huq)
      exact refExpJump_limit_Iio m hlim hnorm hlt fun r hr => hH r hr β hβ F hF

private theorem refExpMulJump_limit_Iio :
    ∀ (m k : ℕ) {γ : O}, γ < nextEps B0 →
      ∀ {q : O}, Order.IsSuccLimit q →
      ∀ {u : O → O}, Order.IsNormal u →
      ∀ {F : Fam (Op (m + k + 2))},
      u q < B0 →
      (∀ r < q, RefExpMulJump m γ k (u r) F) →
      RefExpMulJump m γ k (u q) F
  | m, 0, γ, hγ, q, hlim, u, hu_norm, F, huq, hF => by
      rcases eq_or_ne γ 0 with rfl | hγ0
      · obtain ⟨r, hr⟩ : ∃ r, r < q := ⟨0, Order.IsSuccLimit.pos hlim⟩
        change RefExpJump m (0 * u q) F
        have hr' : RefExpJump m (0 * u r) F := hF r hr
        rw [zero_mul] at hr' ⊢
        exact hr'
      · have hnorm : Order.IsNormal (fun r => γ * u r) :=
          (isNormal_mul_right (pos_iff_ne_zero.mpr hγ0)).comp hu_norm
        have hlt : γ * u q < nextEps B0 :=
          mul_lt_of_E (nextEps_E B0) hγ (huq.trans (lt_nextEps B0))
        exact refExpJump_limit_Iio m hlim hnorm hlt fun r hr => hF r hr
  | m, k + 1, γ, hγ, q, hlim, u, hu_norm, H, huq, hH => by
      intro β hβ F hF
      have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (β + u r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp hu_norm
      have hlt : ΩN 1 ^ (β + u q) < B0 :=
        opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0 (plus B0_E hβ huq)
      exact refExpMulJump_limit_Iio m k hγ hlim hnorm hlt fun r hr => hH r hr β hβ F hF

/-- Countable supremum (`ℕ`-indexed) closure for `RefExpJump`: if `u : ℕ → O` is strictly
increasing with `⨆ k, u k < nextEps B0` (or any `u` for `m = 0`), and `G` satisfies
`RefExpJump m (u k) G` for every `k : ℕ`, then `RefExpJump m (⨆ k, u k) G`. -/
private theorem refExpJump_iSup_nat :
    ∀ (m : ℕ) {u : ℕ → O}, StrictMono u →
      (m = 0 ∨ (⨆ k : ℕ, u k) < nextEps B0) →
      ∀ {G : Fam (Op (m + 2))},
      (∀ k : ℕ, RefExpJump m (u k) G) →
      RefExpJump m (⨆ k : ℕ, u k) G
  | 0, u, hu_strict, _, G, hG => by
      intro α hα F hF p s P hs_ge hs_lt hP
      set Q : Fam (Tree (sig 1)) :=
        fun w => ∃ g T, (∃ h f, G h ∧ F f ∧ g = h f) ∧ P T ∧ w = g T
      have hQ_ge : ∀ k : ℕ, nextRef (α + u k) s ≤ strAtF 2 0 (by omega) p Q := by
        intro k
        have hk_lt : α + u k < thetaPsi21 :=
          (add_le_add le_rfl (Ordinal.le_iSup u k)).trans_lt hα
        have hstep := hG k α hk_lt F hF p s P hs_ge hs_lt hP
        exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
          (nextRef_spec_all _ hs_lt).2.1 Q).mp hstep
      set b : O := ⨆ k : ℕ, nextRef (α + u k) s
      have hstrict : StrictMono (fun k : ℕ => nextRef (α + u k) s) := by
        refine strictMono_nat_of_lt_succ fun k => ?_
        have hk1 : α + u (k + 1) < thetaPsi21 :=
          (add_le_add le_rfl (Ordinal.le_iSup u (k + 1))).trans_lt hα
        exact nextRef_strictMono_left_of_lt_theta
          ((isNormal_add_right α).strictMono (hu_strict (Nat.lt_succ_self k)))
          hk1 hs_ge hs_lt
      have hsb : s < b :=
        (nextRef_spec_all (α + u 0) hs_lt).1.trans_le
          (Ordinal.le_iSup (fun k => nextRef (α + u k) s) 0)
      have hblim : Order.IsSuccLimit b := by
        refine ⟨not_isMin_of_lt ((zero_le (a := s)).trans_lt hsb), fun x hx => ?_⟩
        obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx.lt
        exact hx.2 hk ((hstrict (Nat.lt_succ_self k)).trans_le
          (Ordinal.le_iSup (fun j => nextRef (α + u j) s) (k + 1)))
      have hbE : E b := by
        apply le_antisymm
        · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim]
          refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
          obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx
          exact (pow (nextRef_E_all (α + u k) hs_lt) hk).le.trans
            (Ordinal.le_iSup (fun j => nextRef (α + u j) s) k)
        · exact Ordinal.right_le_opow _ one_lt_omega0
      have href : GenReflect [baseN 2] (fsN 2 1) b (α + ⨆ k : ℕ, u k) := by
        rw [GenReflect]
        refine ⟨hbE, fun v hv _ x hx => ?_⟩
        have hv_sup : v < ⨆ k : ℕ, (α + u k) := by
          rwa [← Order.IsNormal.map_iSup (isNormal_add_right α) Ordinal.bddAbove_of_small]
        obtain ⟨k₁, hk₁⟩ := Ordinal.lt_iSup_iff.mp hv_sup
        obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.mp hx
        let k : ℕ := max k₁ k₂ + 1
        have hxc : x < nextRef (α + u k) s :=
          hk₂.trans (hstrict ((le_max_right k₁ k₂).trans_lt (Nat.lt_succ_self _)))
        have hcb : nextRef (α + u k) s < b :=
          (hstrict (Nat.lt_succ_self k)).trans_le
            (Ordinal.le_iSup (fun j => nextRef (α + u j) s) (k + 1))
        have hvk : v ≤ α + u k :=
          (hk₁.trans_le (add_le_add le_rfl
            (hu_strict.monotone ((le_max_left k₁ k₂).trans (Nat.le_succ _))))).le
        exact ⟨nextRef (α + u k) s, hxc, hcb,
          (nextRef_spec_all (α + u k) hs_lt).2.2.down hvk⟩
      have hle_b : nextRef (α + ⨆ k : ℕ, u k) s ≤ b := nextRef_le hsb href
      exact (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
        (nextRef_spec_all _ hs_lt).2.1 Q).mpr (hle_b.trans (Ordinal.iSup_le hQ_ge))
  | m + 1, u, hu_strict, hu_lt, G, hG => by
      have hu_sup : (⨆ k : ℕ, u k) < nextEps B0 := by
        rcases hu_lt with h | h
        · exact False.elim (Nat.succ_ne_zero m h)
        · exact h
      intro β hβ F hF
      let u' : ℕ → O := fun k => B0 ^ (β + u k)
      have hu'_strict : StrictMono u' :=
        ((isNormal_opow (big B0_E)).strictMono.comp (isNormal_add_right β).strictMono).comp hu_strict
      have hu'_sup_eq : (⨆ k : ℕ, u' k) = B0 ^ (β + ⨆ k : ℕ, u k) := by
        have hnorm : Order.IsNormal (fun x => B0 ^ (β + x)) :=
          (isNormal_opow (big B0_E)).comp (isNormal_add_right β)
        exact (Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small).symm
      have hu'_sup_lt : (⨆ k : ℕ, u' k) < nextEps B0 := by
        rw [hu'_sup_eq]
        exact opow_lt_of_E (nextEps_E B0) B0_E (lt_nextEps B0) (plus (nextEps_E B0) hβ hu_sup)
      rw [← hu'_sup_eq]
      exact refExpJump_iSup_nat m hu'_strict (Or.inr hu'_sup_lt) fun k => hG k β hβ F hF

/-- **Uniform nested-exponential + nested-`Ω₁`-power `.ask 0` diagonalization for `RefExpJump`:**
for every `m : ℕ`, `cs : List O`, `η : O` with `ω ^ η < nextEps B0`, `bs : List O`, `δ : O`
with `nestPow bs (ΩN 1 ^ (δ + 1)) < B0` and
`nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nextEps B0`,
any `V : Fam (Tree (sig 0) → Op (m + 2))` whose `q`-branches satisfy
`RefExpJump m (nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q)))` lifts to
`RefExpJump m (nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))))` on `askOpFam (m + 1) V`. -/
theorem refExpJump_askOp_nest :
    ∀ (m : ℕ) (cs : List O) {η : O} (bs : List O) {δ : O}
      (V : Fam (Tree (sig 0) → Op (m + 2))),
      ω ^ η < nextEps B0 →
      nestPow bs (ΩN 1 ^ (δ + 1)) < B0 →
      nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nextEps B0 →
      (∀ q < ΩN 1, RefExpJump m (nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q)))
        (branchOpFam (m + 1) V q)) →
      RefExpJump m (nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))))
        (askOpFam (m + 1) V)
  | 0, cs, η, bs, δ, V, hγ_lt, hM_lt, hN_lt, hV => by
      intro α hαN F hF p s P hs_ge hs_lt hP
      let G : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
        fun g => ∃ u f T, V u ∧ F f ∧ P T ∧
          g = fun w => u (cast (newSlot_get (sig 0)) w) f T
      have h0_theta : (0 : O) < thetaPsi21 :=
        (ep B0_E).trans psiN_two_one_zero_lt_theta
      have hle : nextRef (α + nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1)))) s ≤
          floorJoin 2 0 p (fun q => strAtF 2 0 (by omega) q (branchFam G q)) := by
        refine nextRef_add_nestExp_mul_nestPow_le_floorJoin h0_theta cs hγ_lt (Or.inl rfl)
          bs hM_lt hN_lt hαN hs_ge hs_lt fun q hpq hq => ?_
        have hq_lt : ΩN 1 ^ δ * q < ΩN 1 ^ (δ + 1) := by
          rw [Ordinal.opow_add, Ordinal.opow_one]
          exact (isNormal_mul_right (Ordinal.opow_pos δ (ep (omegaN_succ_E 0)))).strictMono hq
        have hαq : α + nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q)) < thetaPsi21 :=
          ((isNormal_add_right α).strictMono
            ((nestExp_strictMono B0_E cs)
              ((isNormal_mul_right (Ordinal.opow_pos η omega0_pos)).strictMono
                ((nestPow_isNormal_loc bs).strictMono hq_lt)))).trans hαN
        have hPq : MultiStrongKF 2 0 (by omega) q s P := multiStrongKF_weaken hP hpq le_rfl
        have hbrV := hV q hq α hαq F hF q s P hs_ge hs_lt hPq
        have hbrG : MultiStrongKF 2 0 (by omega) q
            (nextRef (α + nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ δ * q))) s)
            (branchFam G q) := by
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
          (nextRef (α + nestExp B0 cs (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1)))) s) (askFam G) :=
        multiStrongKF_weaken (multiStrongKF_askFam_floorJoin (N := 2) (k := 0) (by omega) p G)
          le_rfl hle
      refine multiStrongKF_project hask ?_
      rintro x _ _ ⟨_, T, ⟨h, f, ⟨u, hu, rfl⟩, hf, rfl⟩, hT, rfl⟩
      exact ⟨askOp 2 u f T, ⟨_, ⟨u, f, T, hu, hf, hT, rfl⟩, rfl⟩, (MTest 2 0 (by omega)).refl x _⟩
  | m + 1, cs, η, bs, δ, V, hγ_lt, hM_lt, hN_lt, hV => by
      intro β hβ F hF
      let V' : Fam (Tree (sig 0) → Op (m + 2)) :=
        fun u' => ∃ u f, V u ∧ F f ∧ u' = fun w => u w f
      have hN'_lt : nestExp B0 (β :: cs) (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nextEps B0 :=
        opow_lt_of_E (nextEps_E B0) B0_E (lt_nextEps B0) (plus (nextEps_E B0) hβ hN_lt)
      have hIH : RefExpJump m (nestExp B0 (β :: cs) (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))))
          (askOpFam (m + 1) V') := by
        refine refExpJump_askOp_nest m (β :: cs) bs V' hγ_lt hM_lt hN'_lt fun q hq => ?_
        have hbr := hV q hq β hβ F hF
        refine refExpJump_subset hbr ?_
        rintro _ ⟨u', x, ⟨u, f, hu, hf, rfl⟩, hx, rfl⟩
        exact ⟨u x, f, ⟨u, x, hu, hx, rfl⟩, hf, rfl⟩
      refine refExpJump_subset hIH ?_
      rintro _ ⟨h, f, ⟨u, hu, rfl⟩, hf, rfl⟩
      exact ⟨fun w => u w f, ⟨u, f, hu, hf, rfl⟩, rfl⟩

/-- Uniform `k`-order `.ask 0` lifting for `RefExpMulJump m (ω ^ η) k`. -/
theorem refExpMulJump_askOp_nest :
    ∀ (m k : ℕ) {η : O} (bs : List O) {δ : O}
      (V : Fam (Tree (sig 0) → Op (m + k + 2))),
      ω ^ η < nextEps B0 →
      nestPow bs (ΩN 1 ^ (δ + 1)) < B0 →
      (∀ q < ΩN 1, RefExpMulJump m (ω ^ η) k (nestPow bs (ΩN 1 ^ δ * q))
        (branchOpFam (m + k + 1) V q)) →
      RefExpMulJump m (ω ^ η) k (nestPow bs (ΩN 1 ^ (δ + 1)))
        (askOpFam (m + k + 1) V)
  | m, 0, η, bs, δ, V, hγ_lt, hM_lt, hV => by
      have hN_lt : nestExp B0 [] (ω ^ η * nestPow bs (ΩN 1 ^ (δ + 1))) < nextEps B0 :=
        mul_lt_of_E (nextEps_E B0) hγ_lt (hM_lt.trans (lt_nextEps B0))
      exact refExpJump_askOp_nest m [] bs V hγ_lt hM_lt hN_lt hV
  | m, k + 1, η, bs, δ, V, hγ_lt, hM_lt, hV => by
      intro β hβ F hF
      let V' : Fam (Tree (sig 0) → Op (m + k + 2)) :=
        fun u' => ∃ u f, V u ∧ F f ∧ u' = fun w => u w f
      have hM'_lt : nestPow (β :: bs) (ΩN 1 ^ (δ + 1)) < B0 :=
        opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0 (plus B0_E hβ hM_lt)
      have hIH : RefExpMulJump m (ω ^ η) k (nestPow (β :: bs) (ΩN 1 ^ (δ + 1)))
          (askOpFam (m + k + 1) V') := by
        refine refExpMulJump_askOp_nest m k (β :: bs) V' hγ_lt hM'_lt fun q hq => ?_
        have hbr := hV q hq β hβ F hF
        refine refExpMulJump_subset hbr ?_
        rintro _ ⟨u', x, ⟨u, f, hu, hf, rfl⟩, hx, rfl⟩
        exact ⟨u x, f, ⟨u, x, hu, hx, rfl⟩, hf, rfl⟩
      refine refExpMulJump_subset hIH ?_
      rintro _ ⟨h, f, ⟨u, hu, rfl⟩, hf, rfl⟩
      exact ⟨fun w => u w f, ⟨u, f, hu, hf, rfl⟩, rfl⟩

/-- Transfinite `q < ΩN 1` iteration for `RefExpJump (m + 1)`:
if `RefExpJump (m + 1) δ H` (`δ < nextEps B0`) and `RefExpJump m (B0 ^ β) F` (`β < nextEps B0`),
then `RefExpJump m (B0 ^ (β + δ * q)) (IterGeN (m + 1) H F q)` for all `q < ΩN 1`. -/
theorem refExpJump_iterGeN_succ (m : ℕ) {δ : O} {H : Fam (Op (m + 3))}
    (hδ : δ < nextEps B0) (hH : RefExpJump (m + 1) δ H)
    {β : O} (hβ : β < nextEps B0) {F : Fam (Op (m + 2))}
    (hF : RefExpJump m (B0 ^ β) F) :
    ∀ q < ΩN 1, RefExpJump m (B0 ^ (β + δ * q)) (IterGeN (m + 1) H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine refExpJump_project hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN_loc (m + 1) h base hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hq_lt : q < nextEps B0 := (hq.trans omegaN_one_lt_B0).trans (lt_nextEps B0)
    have hβq_lt : β + δ * q < nextEps B0 :=
      plus (nextEps_E B0) hβ (mul_lt_of_E (nextEps_E B0) hδ hq_lt)
    have hstep := hH (β + δ * q) hβq_lt (IterGeN (m + 1) H F q) (ih hq)
    rw [mul_add, mul_one, ← add_assoc]
    refine refExpJump_project hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom_loc (m + 1) hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [zero_mul, add_zero]
      refine refExpJump_project hF ?_
      rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
      exact ⟨base, hbase, opLe_base_iterOpN_loc (m + 1) h base hy⟩
    · have hnorm : Order.IsNormal (fun r => B0 ^ (β + δ * r)) :=
        ((isNormal_opow (big B0_E)).comp (isNormal_add_right β)).comp
          (isNormal_mul_right (pos_iff_ne_zero.mpr hδ0))
      have hq_lt : q < nextEps B0 := (hq.trans omegaN_one_lt_B0).trans (lt_nextEps B0)
      have hlt : B0 ^ (β + δ * q) < nextEps B0 :=
        opow_lt_of_E (nextEps_E B0) B0_E (lt_nextEps B0)
          (plus (nextEps_E B0) hβ (mul_lt_of_E (nextEps_E B0) hδ hq_lt))
      refine refExpJump_limit_Iio m hlim hnorm hlt fun r hr => ?_
      exact refExpJump_subset (ih r hr (hr.trans hq))
        fun g ⟨h, base, y, hh, hbase, hy, hqy, hg⟩ =>
          ⟨h, base, y, hh, hbase, hy, hr.le.trans hqy, hg⟩

/-- Transfinite `q < ΩN 1` iteration for `RefExpMulJump m γ (k + 1)`. -/
theorem refExpMulJump_iterGeN (m k : ℕ) {γ δ : O} {H : Fam (Op (m + k + 3))}
    (hγ : γ < nextEps B0) (hδ : δ < B0) (hH : RefExpMulJump m γ (k + 1) δ H)
    {β : O} (hβ : β < B0) {F : Fam (Op (m + k + 2))}
    (hF : RefExpMulJump m γ k (ΩN 1 ^ β) F) :
    ∀ q < ΩN 1, RefExpMulJump m γ k (ΩN 1 ^ (β + δ * q)) (IterGeN (m + k + 1) H F q) := by
  intro q
  induction q using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [mul_zero, add_zero]
    refine refExpMulJump_project hF ?_
    rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
    exact ⟨base, hbase, opLe_base_iterOpN_loc (m + k + 1) h base hy⟩
  | add_one q ih =>
    intro hq1
    have hq : q < ΩN 1 := (lt_add_one q).trans hq1
    have hβq_lt : β + δ * q < B0 :=
      plus B0_E hβ (mul_lt_of_E B0_E hδ (hq.trans omegaN_one_lt_B0))
    have hstep := hH (β + δ * q) hβq_lt (IterGeN (m + k + 1) H F q) (ih hq)
    rw [mul_add, mul_one, ← add_assoc]
    refine refExpMulJump_project hstep ?_
    rintro _ ⟨h, base, y, hh, hbase, hy, hqy, rfl⟩
    obtain ⟨u, hu, hrel⟩ := iterOpN_step_dom_loc (m + k + 1) hh hbase hy hqy
    exact ⟨h u, ⟨h, u, hh, hu, rfl⟩, hrel⟩
  | limit q hlim ih =>
    intro hq
    rcases eq_or_ne δ 0 with rfl | hδ0
    · rw [zero_mul, add_zero]
      refine refExpMulJump_project hF ?_
      rintro _ ⟨h, base, y, _, hbase, hy, _, rfl⟩
      exact ⟨base, hbase, opLe_base_iterOpN_loc (m + k + 1) h base hy⟩
    · have hnorm : Order.IsNormal (fun r => ΩN 1 ^ (β + δ * r)) :=
        ((isNormal_opow (big (omegaN_succ_E 0))).comp (isNormal_add_right β)).comp
          (isNormal_mul_right (pos_iff_ne_zero.mpr hδ0))
      have hlt : ΩN 1 ^ (β + δ * q) < B0 :=
        opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0
          (plus B0_E hβ (mul_lt_of_E B0_E hδ (hq.trans omegaN_one_lt_B0)))
      refine refExpMulJump_limit_Iio m k hγ hlim hnorm hlt fun r hr => ?_
      exact refExpMulJump_subset (ih r hr (hr.trans hq))
        fun g ⟨h, base, y, hh, hbase, hy, hqy, hg⟩ =>
          ⟨h, base, y, hh, hbase, hy, hr.le.trans hqy, hg⟩

/-- **`diagOpN m` satisfies `RefExpMulJump m (ω ^ η) 1 1` for EVERY `m : ℕ` and `ω ^ η < nextEps B0`:**
reuses `ConeDownSTowerPsi21Zero.diagOpN m` uniformly at all levels `m : ℕ`! -/
theorem refExpMulJump_diagOpN_zero (m : ℕ) {η : O} (hγ_lt : ω ^ η < nextEps B0) :
    RefExpMulJump m (ω ^ η) 1 1 (one (diagOpN m)) := by
  intro β hβ H hH
  have hβ1_lt : ΩN 1 ^ (β + 1) < B0 :=
    opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0 (plus B0_E hβ (big B0_E))
  let V : Fam (Tree (sig 0) → Op (m + 2)) :=
    fun u => ∃ h, H h ∧ u = fun w base => iterOpN m h base (askFreeRep (evalM 0 w))
  have hask : RefExpMulJump m (ω ^ η) 0 (nestPow [] (ΩN 1 ^ (β + 1))) (askOpFam (m + 1) V) := by
    refine refExpMulJump_askOp_nest m 0 [] V hγ_lt hβ1_lt fun q hq => ?_
    cases m with
    | zero =>
      intro α hαq F hF
      rw [nestPow, ← mul_assoc] at hαq ⊢
      have hiter := hasRefFamJump_iterGeN_zero hH hF q hq hαq
      refine hasRefFamJump_subset hiter ?_
      rintro _ ⟨_, f, ⟨u, w, ⟨h, hh, rfl⟩, hw, rfl⟩, hf, rfl⟩
      have hw_lt : evalM 0 w < ΩN 1 := evalM_lt_omegaN_succ 0 w
      have hspec := askFreeRep_spec hw_lt
      exact ⟨h, f, askFreeRep (evalM 0 w), hh, hf, hspec.1, by rw [hspec.2]; exact hw, rfl⟩
    | succ m' =>
      intro β₁ hβ₁ F hF
      rw [nestPow, ← mul_assoc]
      have hδ_lt : ω ^ η * ΩN 1 ^ β < nextEps B0 :=
        mul_lt_of_E (nextEps_E B0) hγ_lt
          ((opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0 hβ).trans (lt_nextEps B0))
      have hiter := refExpJump_iterGeN_succ m' hδ_lt hH hβ₁ hF q hq
      refine refExpJump_subset hiter ?_
      rintro _ ⟨_, f, ⟨u, w, ⟨h, hh, rfl⟩, hw, rfl⟩, hf, rfl⟩
      have hw_lt : evalM 0 w < ΩN 1 := evalM_lt_omegaN_succ 0 w
      have hspec := askFreeRep_spec hw_lt
      exact ⟨h, f, askFreeRep (evalM 0 w), hh, hf, hspec.1, by rw [hspec.2]; exact hw, rfl⟩
  refine refExpMulJump_subset hask ?_
  rintro _ ⟨_, h, rfl, hh, rfl⟩
  exact ⟨fun w base => iterOpN m h base (askFreeRep (evalM 0 w)), ⟨h, hh, rfl⟩, rfl⟩

/-- **`diagOpN (m + k + 1)` satisfies `RefExpMulJump m (ω ^ η) (k + 2) 1` for EVERY `m, k : ℕ`:**
reuses `ConeDownSTowerPsi21Zero.diagOpN (m + k + 1)` uniformly at all `(m, k)`. -/
theorem refExpMulJump_diagOpN_succ (m k : ℕ) {η : O} (hγ_lt : ω ^ η < nextEps B0) :
    RefExpMulJump m (ω ^ η) (k + 2) 1 (one (diagOpN (m + k + 1))) := by
  intro δ hδ H hH β hβ F hF
  have hδ_pow_lt : ΩN 1 ^ δ < B0 :=
    opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0 hδ
  have hδ1_lt : δ + 1 < B0 := plus B0_E hδ (big B0_E)
  have hM_lt : nestPow [β] (ΩN 1 ^ (δ + 1)) < B0 :=
    opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0
      (plus B0_E hβ (opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0 hδ1_lt))
  let V : Fam (Tree (sig 0) → Op (m + k + 2)) :=
    fun u => ∃ h f, H h ∧ F f ∧ u = fun w => iterOpN (m + k + 1) h f (askFreeRep (evalM 0 w))
  have hask : RefExpMulJump m (ω ^ η) k (nestPow [β] (ΩN 1 ^ (δ + 1)))
      (askOpFam (m + k + 1) V) := by
    refine refExpMulJump_askOp_nest m k [β] V hγ_lt hM_lt fun q hq => ?_
    have hiter := refExpMulJump_iterGeN m k hγ_lt hδ_pow_lt hH hβ hF q hq
    refine refExpMulJump_subset hiter ?_
    rintro _ ⟨u, x, ⟨h, f, hh, hf, rfl⟩, hx, rfl⟩
    have hx_lt : evalM 0 x < ΩN 1 := evalM_lt_omegaN_succ 0 x
    have hspec := askFreeRep_spec hx_lt
    exact ⟨h, f, askFreeRep (evalM 0 x), hh, hf, hspec.1, by rw [hspec.2]; exact hx, rfl⟩
  refine refExpMulJump_subset hask ?_
  rintro _ ⟨g, f, ⟨_, h, rfl, hh, rfl⟩, hf, rfl⟩
  exact ⟨fun w => iterOpN (m + k + 1) h f (askFreeRep (evalM 0 w)), ⟨h, f, hh, hf, rfl⟩, rfl⟩

/-- Apply a `(m + k + 3)`-th order operator down the `diagOpN (m + j)` chain to produce an
operator of type `Op (m + 3)` (lifting `RefExpJump m γ` to `RefExpJump m (γ * iterΩPow (k + 1) δ)`). -/
noncomputable def applyDiagChainAt (m : ℕ) : (k : ℕ) → Op (m + k + 3) → Op (m + 3)
  | 0, G => G
  | k + 1, G => applyDiagChainAt m k (G (diagOpN (m + k)))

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

private theorem refExpMulJump_applyDiagChainAt (m : ℕ) {η : O} (hγ_lt : ω ^ η < nextEps B0) :
    ∀ (k : ℕ) {δ : O} {G : Op (m + k + 3)},
      δ < B0 →
      RefExpMulJump m (ω ^ η) (k + 1) δ (one G) →
      RefExpMulJump m (ω ^ η) 1 (iterΩPow k δ) (one (applyDiagChainAt m k G))
  | 0, _, _, _, hG => hG
  | k + 1, δ, G, hδ, hG => by
      have h0 : (0 : O) < B0 := ep B0_E
      have hbase : RefExpMulJump m (ω ^ η) (k + 1) (ΩN 1 ^ (0 : O)) (one (diagOpN (m + k))) := by
        rw [Ordinal.opow_zero]
        cases k with
        | zero => exact refExpMulJump_diagOpN_zero m hγ_lt
        | succ k' => exact refExpMulJump_diagOpN_succ m k' hγ_lt
      have happ := hG 0 h0 (one (diagOpN (m + k))) hbase
      rw [zero_add] at happ
      have happ1 : RefExpMulJump m (ω ^ η) (k + 1) (ΩN 1 ^ δ) (one (G (diagOpN (m + k)))) :=
        refExpMulJump_subset happ fun g hg => ⟨G, diagOpN (m + k), rfl, rfl, hg⟩
      have hpow_lt : ΩN 1 ^ δ < B0 :=
        opow_lt_of_E B0_E (omegaN_succ_E 0) omegaN_one_lt_B0 hδ
      exact refExpMulJump_applyDiagChainAt m hγ_lt k hpow_lt happ1

/-- Pure level-1 `(m + 3)`-th order `× towerΩ k` operator at level `m`. -/
noncomputable def mulTowerΩOp (m k : ℕ) : Op (m + 3) :=
  applyDiagChainAt m k (diagOpN (m + k))

theorem refExpMulJump_mulTowerΩOp (m k : ℕ) {η : O} (hγ_lt : ω ^ η < nextEps B0) :
    RefExpMulJump m (ω ^ η) 1 (iterΩPow k 1) (one (mulTowerΩOp m k)) := by
  refine refExpMulJump_applyDiagChainAt m hγ_lt k (big B0_E) ?_
  cases k with
  | zero => exact refExpMulJump_diagOpN_zero m hγ_lt
  | succ k' => exact refExpMulJump_diagOpN_succ m k' hγ_lt

/-- **Pure level-1 uniform base-`B0` multiplier `mulBOp m : Op (m + 3)`:**
`mulBOp m H = limOp (m + 2) (fun k => mulTowerΩOp m k H)`.
Maps `RefExpJump m (B0 ^ β) F` (`β < nextEps B0`) to `RefExpJump m (B0 ^ (β + 1))`
for EVERY `m : ℕ`! -/
noncomputable def mulBOp (m : ℕ) : Op (m + 3) :=
  fun H => limOp (m + 2) (fun k => mulTowerΩOp m k H)

theorem refExpJump_mulBOp (m : ℕ) : RefExpJump (m + 1) 1 (one (mulBOp m)) := by
  intro β hβ F hF
  have hBβ_eq : B0 ^ β = ω ^ (B0 * β) := by
    conv_lhs => rw [← B0_E, ← Ordinal.opow_mul]
  have hBβ_lt : ω ^ (B0 * β) < nextEps B0 := by
    rw [← hBβ_eq]; exact opow_lt_of_E (nextEps_E B0) B0_E (lt_nextEps B0) hβ
  have hF0 : RefExpMulJump m (ω ^ (B0 * β)) 0 (ΩN 1 ^ (0 : O)) F := by
    change RefExpJump m (ω ^ (B0 * β) * ΩN 1 ^ (0 : O)) F
    rw [Ordinal.opow_zero, mul_one, ← hBβ_eq]
    exact hF
  set G : Fam (Op (m + 2)) := fun g => ∃ h f, one (mulBOp m) h ∧ F f ∧ g = h f
  have hGk : ∀ k : ℕ, RefExpJump m (B0 ^ β * towerΩ (k + 1)) G := by
    intro k
    have hstep := refExpMulJump_mulTowerΩOp m (k + 1) hBβ_lt 0 (ep B0_E) F hF0
    rw [zero_add, iterΩPow_one_eq_towerΩ_loc k] at hstep
    change RefExpJump m (ω ^ (B0 * β) * ΩN 1 ^ towerΩ k) _ at hstep
    rw [← hBβ_eq] at hstep
    change RefExpJump m (B0 ^ β * towerΩ (k + 1)) _ at hstep
    refine refExpJump_project hstep ?_
    rintro _ ⟨_, f, rfl, hf, rfl⟩
    exact ⟨mulTowerΩOp m (k + 1) f, ⟨mulTowerΩOp m (k + 1), f, rfl, hf, rfl⟩,
      opLe_limOp_loc (m + 2) (fun j => mulTowerΩOp m j f) k⟩
  have hBβ_pos : (0 : O) < B0 ^ β := Ordinal.opow_pos β (ep B0_E)
  have hu_strict : StrictMono (fun k : ℕ => B0 ^ β * towerΩ (k + 1)) :=
    fun i j hij => (isNormal_mul_right hBβ_pos).strictMono (towerΩ_strictMono (Nat.succ_lt_succ hij))
  have hsup_t : (⨆ k : ℕ, towerΩ (k + 1)) = B0 := by
    change (⨆ k : ℕ, towerΩ (k + 1)) = psiN 2 1 0
    rw [← iSup_towerΩ_eq_psiN_two_one_zero]
    refine le_antisymm (Ordinal.iSup_le fun k => Ordinal.le_iSup towerΩ (k + 1)) ?_
    exact Ordinal.iSup_le fun k =>
      (towerΩ_strictMono (Nat.lt_succ_self k)).le.trans (Ordinal.le_iSup (fun j => towerΩ (j + 1)) k)
  have hu_sup_eq : (⨆ k : ℕ, B0 ^ β * towerΩ (k + 1)) = B0 ^ (β + 1) := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
    calc (⨆ k : ℕ, B0 ^ β * towerΩ (k + 1))
        = B0 ^ β * (⨆ k : ℕ, towerΩ (k + 1)) :=
          (Order.IsNormal.map_iSup (isNormal_mul_right hBβ_pos) Ordinal.bddAbove_of_small).symm
      _ = B0 ^ β * B0 := by rw [hsup_t]
  have hu_sup_lt : (⨆ k : ℕ, B0 ^ β * towerΩ (k + 1)) < nextEps B0 := by
    rw [hu_sup_eq]
    exact opow_lt_of_E (nextEps_E B0) B0_E (lt_nextEps B0)
      (plus (nextEps_E B0) hβ (big (nextEps_E B0)))
  rw [← hu_sup_eq]
  exact refExpJump_iSup_nat m hu_strict (Or.inr hu_sup_lt) hGk

/-- Canonical base operator at exponential-tower level `m`:
`refExpBase 0 = iterOmega`, `refExpBase (m + 1) = mulBOp m`. -/
noncomputable def refExpBase : (m : ℕ) → Op (m + 2)
  | 0 => iterOmega
  | m + 1 => mulBOp m

theorem refExpJump_refExpBase : ∀ m : ℕ, RefExpJump m 1 (one (refExpBase m))
  | 0 => refFamJump_iterOmega
  | m + 1 => refExpJump_mulBOp m

/-- Apply an `(m + 2)`-th order exponential-tower operator down `refExpBase`. -/
noncomputable def refExpApplyChain : (m : ℕ) → Op (m + 2) → Op 2
  | 0, f => f
  | m + 1, H => refExpApplyChain m (H (refExpBase m))

/-- Iterated base-`B0` exponentiation: `iterBPow 0 δ = δ`, `iterBPow (m + 1) δ = iterBPow m (B0 ^ δ)`. -/
noncomputable def iterBPow : ℕ → O → O
  | 0, δ => δ
  | m + 1, δ => iterBPow m (B0 ^ δ)

private theorem iterBPow_succ_right (m : ℕ) (δ : O) :
    iterBPow (m + 1) δ = B0 ^ iterBPow m δ := by
  induction m generalizing δ with
  | zero => rfl
  | succ m ih => exact ih (B0 ^ δ)

private theorem iterBPow_one_eq_towerB (m : ℕ) :
    iterBPow (m + 1) 1 = towerB B0 m := by
  induction m with
  | zero => simp [iterBPow, towerB, Ordinal.opow_one]
  | succ m ih => rw [iterBPow_succ_right, ih, towerB]

theorem refExpJump_refExpApplyChain :
    ∀ (m : ℕ) {δ : O} {H : Op (m + 2)},
      δ < nextEps B0 →
      RefExpJump m δ (one H) →
      RefFamJump 0 (iterBPow m δ) (one (refExpApplyChain m H))
  | 0, _, _, _, hH => hH
  | m + 1, δ, H, hδ, hH => by
      have h0 : (0 : O) < nextEps B0 := ep (nextEps_E B0)
      have hbase : RefExpJump m (B0 ^ (0 : O)) (one (refExpBase m)) := by
        simpa [Ordinal.opow_zero] using refExpJump_refExpBase m
      have happ := hH 0 h0 (one (refExpBase m)) hbase
      rw [zero_add] at happ
      have happ1 : RefExpJump m (B0 ^ δ) (one (H (refExpBase m))) :=
        refExpJump_subset happ fun g hg => ⟨H, refExpBase m, rfl, rfl, hg⟩
      have hpow_lt : B0 ^ δ < nextEps B0 :=
        opow_lt_of_E (nextEps_E B0) B0_E (lt_nextEps B0) hδ
      exact refExpJump_refExpApplyChain m hpow_lt happ1

/-- Pure level-1 `+ towerB (psiN 2 1 0) m` reflection-argument operator `refAddTowerBStep m : Op 2`. -/
noncomputable def refAddTowerBStep (m : ℕ) : Op 2 :=
  refExpApplyChain (m + 1) (refExpBase (m + 1))

/-- **Unconditional `RefFamJump 0 (towerB (psiN 2 1 0) m)` for EVERY `m : ℕ`.** -/
theorem refFamJump_refAddTowerBStep (m : ℕ) :
    RefFamJump 0 (towerB (psiN 2 1 0) m) (one (refAddTowerBStep m)) := by
  have h := refExpJump_refExpApplyChain (m + 1) (big (nextEps_E B0))
    (refExpJump_refExpBase (m + 1))
  rwa [iterBPow_one_eq_towerB m] at h

/-- Pure level-1 `+ nextEps (psiN 2 1 0)` reflection-argument operator `refAddNextEpsPsi21Zero : Op 2`. -/
noncomputable def refAddNextEpsPsi21Zero : Op 2 :=
  fun f T => .lim fun m => refAddTowerBStep m f T

/-- **Unconditional `RefFamJump 0 (nextEps (psiN 2 1 0))` for `refAddNextEpsPsi21Zero`.** -/
theorem refFamJump_refAddNextEpsPsi21Zero :
    RefFamJump 0 (nextEps (psiN 2 1 0)) (one refAddNextEpsPsi21Zero) := by
  have hsup : nextEps B0 = ⨆ m : ℕ, towerB B0 (m + 1) := by
    rw [nextEps_eq_iSup_towerB B0_E]
    refine le_antisymm ?_ ?_
    · refine Ordinal.iSup_le fun m => ?_
      exact (towerB_strictMono B0_E (Nat.lt_succ_self m)).le.trans
        (Ordinal.le_iSup (fun j => towerB B0 (j + 1)) m)
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (towerB B0) (m + 1)
  rw [hsup]
  have hstrict : StrictMono (fun m : ℕ => towerB B0 (m + 1)) :=
    fun i j hij => towerB_strictMono B0_E (Nat.succ_lt_succ hij)
  refine refExpJump_iSup_nat 0 hstrict (Or.inl rfl) fun m => ?_
  refine refExpJump_project (refFamJump_refAddTowerBStep (m + 1)) ?_
  rintro _ rfl
  exact ⟨refAddTowerBStep (m + 1), rfl,
    fun f T x => stageRel_lim_branch x (fun j => refAddTowerBStep j f T) m⟩

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (towerB (psiN 2 1 0) m) ≤ sValAt p (refTowerBPsi21ZeroTree m)`. -/
noncomputable def refTowerBPsi21ZeroTree (m : ℕ) : Tree (sig 1) :=
  refAddTowerBStep m nextEpsOp .z

/-- **Unconditional `psiN 2 1 (towerB (psiN 2 1 0) m) ≤ sValAt p (refTowerBPsi21ZeroTree m)`
for every `m : ℕ` and every floor `p : O`.** -/
theorem psiN_two_one_towerB_psiN_two_one_zero_le_sValAt (m : ℕ) (p : O) :
    psiN 2 1 (towerB (psiN 2 1 0) m) ≤ sValAt p (refTowerBPsi21ZeroTree m) := by
  have h0_theta : (0 : O) < thetaPsi21 := (ep B0_E).trans psiN_two_one_zero_lt_theta
  have hbound : (0 : O) + towerB (psiN 2 1 0) m < thetaPsi21 := by
    rw [zero_add]
    exact (towerB_lt_nextEps B0_E m).trans (nextEps_psiN_two_one_lt_theta h0_theta)
  have hjump := refFamJump_refAddTowerBStep m 0 hbound (one nextEpsOp) hasRefFamJump_nextEpsOp
  rw [zero_add] at hjump
  have hjump1 : HasRefFamJump (towerB (psiN 2 1 0) m) (one (refAddTowerBStep m nextEpsOp)) :=
    hasRefFamJump_subset hjump fun g hg => ⟨refAddTowerBStep m, nextEpsOp, rfl, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- Explicit pure level-1 tree witnessing
`psiN 2 1 (nextEps (psiN 2 1 0)) ≤ sValAt p refNextEpsPsi21ZeroTree`. -/
noncomputable def refNextEpsPsi21ZeroTree : Tree (sig 1) :=
  refAddNextEpsPsi21Zero nextEpsOp .z

/-- **Main theorem (`psiN 2 1 (nextEps (psiN 2 1 0))` lower bound in `sValAt p`):**
at every floor `p : O` (including `p = 0`),
`psiN 2 1 (nextEps (psiN 2 1 0)) ≤ sValAt p refNextEpsPsi21ZeroTree`. -/
theorem psiN_two_one_nextEps_psiN_two_one_zero_le_sValAt (p : O) :
    psiN 2 1 (nextEps (psiN 2 1 0)) ≤ sValAt p refNextEpsPsi21ZeroTree := by
  have h0_theta : (0 : O) < thetaPsi21 := (ep B0_E).trans psiN_two_one_zero_lt_theta
  have hbound : (0 : O) + nextEps (psiN 2 1 0) < thetaPsi21 := by
    rw [zero_add]; exact nextEps_psiN_two_one_lt_theta h0_theta
  have hjump := refFamJump_refAddNextEpsPsi21Zero 0 hbound (one nextEpsOp) hasRefFamJump_nextEpsOp
  rw [zero_add] at hjump
  have hjump1 : HasRefFamJump (nextEps (psiN 2 1 0)) (one (refAddNextEpsPsi21Zero nextEpsOp)) :=
    hasRefFamJump_subset hjump fun g hg => ⟨refAddNextEpsPsi21Zero, nextEpsOp, rfl, rfl, hg⟩
  exact psiN_two_one_le_sValAt_of_hasRefFamJump hjump1 p

/-- **Consequence for `ConeDownSTowerFloorBypass`:**
at every floor `p : O`, `aboveSAt p (psiN 2 1 (nextEps (psiN 2 1 0)))` is nonempty. -/
theorem aboveSAt_psiN_two_one_nextEps_psiN_two_one_zero_nonempty (p : O) :
    ∃ T : Tree (sig 1), aboveSAt p (psiN 2 1 (nextEps (psiN 2 1 0))) T :=
  ⟨refNextEpsPsi21ZeroTree, psiN_two_one_nextEps_psiN_two_one_zero_le_sValAt p⟩

end UniformExpTowerCombinators

/-! ## Section 4: Axiom Audit -/

#print axioms hullExhausts_psiN_two_one_zero
#print axioms hullExhausts_nextRef
#print axioms hullExhausts_psiN_two_one_iter
#print axioms nextRef_le_floorJoin_of_hullExhausts
#print axioms hasRefFamJump_ask_of_hullExhausts
#print axioms nextEps_eq_iSup_towerB
#print axioms nextEps_psiN_two_one_lt_succ
#print axioms mod_mul_nestPow_lt
#print axioms mod_nestExp_mul_nestPow_lt
#print axioms nextRef_add_nestExp_mul_nestPow_le_floorJoin
#print axioms refExpJump_askOp_nest
#print axioms refExpMulJump_diagOpN_zero
#print axioms refExpMulJump_diagOpN_succ
#print axioms refExpJump_mulBOp
#print axioms refFamJump_refAddTowerBStep
#print axioms refFamJump_refAddNextEpsPsi21Zero
#print axioms psiN_two_one_towerB_psiN_two_one_zero_le_sValAt
#print axioms psiN_two_one_nextEps_psiN_two_one_zero_le_sValAt
#print axioms aboveSAt_psiN_two_one_nextEps_psiN_two_one_zero_nonempty

end LogicUnity.CrossRepo.ConeDownSTowerNextEpsHierarchy
