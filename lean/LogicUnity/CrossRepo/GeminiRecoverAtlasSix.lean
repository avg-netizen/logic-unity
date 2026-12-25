import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge
import LogicUnity.CrossRepo.GeminiRecoverTwoPoints

/-!
# RECOVER: Universal Supremum Equivariance and Cross-Rank Atlas Invariance at n = 6

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`) past the
`n = 5` boundary of `GeminiRecoverUnrelatedMovers2` and `GeminiRecoverAtlasBridge` to stage
`n = 6` (`64` numerals, inclusive ceiling `γ 6`):

1. **Universal Supremum Equivariance** (`act_sup_of_strict_sup`, `act_mu_eq_mu_app`):
   for any strong movers `g, h : Self ho` at any limit rank `o`, if `s = sup_{y < b} h(y)`
   strictly, then `g(s) = sup_{w < g(b)} (app g h)(w)` strictly. In particular:
   - `g(mu h) = mu (app g h)` unconditionally,
   - `3(mu z) = mu4 z` (upgrading `mu4_le_act_num_three_mu` to exact equality),
   - `2(mu z) = mu3 z` (`:= mu (num z 3)`),
   - `1(sigma z) ≥ γ 6` and `∀ w < mu3 z, 3(w) < 2(sigma z)`.
2. **Verified 7th Laver Table `A_7` (`N = 128`)** (`checkA7All_ok : checkA7All 127 = true := by decide`),
   giving `Agree` at the inclusive ceiling `γ 6` for all products in `A_7`, together with the
   exact `γ 6`-threshold laws:
   - `3(x) < γ 6 ↔ 12(x) < γ 6 ↔ x < mu3 z`,
   - `4(x) < γ 6 ↔ 8(x) < γ 6 ↔ x < mu4 z` (neither `4` nor `8` ever lands in `[γ 5, γ 6)`),
   - `1(x) < γ 6 ↔ x < sigma z` (`1` never lands in `[γ 5, γ 6)`),
   - `2(x) < γ 6 ↔ x < γ 3` (`2` lands in `[γ 5, γ 6)` on all of `[σ, γ 3)`, strictly above
     `19(x) = 3(4(x)) > 28(x)`),
   - `16(x) < γ 6 ↔ x < γ 5`,
   - and the exact `[γ 3, mu4 z)` comparison laws `24(x) ≤ 20(x) ≤ 12(x) ≤ 3(x)` with
     `24(x) = 20(x) ↔ 20(x) = 12(x) ↔ x ∈ range(4)` and `12(x) = 3(x) ↔ x ∈ range(3)`.
3. **Complete Cross-Rank, Unrelated-Mover Atlas Invariance at `n = 6`**:
   - `atlas_eq_canonical6 : Atlas z 6 = ↑canonicalAtlas6`,
   - `canonicalAtlas6_card : canonicalAtlas6.card = 21` (pure kernel `decide`, zero `native_decide`),
   - `atlas_six_eq : Atlas z 6 = Atlas z' 6`,
   - `atlas_eq_through_six : ∀ n ≤ 6, Atlas z n = Atlas z' n`,
   - `recover_iff_from_seven` and `failure_iff_first_missing_from_six`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAtlasSix

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open AppDyadicCritical hiding sig
open RoadRecover DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullOrbitAgeIff
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas
open GeminiRecoverAtlasBridge
open scoped Classical

universe u v

/-! ## Section 1. Universal Supremum Equivariance -/

section SupremumEquivariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

private noncomputable abbrev k0 (g : Self ho) : Set.Iio o := (Alg).crit g
private noncomputable abbrev k1 (g : Self ho) : Set.Iio o := (Alg).act g (k0 g)
private noncomputable abbrev k2 (g : Self ho) : Set.Iio o := (Alg).act g (k1 g)

private theorem form_sup_upper :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ i : Space o, belongs (y ()) i → objMem i (p 1) →
        ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem w (p 2)) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 1))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2))

private theorem form_sup_cofinal :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 2) →
        ∃ i : Space o, belongs (y ()) i ∧ objMem i (p 1) ∧
          ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem u w) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
  apply Form.exObj
  apply Form.conj (Form.hold () (Sum.inr ()))
  apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())

/-- **Universal Supremum Equivariance**:
    if `s = sup_{y < b} h(y)` strictly, then `g(s) = sup_{w < g(b)} (app g h)(w)` strictly. -/
theorem act_sup_of_strict_sup (g h : Self ho) {b s : Set.Iio o}
    (hupper : ∀ y : Set.Iio o, y < b → (Alg).act h y < s)
    (hcof : ∀ u : Set.Iio o, u < s → ∃ y : Set.Iio o, y < b ∧ u < (Alg).act h y) :
    (∀ w : Set.Iio o, w < (Alg).act g b → (Alg).act ((Alg).app g h) w < (Alg).act g s) ∧
    (∀ u : Set.Iio o, u < (Alg).act g s →
      ∃ w : Set.Iio o, w < (Alg).act g b ∧ u < (Alg).act ((Alg).app g h) w) := by
  obtain ⟨a, ha⟩ := Horizon.code h.val b
  have hrep := Horizon.represented g.val h.val b a ha
  have hgb : g.val.val (levels o b) = levels o ((Alg).act g b) := (Horizon.point_index g.val b).symm
  have hgs : g.val.val (levels o s) = levels o ((Alg).act g s) := (Horizon.point_index g.val s).symm
  have h1base : ∀ i : Space o, belongs (hierarchy o) i → objMem i (levels o b) →
      ∃ w : Space o, Hierarchy.read a i = w ∧ objMem w (levels o s) := by
    intro i hi hib
    obtain ⟨y, rfl⟩ := in_hierarchy.mp hi
    have hyb : y < b := level_lt.mp hib
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) hib
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o ((Alg).act h y), hread, level_lt.mpr (hupper y hyb)⟩
  have h2base : ∀ u : Space o, belongs (hierarchy o) u → objMem u (levels o s) →
      ∃ i : Space o, belongs (hierarchy o) i ∧ objMem i (levels o b) ∧
        ∃ w : Space o, Hierarchy.read a i = w ∧ objMem u w := by
    intro u hu hus
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hu
    obtain ⟨y, hyb, hξy⟩ := hcof ξ (level_lt.mp hus)
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) (level_lt.mpr hyb)
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o y, in_hierarchy.mpr ⟨y, rfl⟩, level_lt.mpr hyb,
      levels o ((Alg).act h y), hread, level_lt.mpr hξy⟩
  have h1t := (Strong.form g.prop form_sup_upper ![a, levels o b, levels o s]).mp h1base
  have h2t := (Strong.form g.prop form_sup_cofinal ![a, levels o b, levels o s]).mp h2base
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1t h2t
  constructor
  · intro w hw
    have hmem : objMem (levels o w) (g.val.val (levels o b)) := by rw [hgb]; exact level_lt.mpr hw
    obtain ⟨v, hvread, hvlt⟩ := h1t (levels o w) (in_hierarchy.mpr ⟨w, rfl⟩) hmem
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hw)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw, hgs] at hvlt
    exact level_lt.mp hvlt
  · intro u hu
    have hmem : objMem (levels o u) (g.val.val (levels o s)) := by rw [hgs]; exact level_lt.mpr hu
    obtain ⟨i, hi, hib, v, hvread, huv⟩ := h2t (levels o u) (in_hierarchy.mpr ⟨u, rfl⟩) hmem
    obtain ⟨w, rfl⟩ := in_hierarchy.mp hi
    rw [hgb] at hib
    have hwb : w < (Alg).act g b := level_lt.mp hib
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hwb)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw] at huv
    exact ⟨w, hwb, level_lt.mp huv⟩

/-- **Exact `mu`-equivariance**: `g(mu h) = mu (app g h)` for all strong movers `g, h`. -/
theorem act_mu_eq_mu_app (g h : Self ho) :
    (Alg).act g (mu h) = mu ((Alg).app g h) := by
  have hk1 : (Alg).act g (k1 h) = k1 ((Alg).app g h) := by
    change (Alg).act g ((Alg).act h ((Alg).crit h)) =
      (Alg).act ((Alg).app g h) ((Alg).crit ((Alg).app g h))
    rw [(Alg).crit_app, (Alg).act_app]
  obtain ⟨hup, hcof⟩ := act_sup_of_strict_sup g h (b := k1 h) (s := mu h)
    (fun y hy => act_z_lt_mu h hy)
    (fun u hu => lt_mu_exists h hu)
  rw [hk1] at hup hcof
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := hcof (mu ((Alg).app g h)) hlt
    exact hlt'.not_ge (act_z_le_mu ((Alg).app g h) hw)
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := lt_mu_exists ((Alg).app g h) hlt
    exact hlt'.not_ge (hup w hw).le

/-- Exact identity `3(mu z) = mu4 z` (upgrading `mu4_le_act_num_three_mu`). -/
theorem act_num_three_mu (z : Self ho) :
    (Alg).act (num (Alg) z 3) (mu z) = mu4 z :=
  act_mu_eq_mu_app (num (Alg) z 3) z

/-- The stage-6 threshold `mu3 z := mu (num z 3) ∈ (γ 3, γ 4)`. -/
noncomputable abbrev mu3 (z : Self ho) : Set.Iio o := mu (num (Alg) z 3)

/-- Exact identity `2(mu z) = mu3 z`. -/
theorem act_num_two_mu (z : Self ho) :
    (Alg).act (num (Alg) z 2) (mu z) = mu3 z :=
  act_mu_eq_mu_app (num (Alg) z 2) z

/-- Strict ordering `mu4 z < mu3 z`. -/
theorem mu4_lt_mu3 (z : Self ho) : mu4 z < mu3 z := by
  rw [← act_num_three_mu z]
  have hc2 : (Alg).crit (num (Alg) z 2) = k1 z := by
    change (Alg).crit ((Alg).app z z) = (Alg).act z ((Alg).crit z)
    exact (Alg).crit_app z z
  have hc3 : (Alg).crit (num (Alg) z 3) = k0 z := by
    change (Alg).crit ((Alg).app (num (Alg) z 2) z) = k0 z
    rw [(Alg).crit_app]
    exact (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
  have hk1 : (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) = k2 z := by
    rw [hc3]
    change (Alg).act ((Alg).app (num (Alg) z 2) z) (k0 z) = k2 z
    have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
      (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
    conv_lhs => rw [← hfix]
    rw [(Alg).act_app]
    change (Alg).act ((Alg).app z z) ((Alg).act z (k0 z)) = k2 z
    rw [(Alg).act_app]
  exact act_z_lt_mu (num (Alg) z 3) (show mu z < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) by
    rw [hk1]; exact mu_lt_k2 z)

/-- Strict ordering `mu3 z < 1(mu z)`. -/
theorem mu3_lt_act_z_mu (z : Self ho) : mu3 z < (Alg).act z (mu z) := by
  rw [← act_num_two_mu z]
  refine (self_app_lt_iff_not_mem_range z (mu z)).mpr ?_
  rintro ⟨u, hu⟩
  by_cases h : u < k1 z
  · exact (act_z_lt_mu z h).ne hu
  · push Not at h
    have hge : k2 z ≤ (Alg).act z u := ((Alg).act_strictMono z).monotone h
    rw [hu] at hge
    exact (mu_lt_k2 z).not_ge hge

/-- `2(sigma z)` strictly dominates `3(w)` for every `w < mu3 z`. -/
theorem act_num_three_lt_act_num_two_sigma (z : Self ho) {w : Set.Iio o} (hw : w < mu3 z) :
    (Alg).act (num (Alg) z 3) w < (Alg).act (num (Alg) z 2) (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 2) z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  rw [act_num_two_mu z] at hup
  exact hup w hw

/-- `1(sigma z)` strictly dominates `2(w)` for every `w < 1(mu z)`. -/
theorem act_num_two_lt_act_z_sigma (z : Self ho) {w : Set.Iio o} (hw : w < (Alg).act z (mu z)) :
    (Alg).act (num (Alg) z 2) w < (Alg).act z (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup z z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  exact hup w hw

end SupremumEquivariance

/-! ## Section 2. Verified 7th Laver Table `A_7` (`N = 128`) and Exact `γ 6` Thresholds -/

section LaverTableA7

private def a7Row : ℕ → List ℕ
  |   1 => [2, 12, 14, 112, 114, 124, 126, 128]
  |   2 => [3, 12, 15, 48, 51, 60, 63, 64, 67, 76, 79, 112, 115, 124, 127, 128]
  |   3 => [4, 8, 12, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128]
  |   4 => [5, 6, 7, 8, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  |   5 => [6, 120, 126, 128]
  |   6 => [7, 120, 127, 128]
  |   7 => [8, 112, 120, 128]
  |   8 => [9, 10, 11, 12, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  |   9 => [10, 124, 126, 128]
  |  10 => [11, 124, 127, 128]
  |  11 => [12, 112, 124, 128]
  |  12 => [13, 14, 15, 80, 93, 94, 95, 96, 109, 110, 111, 112, 125, 126, 127, 128]
  |  13 => [14, 112, 126, 128]
  |  14 => [15, 112, 127, 128]
  |  15 => [16, 32, 48, 64, 80, 96, 112, 128]
  |  16 => [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  17 => [18, 28, 30, 96, 114, 124, 126, 128]
  |  18 => [19, 28, 31, 96, 115, 124, 127, 128]
  |  19 => [20, 24, 28, 32, 52, 56, 60, 64, 84, 88, 92, 96, 116, 120, 124, 128]
  |  20 => [21, 22, 23, 24, 93, 94, 95, 96, 117, 118, 119, 120, 125, 126, 127, 128]
  |  21 => [22, 120, 126, 128]
  |  22 => [23, 120, 127, 128]
  |  23 => [24, 96, 120, 128]
  |  24 => [25, 26, 27, 28, 93, 94, 95, 96, 121, 122, 123, 124, 125, 126, 127, 128]
  |  25 => [26, 124, 126, 128]
  |  26 => [27, 124, 127, 128]
  |  27 => [28, 96, 124, 128]
  |  28 => [29, 30, 31, 32, 61, 62, 63, 64, 93, 94, 95, 96, 125, 126, 127, 128]
  |  29 => [30, 96, 126, 128]
  |  30 => [31, 96, 127, 128]
  |  31 => [32, 64, 96, 128]
  |  32 => [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  33 => [34, 44, 46, 112, 114, 124, 126, 128]
  |  34 => [35, 44, 47, 112, 115, 124, 127, 128]
  |  35 => [36, 40, 44, 48, 52, 56, 60, 64, 100, 104, 108, 112, 116, 120, 124, 128]
  |  36 => [37, 38, 39, 40, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  |  37 => [38, 120, 126, 128]
  |  38 => [39, 120, 127, 128]
  |  39 => [40, 112, 120, 128]
  |  40 => [41, 42, 43, 44, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  |  41 => [42, 124, 126, 128]
  |  42 => [43, 124, 127, 128]
  |  43 => [44, 112, 124, 128]
  |  44 => [45, 46, 47, 48, 61, 62, 63, 64, 109, 110, 111, 112, 125, 126, 127, 128]
  |  45 => [46, 112, 126, 128]
  |  46 => [47, 112, 127, 128]
  |  47 => [48, 64, 112, 128]
  |  48 => [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  49 => [50, 60, 62, 64, 114, 124, 126, 128]
  |  50 => [51, 60, 63, 64, 115, 124, 127, 128]
  |  51 => [52, 56, 60, 64, 116, 120, 124, 128]
  |  52 => [53, 54, 55, 56, 61, 62, 63, 64, 117, 118, 119, 120, 125, 126, 127, 128]
  |  53 => [54, 120, 126, 128]
  |  54 => [55, 120, 127, 128]
  |  55 => [56, 64, 120, 128]
  |  56 => [57, 58, 59, 60, 61, 62, 63, 64, 121, 122, 123, 124, 125, 126, 127, 128]
  |  57 => [58, 124, 126, 128]
  |  58 => [59, 124, 127, 128]
  |  59 => [60, 64, 124, 128]
  |  60 => [61, 62, 63, 64, 125, 126, 127, 128]
  |  61 => [62, 64, 126, 128]
  |  62 => [63, 64, 127, 128]
  |  63 => [64, 128]
  |  64 => [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  65 => [66, 76, 78, 112, 114, 124, 126, 128]
  |  66 => [67, 76, 79, 112, 115, 124, 127, 128]
  |  67 => [68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128]
  |  68 => [69, 70, 71, 72, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  |  69 => [70, 120, 126, 128]
  |  70 => [71, 120, 127, 128]
  |  71 => [72, 112, 120, 128]
  |  72 => [73, 74, 75, 76, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  |  73 => [74, 124, 126, 128]
  |  74 => [75, 124, 127, 128]
  |  75 => [76, 112, 124, 128]
  |  76 => [77, 78, 79, 80, 93, 94, 95, 96, 109, 110, 111, 112, 125, 126, 127, 128]
  |  77 => [78, 112, 126, 128]
  |  78 => [79, 112, 127, 128]
  |  79 => [80, 96, 112, 128]
  |  80 => [81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  81 => [82, 92, 94, 96, 114, 124, 126, 128]
  |  82 => [83, 92, 95, 96, 115, 124, 127, 128]
  |  83 => [84, 88, 92, 96, 116, 120, 124, 128]
  |  84 => [85, 86, 87, 88, 93, 94, 95, 96, 117, 118, 119, 120, 125, 126, 127, 128]
  |  85 => [86, 120, 126, 128]
  |  86 => [87, 120, 127, 128]
  |  87 => [88, 96, 120, 128]
  |  88 => [89, 90, 91, 92, 93, 94, 95, 96, 121, 122, 123, 124, 125, 126, 127, 128]
  |  89 => [90, 124, 126, 128]
  |  90 => [91, 124, 127, 128]
  |  91 => [92, 96, 124, 128]
  |  92 => [93, 94, 95, 96, 125, 126, 127, 128]
  |  93 => [94, 96, 126, 128]
  |  94 => [95, 96, 127, 128]
  |  95 => [96, 128]
  |  96 => [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  97 => [98, 108, 110, 112, 114, 124, 126, 128]
  |  98 => [99, 108, 111, 112, 115, 124, 127, 128]
  |  99 => [100, 104, 108, 112, 116, 120, 124, 128]
  | 100 => [101, 102, 103, 104, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  | 101 => [102, 120, 126, 128]
  | 102 => [103, 120, 127, 128]
  | 103 => [104, 112, 120, 128]
  | 104 => [105, 106, 107, 108, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  | 105 => [106, 124, 126, 128]
  | 106 => [107, 124, 127, 128]
  | 107 => [108, 112, 124, 128]
  | 108 => [109, 110, 111, 112, 125, 126, 127, 128]
  | 109 => [110, 112, 126, 128]
  | 110 => [111, 112, 127, 128]
  | 111 => [112, 128]
  | 112 => [113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  | 113 => [114, 124, 126, 128]
  | 114 => [115, 124, 127, 128]
  | 115 => [116, 120, 124, 128]
  | 116 => [117, 118, 119, 120, 125, 126, 127, 128]
  | 117 => [118, 120, 126, 128]
  | 118 => [119, 120, 127, 128]
  | 119 => [120, 128]
  | 120 => [121, 122, 123, 124, 125, 126, 127, 128]
  | 121 => [122, 124, 126, 128]
  | 122 => [123, 124, 127, 128]
  | 123 => [124, 128]
  | 124 => [125, 126, 127, 128]
  | 125 => [126, 128]
  | 126 => [127, 128]
  | 127 => [128]
  | _   => []

private def a7 (a b : ℕ) : ℕ :=
  if a = 128 then b
  else
    let r := a7Row a
    if r.length = 0 then 0 else r.getD ((b - 1) % r.length) 0

private def checkA7Row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let x := a7 a (b + 1)
    (a7 a (b + 2) == a7 x (a + 1)) && decide (a < x) && decide (x ≤ 128) && checkA7Row a b

private def checkA7One (a : ℕ) : Bool :=
  let L := (a7Row a).length
  decide (0 < L) && (a7 a 1 == a + 1) && checkA7Row a L

private def checkA7Range (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkA7One (lo + k) && checkA7Range lo k

private theorem checkA7_1 : checkA7Range 1 32 = true := by decide
private theorem checkA7_2 : checkA7Range 33 32 = true := by decide
private theorem checkA7_3 : checkA7Range 65 32 = true := by decide
private theorem checkA7_4 : checkA7Range 97 31 = true := by decide

private theorem checkA7Range_spec {lo len a : ℕ} (h : checkA7Range lo len = true)
    (hlo : lo ≤ a) (hhi : a < lo + len) : checkA7One a = true := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkA7Range, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show a < lo + k + 1 by omega) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkA7All_spec {a : ℕ} (ha0 : 0 < a) (han : a ≤ 127) :
    0 < (a7Row a).length ∧ a7 a 1 = a + 1 ∧ checkA7Row a (a7Row a).length = true := by
  have h1 : checkA7One a = true := by
    by_cases h32 : a < 33
    · exact checkA7Range_spec checkA7_1 (by omega) h32
    · by_cases h64 : a < 65
      · exact checkA7Range_spec checkA7_2 (by omega) h64
      · by_cases h96 : a < 97
        · exact checkA7Range_spec checkA7_3 (by omega) h96
        · exact checkA7Range_spec checkA7_4 (by omega) (by omega)
  simp only [checkA7One, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem checkA7Row_spec {a n b : ℕ} (h : checkA7Row a n = true) (hb : b < n) :
    a7 a (b + 2) = a7 (a7 a (b + 1)) (a + 1) ∧ a < a7 a (b + 1) ∧ a7 a (b + 1) ≤ 128 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA7Row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem a7_mod_period {a b : ℕ} (ha : a ≠ 128) (hL : 0 < (a7Row a).length) :
    a7 a (b + 1) = a7 a (b % (a7Row a).length + 1) := by
  simp only [a7, ha, ↓reduceIte, hL.ne', Nat.add_sub_cancel, Nat.mod_mod]

private theorem a7_mod_period_succ {a b : ℕ} (ha : a ≠ 128) (hL : 0 < (a7Row a).length) :
    a7 a (b + 2) = a7 a (b % (a7Row a).length + 2) := by
  have h1 : (b + 1) % (a7Row a).length = (b % (a7Row a).length + 1) % (a7Row a).length := by
    simp [Nat.add_mod]
  simp only [a7, ha, ↓reduceIte, hL.ne']
  change (a7Row a).getD ((b + 1) % (a7Row a).length) 0 =
    (a7Row a).getD ((b % (a7Row a).length + 1) % (a7Row a).length) 0
  rw [h1]

private theorem a7_eq_value :
    ∀ a b, 0 < a → a ≤ 128 → 0 < b → b ≤ 128 → a7 a b = value 128 a b := by
  have hmain : ∀ k, k < 128 → ∀ b, 0 < b → b ≤ 128 → a7 (128 - k) b = value 128 (128 - k) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb128
      cases k with
      | zero =>
        simp only [Nat.sub_zero, a7, ↓reduceIte]
        exact ((value_source 128).top hb hb128).symm
      | succ k =>
        set a := 128 - (k + 1)
        have ha_pos : 0 < a := by omega
        have ha_lt : a < 128 := by omega
        obtain ⟨hL, hfirst, hrow⟩ := checkA7All_spec ha_pos (by omega)
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero =>
            rw [hfirst]
            exact ((value_source 128).first ha_pos ha_lt).symm
          | succ b =>
            have hmod : b % (a7Row a).length < (a7Row a).length := Nat.mod_lt b hL
            obtain ⟨hrec, hgt, hle⟩ := checkA7Row_spec hrow hmod
            rw [← a7_mod_period ha_lt.ne hL, ← a7_mod_period_succ ha_lt.ne hL] at hrec
            rw [← a7_mod_period ha_lt.ne hL] at hgt hle
            have hprev : a7 a (b + 1) = value 128 a (b + 1) := ihb (by omega) (by omega)
            rw [hrec]
            set x := a7 a (b + 1)
            have hk' : 128 - x < k + 1 := by omega
            have hk'128 : 128 - x < 128 := by omega
            have hsub : 128 - (128 - x) = x := by omega
            have hhi := ih (128 - x) hk' hk'128 (a + 1) (by omega) (by omega)
            rw [hsub] at hhi
            rw [hhi, hprev]
            exact ((value_source 128).next ha_pos ha_lt (by omega) (by omega)).symm
  intro a b ha ha128 hb hb128
  have h := hmain (128 - a) (by omega) b hb hb128
  have hsub : 128 - (128 - a) = a := by omega
  rwa [hsub] at h

private theorem value128_of_a7 {a b c : ℕ} (ha : 0 < a) (ha' : a ≤ 128)
    (hb : 0 < b) (hb' : b ≤ 128) (heq : a7 a b = c) : value 128 a b = c :=
  (a7_eq_value a b ha ha' hb hb').symm.trans heq

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Local congruence for all products in `A_7` at the inclusive ceiling `γ 6`. -/
theorem agree_mul_six (z : Self ho) {a b c : ℕ}
    (ha : 0 < a) (ha' : a ≤ 128) (hb : 0 < b) (hb' : b ≤ 128)
    (heq : a7 a b = c) :
    RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6)
      ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  rw [← value128_of_a7 ha ha' hb hb' heq]
  have hhigh : gamma (Alg) z 6 < (Alg).crit (num (Alg) z 128) := by
    change gamma (Alg) z 6 < gamma (Alg) z 7
    exact RealizeAbstractTables.strict (Alg) z (show 6 < 7 by decide)
  exact RealizeAbstractTables.table_mul (Alg) z 128 hhigh a b ha ha' hb hb'

theorem match_mul_six (z : Self ho) {a b c : ℕ}
    (ha : 0 < a) (ha' : a ≤ 128) (hb : 0 < b) (hb' : b ≤ 128)
    (heq : a7 a b = c) {x : Set.Iio o}
    (hx : x < (Alg).crit (num (Alg) z a)) :
    RealizeAbstractRestriction.MatchAt (gamma (Alg) z 6)
      ((Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x))
      ((Alg).act (num (Alg) z c) x) := by
  have hact := (agree_mul_six z ha ha' hb hb' heq).act x
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix (num (Alg) z a) x hx
  have hlhs : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  rwa [hlhs] at hact

private theorem eq_of_match_lt {α : Type*} [LinearOrder α] {γ u v : α}
    (h : RealizeAbstractRestriction.MatchAt γ u v) (hu : u < γ) : v = u :=
  (h (.inl hu.le)).symm

private theorem ge_of_match_ge {α : Type*} [LinearOrder α] {γ u v : α}
    (h : RealizeAbstractRestriction.MatchAt γ u v) (hu : γ ≤ u) : γ ≤ v := by
  by_contra! hv
  exact hv.not_ge ((h (.inr hv.le)) ▸ hu)

private theorem gamma_lt (z : Self ho) {i j : ℕ} (h : i < j) :
    gamma (Alg) z i < gamma (Alg) z j :=
  RealizeAbstractTables.strict (Alg) z h

/-- Exact critical-point identity `crit(num a) = γ k` for all `a ≤ 64` with `2^k ‖ a` (`k ≤ 6`). -/
private theorem crit_num_pow2 (z : Self ho) (k : ℕ) :
    (Alg).crit (num (Alg) z (2 ^ k)) = gamma (Alg) z k := rfl

private theorem crit_num_ge_gamma_of_dvd (z : Self ho) {a k : ℕ}
    (ha : 0 < a) (hdvd : 2 ^ k ∣ a) :
    gamma (Alg) z k ≤ (Alg).crit (num (Alg) z a) := by
  by_contra! hlt
  have hmod : RealizeAbstractRestriction.Agree (Alg) ((Alg).crit (num (Alg) z a))
      (num (Alg) z a) (num (Alg) z (2 ^ k)) := by
    have htab := RealizeAbstractTables.table (Alg) z k hlt (shiftWord (a - 1))
    have hev : evalL k (shiftWord (a - 1)) = 2 ^ k := by
      rw [shiftWord_eval, Nat.sub_add_cancel ha]
      unfold PositiveResidue
      obtain ⟨q, rfl⟩ := hdvd
      have hq : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp at ha
        · exact hp
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hsub : 2 ^ k * q - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
        cases q with | zero => omega | succ q => simp [Nat.mul_succ]; omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k)]
      omega
    rwa [hev] at htab
  exact hlt.ne (hmod.crit (.inl le_rfl))

end LaverTableA7

/-! ## Section 2B. Exact `γ 6` Actions, Thresholds, and Universal Band Laws -/

section StageSixLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem crit_num_eq_gamma_of_a7 (z : Self ho) {a b c k : ℕ}
    (ha : 0 < a) (ha' : a ≤ 128) (hb : 0 < b) (hb' : b ≤ 128)
    (heq : a7 a b = c) (hk : k ≤ 6) (hdvd : 2 ^ k ∣ c) (hndvd : ¬ 2 ^ (k + 1) ∣ c)
    (hc : 0 < c) :
    (Alg).act (num (Alg) z a) ((Alg).crit (num (Alg) z b)) = gamma (Alg) z k := by
  have hag := agree_mul_six z ha ha' hb hb' heq
  have hge : gamma (Alg) z k ≤ (Alg).crit (num (Alg) z c) := crit_num_ge_gamma_of_dvd z hc hdvd
  have hc_eq : (Alg).crit (num (Alg) z c) = gamma (Alg) z k := by
    have hlow : gamma (Alg) z k < gamma (Alg) z (k + 1) := gamma_lt z (Nat.lt_succ_self k)
    have htab := RealizeAbstractTables.table (Alg) z (k + 1) hlow (shiftWord (c - 1))
    have hev : evalL (k + 1) (shiftWord (c - 1)) = 2 ^ k := by
      rw [shiftWord_eval, Nat.sub_add_cancel hc]
      unfold PositiveResidue
      obtain ⟨q, rfl⟩ := hdvd
      have hq_odd : q % 2 = 1 := by
        by_contra h
        apply hndvd
        have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨r, rfl⟩ := h2
        refine ⟨r, ?_⟩; rw [pow_succ]; ring
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hq_eq : q = 2 * (q / 2) + 1 := by omega
      have h1 : 2 ^ k * q - 1 = 2 ^ (k + 1) * (q / 2) + (2 ^ k - 1) := by
        have hmul : 2 ^ k * q = 2 ^ (k + 1) * (q / 2) + 2 ^ k := by
          conv_lhs => rw [hq_eq]
          rw [pow_succ]; ring
        omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
      omega
    rw [hev] at htab
    exact htab.crit (.inr le_rfl)
  have hle6 : (Alg).crit (num (Alg) z c) ≤ gamma (Alg) z 6 := by
    rw [hc_eq]; exact (RealizeAbstractTables.strict (Alg) z).monotone hk
  rw [← (Alg).crit_app]
  exact (hag.crit (.inr hle6)).trans hc_eq

/-- Universal dead-numeral criterion: if `64 ∣ a7 a (2 ^ k)` and `γ k ≤ x`, then `γ 6 ≤ a(x)`. -/
theorem act_ge_gamma_six_of_a7_dvd64 (z : Self ho) {a k : ℕ}
    (ha : 0 < a) (ha' : a ≤ 64) (hk : k ≤ 5) (h64 : 64 ∣ a7 a (2 ^ k))
    {x : Set.Iio o} (hx : gamma (Alg) z k ≤ x) :
    gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z a) x := by
  have hb : 0 < 2 ^ k := Nat.two_pow_pos k
  have hb' : 2 ^ k ≤ 128 := by
    have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hk
    omega
  have hag := agree_mul_six z ha (by omega) hb hb' (rfl : a7 a (2 ^ k) = a7 a (2 ^ k))
  have hc_pos : 0 < a7 a (2 ^ k) := by
    obtain ⟨_, _, hrow⟩ := checkA7All_spec (a := a) ha (by omega)
    rcases eq_or_lt_of_le ha' with rfl | hlt
    · have : a7 64 (2 ^ k) = 64 + 2 ^ k := by
        interval_cases k <;> decide
      omega
    · have hge : a < a7 a (2 ^ k) := by
        have h1 : 2 ^ k = (2 ^ k - 1) + 1 := by omega
        rw [h1, a7_mod_period (by omega) (checkA7All_spec ha (by omega)).1]
        exact (checkA7Row_spec hrow (Nat.mod_lt _ (checkA7All_spec ha (by omega)).1)).2.1
      omega
  have hcrit_ge : gamma (Alg) z 6 ≤ (Alg).crit (num (Alg) z (a7 a (2 ^ k))) :=
    crit_num_ge_gamma_of_dvd z hc_pos (show 2 ^ 6 ∣ a7 a (2 ^ k) from h64)
  have hge_app : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z a) (gamma (Alg) z k) := by
    rw [← crit_num_pow2 z k, ← (Alg).crit_app]
    by_contra! hlt
    exact hlt.not_ge ((hag.crit (.inl hlt.le)).symm ▸ hcrit_ge)
  exact hge_app.trans (((Alg).act_strictMono (num (Alg) z a)).monotone hx)

/-- Universal fixing lemma: if `2 ^ k ∣ a` and `x < γ k`, then `a(x) = x`. -/
theorem act_fix_of_dvd (z : Self ho) {a k : ℕ} (ha : 0 < a) (hdvd : 2 ^ k ∣ a)
    {x : Set.Iio o} (hx : x < gamma (Alg) z k) :
    (Alg).act (num (Alg) z a) x = x :=
  (Alg).crit_fix (num (Alg) z a) x (hx.trans_le (crit_num_ge_gamma_of_dvd z ha hdvd))

/-! ### Key Exact Critical-Point Actions -/

theorem act_num_two_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 3) = gamma (Alg) z 6 :=
  crit_num_eq_gamma_of_a7 z (a := 2) (b := 8) (c := 64) (k := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_three_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 3) = gamma (Alg) z 5 :=
  crit_num_eq_gamma_of_a7 z (a := 3) (b := 8) (c := 96) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_three_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 2) = gamma (Alg) z 4 :=
  crit_num_eq_gamma_of_a7 z (a := 3) (b := 4) (c := 80) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_three_gamma_one (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 1) = gamma (Alg) z 3 :=
  crit_num_eq_gamma_of_a7 z (a := 3) (b := 2) (c := 8) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_twelve_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 12) (gamma (Alg) z 2) = gamma (Alg) z 4 :=
  crit_num_eq_gamma_of_a7 z (a := 12) (b := 4) (c := 80) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_twelve_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 12) (gamma (Alg) z 3) = gamma (Alg) z 5 :=
  crit_num_eq_gamma_of_a7 z (a := 12) (b := 8) (c := 96) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_sixteen_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 4) = gamma (Alg) z 5 :=
  crit_num_eq_gamma_of_a7 z (a := 16) (b := 16) (c := 32) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_sixteen_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 5) = gamma (Alg) z 6 :=
  crit_num_eq_gamma_of_a7 z (a := 16) (b := 32) (c := 64) (k := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_thirtytwo_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 32) (gamma (Alg) z 5) = gamma (Alg) z 6 :=
  crit_num_eq_gamma_of_a7 z (a := 32) (b := 32) (c := 64) (k := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_four_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) = gamma (Alg) z 3 :=
  crit_num_eq_gamma_of_a7 z (a := 4) (b := 4) (c := 8) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_four_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 3) = gamma (Alg) z 4 :=
  crit_num_eq_gamma_of_a7 z (a := 4) (b := 8) (c := 112) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_eight_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 8) (gamma (Alg) z 3) = gamma (Alg) z 4 :=
  crit_num_eq_gamma_of_a7 z (a := 8) (b := 8) (c := 112) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_thirtyone_gamma_one (z : Self ho) :
    (Alg).act (num (Alg) z 31) (gamma (Alg) z 1) = gamma (Alg) z 6 :=
  crit_num_eq_gamma_of_a7 z (a := 31) (b := 2) (c := 64) (k := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_fifteen_gamma_one (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 1) = gamma (Alg) z 5 :=
  crit_num_eq_gamma_of_a7 z (a := 15) (b := 2) (c := 32) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_seven_gamma_one (z : Self ho) :
    (Alg).act (num (Alg) z 7) (gamma (Alg) z 1) = gamma (Alg) z 4 :=
  crit_num_eq_gamma_of_a7 z (a := 7) (b := 2) (c := 112) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem act_num_three_gamma_zero (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 0) = gamma (Alg) z 2 :=
  crit_num_eq_gamma_of_a7 z (a := 3) (b := 1) (c := 4) (k := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! ### Shifted Mover `num z 3` and Exact `γ 6` Threshold Laws -/

/-- `num (num z 3) k` agrees at `γ 6` with `num z (c_k)` for `k = 1..8`:
    `1 ↦ 3, 2 ↦ 12, 3 ↦ 15, 4 ↦ 48, 5 ↦ 51, 6 ↦ 60, 7 ↦ 63, 8 ↦ 64`. -/
private theorem num_succ_app (w : Self ho) {n : ℕ} (hn : 0 < n) :
    num (Alg) w (n + 1) = (Alg).app (num (Alg) w n) w := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem crit_num_8 (z : Self ho) : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := by
  have h := crit_num_pow2 z 3
  rwa [show (2 ^ 3 : ℕ) = 8 from rfl] at h

private theorem crit_num_16 (z : Self ho) : (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 := by
  have h := crit_num_pow2 z 4
  rwa [show (2 ^ 4 : ℕ) = 16 from rfl] at h

private theorem agree_shifted_three_two (z : Self ho) :
    RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6)
      (num (Alg) (num (Alg) z 3) 2) (num (Alg) z 12) := by
  rw [num_succ_app (num (Alg) z 3) (by decide : 0 < 1)]
  exact agree_mul_six z (a := 3) (b := 3) (c := 12) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem agree_shifted_three_eight (z : Self ho) :
    RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6)
      (num (Alg) (num (Alg) z 3) 8) (num (Alg) z 64) := by
  let w : Self ho := num (Alg) z 3
  have h2 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6) (num (Alg) w 2) (num (Alg) z 12) :=
    agree_shifted_three_two z
  have h3 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6) (num (Alg) w 3) (num (Alg) z 15) := by
    rw [num_succ_app w (by decide : 0 < 2)]
    exact (h2.right w).trans (agree_mul_six z (a := 12) (b := 3) (c := 15) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h4 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6) (num (Alg) w 4) (num (Alg) z 48) := by
    rw [num_succ_app w (by decide : 0 < 3)]
    exact (h3.right w).trans (agree_mul_six z (a := 15) (b := 3) (c := 48) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h5 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6) (num (Alg) w 5) (num (Alg) z 51) := by
    rw [num_succ_app w (by decide : 0 < 4)]
    exact (h4.right w).trans (agree_mul_six z (a := 48) (b := 3) (c := 51) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h6 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6) (num (Alg) w 6) (num (Alg) z 60) := by
    rw [num_succ_app w (by decide : 0 < 5)]
    exact (h5.right w).trans (agree_mul_six z (a := 51) (b := 3) (c := 60) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h7 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6) (num (Alg) w 7) (num (Alg) z 63) := by
    rw [num_succ_app w (by decide : 0 < 6)]
    exact (h6.right w).trans (agree_mul_six z (a := 60) (b := 3) (c := 63) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [num_succ_app w (by decide : 0 < 7)]
  exact (h7.right w).trans (agree_mul_six z (a := 63) (b := 3) (c := 64) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Exact critical shift: `gamma (num z 3) 3 = gamma z 6`. -/
theorem gamma_shifted_three_three (z : Self ho) :
    gamma (Alg) (num (Alg) z 3) 3 = gamma (Alg) z 6 := by
  change (Alg).crit (num (Alg) (num (Alg) z 3) (2 ^ 3)) = (Alg).crit (num (Alg) z (2 ^ 6))
  rw [show (2 ^ 3 : ℕ) = 8 from rfl, show (2 ^ 6 : ℕ) = 64 from rfl]
  exact (agree_shifted_three_eight z).crit (.inr (by
    change (Alg).crit (num (Alg) z 64) ≤ (Alg).crit (num (Alg) z (2 ^ 6))
    rw [show (2 ^ 6 : ℕ) = 64 from rfl]))

/-- `mu3 z < γ 4`. -/
theorem mu3_lt_gamma_four (z : Self ho) : mu3 z < gamma (Alg) z 4 := by
  have hk2 : (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3))) = gamma (Alg) z 4 := by
    have hc3 : (Alg).crit (num (Alg) z 3) = gamma (Alg) z 0 := by
      change (Alg).crit ((Alg).app (num (Alg) z 2) z) = k0 z
      rw [(Alg).crit_app]
      exact (Alg).crit_fix (num (Alg) z 2) (k0 z) (by
        change k0 z < (Alg).crit ((Alg).app z z); rw [(Alg).crit_app]; exact (Alg).crit_lt z)
    rw [hc3, act_num_three_gamma_zero, act_num_three_gamma_two]
  exact (mu_lt_k2 (num (Alg) z 3)).trans_eq hk2

/-- Exact `γ 6`-threshold for `num 3`: `3(x) < γ 6 ↔ x < mu3 z`. -/
theorem act_num_three_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 3) x < gamma (Alg) z 6 ↔ x < mu3 z := by
  rw [← gamma_shifted_three_three z]
  exact act_z_lt_gamma_three_iff (num (Alg) z 3) x

/-- Exact `γ 6`-threshold for `num 12`: `12(x) < γ 6 ↔ x < mu3 z`. -/
theorem act_num_twelve_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 12) x < gamma (Alg) z 6 ↔ x < mu3 z := by
  have hmatch := (agree_shifted_three_two z).act x
  rw [← act_num_two_lt_gamma_three_iff (num (Alg) z 3) x, gamma_shifted_three_three z]
  exact ⟨fun hlt => by rwa [hmatch (.inr hlt.le)], fun hlt => by rwa [← hmatch (.inl hlt.le)]⟩

/-- Exact `γ 6`-threshold for `num 4`: `4(x) < γ 6 ↔ x < mu4 z` (never lands in `[γ 5, γ 6)`!). -/
theorem act_num_four_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 4) x < gamma (Alg) z 6 ↔ x < mu4 z := by
  constructor
  · intro hlt
    by_contra! hge
    have h4mu : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 4) (mu4 z) := by
      rw [← act_num_three_mu z]
      change gamma (Alg) z 6 ≤ (Alg).act ((Alg).app (num (Alg) z 3) z) ((Alg).act (num (Alg) z 3) (mu z))
      rw [(Alg).act_app]
      by_contra! hlt'
      exact (mu3_lt_act_z_mu z).not_gt ((act_num_three_lt_gamma_six_iff z _).mp hlt')
    exact hlt.not_ge (h4mu.trans (((Alg).act_strictMono (num (Alg) z 4)).monotone hge))
  · intro hx
    exact ((act_num_four_lt_gamma_five_iff z x).mpr hx).trans (gamma_lt z (by decide))

/-- Exact `γ 6`-threshold for `num 8`: `8(x) < γ 6 ↔ x < mu4 z` (never lands in `[γ 5, γ 6)`!). -/
theorem act_num_eight_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 8) x < gamma (Alg) z 6 ↔ x < mu4 z := by
  constructor
  · intro hlt
    by_contra! hge
    have h8mu : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 8) (mu4 z) := by
      rw [← act_num_three_mu z]
      have h32 := (agree_mul_six z (a := 3) (b := 2) (c := 8) (by decide) (by decide) (by decide) (by decide) (by decide)).act
        ((Alg).act (num (Alg) z 3) (mu z))
      rw [(Alg).act_app, act_num_two_mu z] at h32
      have hge3 : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 3) (mu3 z) := by
        by_contra! hlt'
        exact (lt_irrefl (mu3 z)) ((act_num_three_lt_gamma_six_iff z (mu3 z)).mp hlt')
      exact ge_of_match_ge h32 hge3
    exact hlt.not_ge (h8mu.trans (((Alg).act_strictMono (num (Alg) z 8)).monotone hge))
  · intro hx
    exact ((act_num_eight_lt_gamma_five_iff z x).mpr hx).trans (gamma_lt z (by decide))

/-- Exact `γ 6`-threshold for `z = num 1`: `1(x) < γ 6 ↔ x < sigma z` (never lands in `[γ 5, γ 6)`!). -/
theorem act_z_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act z x < gamma (Alg) z 6 ↔ x < sigma z := by
  constructor
  · intro hlt
    by_contra! hge
    have hg3_lt : gamma (Alg) z 3 < (Alg).act z (mu z) :=
      ((gamma_three_lt_mu4 z).trans (mu4_lt_mu3 z)).trans (mu3_lt_act_z_mu z)
    have h1sig : gamma (Alg) z 6 < (Alg).act z (sigma z) := by
      rw [← act_num_two_gamma_three z]
      exact act_num_two_lt_act_z_sigma z hg3_lt
    exact hlt.not_ge (h1sig.le.trans (((Alg).act_strictMono z).monotone hge))
  · intro hx
    exact ((act_z_lt_gamma_five_iff z x).mpr hx).trans (gamma_lt z (by decide))

/-- Exact `γ 6`-threshold for `num 2`: `2(x) < γ 6 ↔ x < γ 3`. -/
theorem act_num_two_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < gamma (Alg) z 6 ↔ x < gamma (Alg) z 3 := by
  rw [← act_num_two_gamma_three z]
  exact ((Alg).act_strictMono (num (Alg) z 2)).lt_iff_lt

/-- Exact `γ 6`-threshold for `num 16`: `16(x) < γ 6 ↔ x < γ 5`. -/
theorem act_num_sixteen_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 16) x < gamma (Alg) z 6 ↔ x < gamma (Alg) z 5 := by
  rw [← act_num_sixteen_gamma_five z]
  exact ((Alg).act_strictMono (num (Alg) z 16)).lt_iff_lt

/-- Exact `γ 6`-threshold for `num 32`: `32(x) < γ 6 ↔ x < γ 5`. -/
theorem act_num_thirtytwo_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 32) x < gamma (Alg) z 6 ↔ x < gamma (Alg) z 5 := by
  rw [← act_num_thirtytwo_gamma_five z]
  exact ((Alg).act_strictMono (num (Alg) z 32)).lt_iff_lt

/-! ### Universal Ordering Laws on `[σ, γ 3)` and `[γ 3, mu4 z)` -/

/-- For any `y < γ 5`, `80(y) = 16(y) < γ 6`. -/
theorem act_num_eighty_eq_sixteen (z : Self ho) {y : Set.Iio o} (hy : y < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z 80) y = (Alg).act (num (Alg) z 16) y := by
  have h16y_lt : (Alg).act (num (Alg) z 16) y < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z y).mpr hy
  have hwrap := (RealizeAbstractTables.wrap (Alg) z 6 (RealizeAbstractTables.ladder (Alg) z 6) 16
    (by decide) (by decide)).act y
  rw [show (2 ^ 6 + 16 : ℕ) = 80 from rfl, show (2 ^ 6 : ℕ) = 64 from rfl] at hwrap
  have hfix64 : (Alg).act (num (Alg) z 64) y = y :=
    (Alg).crit_fix (num (Alg) z 64) _ (by
      have := hy.trans (gamma_lt z (by decide : 5 < 6))
      change y < (Alg).crit (num (Alg) z (2 ^ 6)) at this
      rwa [show (2 ^ 6 : ℕ) = 64 from rfl] at this)
  have hfix64' : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 16) y) =
      (Alg).act (num (Alg) z 16) y :=
    (Alg).crit_fix (num (Alg) z 64) _ (by
      have := h16y_lt
      change _ < (Alg).crit (num (Alg) z (2 ^ 6)) at this
      rwa [show (2 ^ 6 : ℕ) = 64 from rfl] at this)
  have happ64 : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y =
      (Alg).act (num (Alg) z 16) y := by
    conv_lhs => rw [← hfix64]
    rw [(Alg).act_app, hfix64']
  rw [happ64] at hwrap
  exact hwrap (.inr h16y_lt.le)

/-- On `x < γ 3`, `19(x) = 3(4(x)) < 2(σ)`. -/
theorem act_num_nineteen_eq_three_four (z : Self ho) {x : Set.Iio o} (hx : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 19) x = (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 4) x) := by
  have h3x_lt : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono (num (Alg) z 3) hx
  have h16_3x_lt : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z _).mpr h3x_lt
  have h19 : (Alg).act (num (Alg) z 19) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) :=
    eq_of_match_lt (match_mul_six z (a := 16) (b := 3) (c := 19)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [crit_num_16 z]; exact hx.trans (gamma_lt z (by decide)))) h16_3x_lt
  have h34_80 := (agree_mul_six z (a := 3) (b := 4) (c := 80)
    (by decide) (by decide) (by decide) (by decide) (by decide)).act ((Alg).act (num (Alg) z 3) x)
  rw [(Alg).act_app, act_num_eighty_eq_sixteen z h3x_lt] at h34_80
  rw [h19]
  exact (h34_80 (.inr h16_3x_lt.le)).symm

/-- On `[σ, γ 3)`, `19(x) < 2(x) < γ 6`. -/
theorem act_num_nineteen_lt_two_of_ge_sigma (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 19) x < (Alg).act (num (Alg) z 2) x := by
  rw [act_num_nineteen_eq_three_four z hhi]
  have h4x_lt : (Alg).act (num (Alg) z 4) x < mu3 z :=
    (act_z_lt_mu (num (Alg) z 4) (by
      change x < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2)
      rwa [act_num_four_gamma_two])).trans (mu4_lt_mu3 z)
  exact (act_num_three_lt_act_num_two_sigma z h4x_lt).trans_le
    (((Alg).act_strictMono (num (Alg) z 2)).monotone hlo)

/-- On `u < γ 3`, `12(u) = 4(4(u))`. -/
theorem act_num_twelve_eq_four_four_of_lt_gamma_three (z : Self ho) {u : Set.Iio o}
    (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 12) u = (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 4) u) := by
  have h4u_lt : (Alg).act (num (Alg) z 4) u < mu4 z :=
    act_z_lt_mu (num (Alg) z 4) (by
      change u < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2); rwa [act_num_four_gamma_two])
  have h44u_lt : (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 4) u) < gamma (Alg) z 5 :=
    (act_num_four_lt_gamma_five_iff z _).mpr h4u_lt
  have h8_4u : (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) u) =
      (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 4) u) := by
    have h44 := (agree_mul_six z (a := 4) (b := 4) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)).act ((Alg).act (num (Alg) z 4) u)
    rw [(Alg).act_app] at h44
    exact eq_of_match_lt h44 (h44u_lt.trans (gamma_lt z (by decide)))
  have h12u := match_mul_six z (a := 8) (b := 4) (c := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [crit_num_8 z]; exact hu)
  rw [h8_4u] at h12u
  exact eq_of_match_lt h12u (h44u_lt.trans (gamma_lt z (by decide)))

/-- On `x < mu4 z`, `20(x) ≤ 12(x)`, with equality iff `x ∈ range(4)`. -/
theorem act_num_twenty_le_twelve (z : Self ho) {x : Set.Iio o} (hx : x < mu4 z) :
    (Alg).act (num (Alg) z 20) x ≤ (Alg).act (num (Alg) z 12) x := by
  have h4x_lt : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 :=
    (act_num_four_lt_gamma_five_iff z x).mpr hx
  have h16_4x_lt : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z _).mpr h4x_lt
  have hx_g4 : x < gamma (Alg) z 4 := hx.trans (mu4_lt_gamma_four z)
  have h20 : (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) :=
    eq_of_match_lt (match_mul_six z (a := 16) (b := 4) (c := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [crit_num_16 z]; exact hx_g4)) h16_4x_lt
  have h12_4 : (Alg).act ((Alg).app (num (Alg) z 12) (num (Alg) z 4)) ((Alg).act (num (Alg) z 4) x) =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) := by
    have h124 := (agree_mul_six z (a := 12) (b := 4) (c := 80)
      (by decide) (by decide) (by decide) (by decide) (by decide)).act ((Alg).act (num (Alg) z 4) x)
    rw [act_num_eighty_eq_sixteen z h4x_lt] at h124
    exact h124 (.inr h16_4x_lt.le)
  rw [h20, ← h12_4]
  have hadj_lt : adj (num (Alg) z 4) x < gamma (Alg) z 3 := by
    obtain ⟨y, hy, hxy⟩ := lt_mu_exists (num (Alg) z 4) hx
    have hy3 : y < gamma (Alg) z 3 := by
      change y < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) at hy
      rwa [act_num_four_gamma_two] at hy
    exact ((adj_le_iff (num (Alg) z 4) x y).mpr hxy.le).trans_lt hy3
  have h4x_le : (Alg).act (num (Alg) z 4) x ≤ (Alg).act (num (Alg) z 12) (adj (num (Alg) z 4) x) := by
    rw [act_num_twelve_eq_four_four_of_lt_gamma_three z hadj_lt]
    exact ((Alg).act_strictMono (num (Alg) z 4)).monotone (le_act_adj (num (Alg) z 4) x)
  rcases h4x_le.eq_or_lt with heq | hlt
  · have hx_eq : (Alg).act (num (Alg) z 4) (adj (num (Alg) z 4) x) = x := by
      rw [act_num_twelve_eq_four_four_of_lt_gamma_three z hadj_lt] at heq
      exact (((Alg).act_strictMono (num (Alg) z 4)).injective heq).symm
    exact ((act_app_eq_act_iff (num (Alg) z 12) (num (Alg) z 4) _ x).mpr ⟨heq, hx_eq⟩).le
  · exact ((act_app_lt_act_iff (num (Alg) z 12) (num (Alg) z 4) _ x).mpr hlt).le

theorem act_num_twenty_eq_twelve_iff (z : Self ho) {x : Set.Iio o} (hx : x < mu4 z) :
    (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 12) x ↔
      ∃ u : Set.Iio o, (Alg).act (num (Alg) z 4) u = x := by
  have h4x_lt : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 :=
    (act_num_four_lt_gamma_five_iff z x).mpr hx
  have h16_4x_lt : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z _).mpr h4x_lt
  have hx_g4 : x < gamma (Alg) z 4 := hx.trans (mu4_lt_gamma_four z)
  have h20 : (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) :=
    eq_of_match_lt (match_mul_six z (a := 16) (b := 4) (c := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [crit_num_16 z]; exact hx_g4)) h16_4x_lt
  have h12_4 : (Alg).act ((Alg).app (num (Alg) z 12) (num (Alg) z 4)) ((Alg).act (num (Alg) z 4) x) =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) := by
    have h124 := (agree_mul_six z (a := 12) (b := 4) (c := 80)
      (by decide) (by decide) (by decide) (by decide) (by decide)).act ((Alg).act (num (Alg) z 4) x)
    rw [act_num_eighty_eq_sixteen z h4x_lt] at h124
    exact h124 (.inr h16_4x_lt.le)
  rw [h20, ← h12_4, act_app_eq_act_iff, act_adj_eq_iff_mem_range]
  constructor
  · exact fun h => h.2
  · intro hrng
    have hadj_eq : (Alg).act (num (Alg) z 4) (adj (num (Alg) z 4) x) = x :=
      (act_adj_eq_iff_mem_range (num (Alg) z 4) x).mpr hrng
    have hadj_lt : adj (num (Alg) z 4) x < gamma (Alg) z 3 := by
      obtain ⟨y, hy, hxy⟩ := lt_mu_exists (num (Alg) z 4) hx
      have hy3 : y < gamma (Alg) z 3 := by
        change y < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) at hy
        rwa [act_num_four_gamma_two] at hy
      exact ((adj_le_iff (num (Alg) z 4) x y).mpr hxy.le).trans_lt hy3
    refine ⟨?_, hrng⟩
    rw [act_num_twelve_eq_four_four_of_lt_gamma_three z hadj_lt, hadj_eq]

/-- On `x < mu3 z`, `12(x) ≤ 3(x)`, with equality iff `x ∈ range(3)`. -/
theorem act_num_twelve_le_three_of_lt_mu3 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 12) x ≤ (Alg).act (num (Alg) z 3) x := by
  have h3x_lt : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 6 :=
    (act_num_three_lt_gamma_six_iff z x).mpr hx
  have h12 : (Alg).act (num (Alg) z 12) x = (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x := by
    have h := (agree_mul_six z (a := 3) (b := 3) (c := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide)).act x
    exact (h (.inl ((self_app_le (num (Alg) z 3) x).trans_lt h3x_lt).le)).symm
  rw [h12]
  exact self_app_le (num (Alg) z 3) x

theorem act_num_twelve_eq_three_iff_of_lt_mu3 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x ↔
      ∃ u : Set.Iio o, (Alg).act (num (Alg) z 3) u = x := by
  have h3x_lt : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 6 :=
    (act_num_three_lt_gamma_six_iff z x).mpr hx
  have h12 : (Alg).act (num (Alg) z 12) x = (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x := by
    have h := (agree_mul_six z (a := 3) (b := 3) (c := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide)).act x
    exact (h (.inl ((self_app_le (num (Alg) z 3) x).trans_lt h3x_lt).le)).symm
  rw [h12]
  exact self_app_eq_iff_mem_range (num (Alg) z 3) x

/-- On `x < mu4 z`, `8(x) ≤ 4(x)`, with equality iff `x ∈ range(4)`. -/
theorem act_num_eight_le_four_of_lt_mu4 (z : Self ho) {x : Set.Iio o} (hx : x < mu4 z) :
    (Alg).act (num (Alg) z 8) x ≤ (Alg).act (num (Alg) z 4) x := by
  have h4x_lt : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 6 :=
    (act_num_four_lt_gamma_six_iff z x).mpr hx
  have h8 : (Alg).act (num (Alg) z 8) x = (Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4)) x := by
    have h := (agree_mul_six z (a := 4) (b := 4) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)).act x
    exact (h (.inl ((self_app_le (num (Alg) z 4) x).trans_lt h4x_lt).le)).symm
  rw [h8]
  exact self_app_le (num (Alg) z 4) x

theorem act_num_eight_eq_four_iff_of_lt_mu4 (z : Self ho) {x : Set.Iio o} (hx : x < mu4 z) :
    (Alg).act (num (Alg) z 8) x = (Alg).act (num (Alg) z 4) x ↔
      ∃ u : Set.Iio o, (Alg).act (num (Alg) z 4) u = x := by
  have h4x_lt : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 6 :=
    (act_num_four_lt_gamma_six_iff z x).mpr hx
  have h8 : (Alg).act (num (Alg) z 8) x = (Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4)) x := by
    have h := (agree_mul_six z (a := 4) (b := 4) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)).act x
    exact (h (.inl ((self_app_le (num (Alg) z 4) x).trans_lt h4x_lt).le)).symm
  rw [h8]
  exact self_app_eq_iff_mem_range (num (Alg) z 4) x

end StageSixLaws

/-! ## Section 3. The 21 Canonical Stage-6 Rank Profiles and Band Classification -/

section CanonicalAtlas6

private def rk6_R0 : Letters 6 → Option ℕ := fun _ => some 0

private def rk6_R1 : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 2 = 0 then some 0
  else if m % 4 = 1 then some 1
  else if m % 8 = 3 then some 2
  else if m % 16 = 7 then some 3
  else if m % 32 = 15 then some 4
  else if m = 31 then some 5
  else none

private def rk6_R2 : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 4 = 0 then some 0
  else if m % 8 = 1 || m % 8 = 2 then some 1
  else if m % 16 = 3 || m % 16 = 5 || m % 16 = 6 then some 2
  else if m % 32 = 7 || m % 32 = 11 || m % 32 = 13 || m % 32 = 14 then some 3
  else if m = 15 || m = 23 || m = 27 || m = 29 || m = 30 then some 4
  else none

private def rk6_R3 : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 4 = 0 then some 0
  else if m % 8 = 2 then some 1
  else if m % 8 = 1 then some 2
  else if m % 16 = 6 then some 3
  else if m % 16 = 5 then some 4
  else if m % 16 = 3 then some 5
  else if m % 32 = 14 then some 6
  else if m % 32 = 13 then some 7
  else if m % 32 = 11 then some 8
  else if m % 32 = 7 then some 9
  else if m = 30 then some 10
  else if m = 29 then some 11
  else if m = 27 then some 12
  else if m = 23 then some 13
  else if m = 15 then some 14
  else none

private def rk6_R4 : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 4 = 0 then some 0
  else if m % 16 = 3 then some 1
  else if m % 16 = 2 then some 2
  else if m % 16 = 1 then some 3
  else if m = 15 then some 4
  else none

private def rk6_R5a : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 || m = 3 || m = 35 || m = 2 || m = 34 || m = 1 || m = 33 then some 2
  else if m = 28 || m = 19 || m = 18 || m = 17 then some 3
  else none

private def rk6_R5b : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 then some 2
  else if m = 1 || m = 33 || m = 2 || m = 34 then some 3
  else if m = 3 || m = 35 then some 4
  else if m = 28 then some 5
  else if m = 17 || m = 18 then some 6
  else if m = 19 then some 7
  else none

private def rk6_R5c : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 2 || m = 34 || m = 12 || m = 44 then some 2
  else if m = 1 || m = 33 then some 3
  else if m = 3 || m = 35 then some 4
  else if m = 18 || m = 28 then some 5
  else if m = 17 then some 6
  else if m = 19 then some 7
  else none

private def rk6_R5d : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 then some 2
  else if m = 2 || m = 34 then some 3
  else if m = 1 || m = 33 then some 4
  else if m = 3 || m = 35 then some 5
  else if m = 28 then some 6
  else if m = 18 then some 7
  else if m = 17 then some 8
  else if m = 19 then some 9
  else none

private def rk6_R5e : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 then some 2
  else if m = 3 || m = 35 then some 3
  else if m = 2 || m = 34 then some 4
  else if m = 1 || m = 33 then some 5
  else if m = 28 then some 6
  else if m = 19 then some 7
  else if m = 18 then some 8
  else if m = 17 then some 9
  else none

private def rk6_R6 : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 then some 2
  else if m = 3 || m = 35 then some 3
  else if m = 28 then some 4
  else if m = 19 then some 5
  else if m = 2 then some 6
  else none

private def rk6_R7a : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 8 || m = 40 || m = 4 || m = 36 then some 1
  else if m = 24 || m = 20 || m = 12 || m = 3 then some 2
  else none

private def rk6_R7b : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 8 || m = 40 || m = 4 || m = 36 then some 1
  else if m = 24 || m = 20 || m = 12 then some 2
  else if m = 3 then some 3
  else none

private def rk6_R7c : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 8 || m = 40 then some 1
  else if m = 4 || m = 36 then some 2
  else if m = 24 then some 3
  else if m = 20 then some 4
  else if m = 12 || m = 3 then some 5
  else none

private def rk6_R7d : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 8 || m = 40 then some 1
  else if m = 4 || m = 36 then some 2
  else if m = 24 then some 3
  else if m = 20 then some 4
  else if m = 12 then some 5
  else if m = 3 then some 6
  else none

private def rk6_R8a : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 12 || m = 3 then some 1
  else none

private def rk6_R8b : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 12 then some 1
  else if m = 3 then some 2
  else none

private def rk6_R9 : Letters 6 → Option ℕ := fun a =>
  if (a.val + 1) % 16 = 0 then some 0 else none

private def rk6_R10 : Letters 6 → Option ℕ := fun a =>
  let m := a.val + 1
  if m = 32 || m = 64 then some 0
  else if m = 16 then some 1
  else none

private def rk6_R11 : Letters 6 → Option ℕ := fun a =>
  if a.val + 1 = 64 then some 0 else none

private def rk6_R12 : Letters 6 → Option ℕ := fun _ => none

private def canonicalAtlas6List : List (Signature 6) :=
  [sigOfRank 6 rk6_R0,  sigOfRank 6 rk6_R1,  sigOfRank 6 rk6_R2,  sigOfRank 6 rk6_R3,
   sigOfRank 6 rk6_R4,  sigOfRank 6 rk6_R5a, sigOfRank 6 rk6_R5b, sigOfRank 6 rk6_R5c,
   sigOfRank 6 rk6_R5d, sigOfRank 6 rk6_R5e, sigOfRank 6 rk6_R6,  sigOfRank 6 rk6_R7a,
   sigOfRank 6 rk6_R7b, sigOfRank 6 rk6_R7c, sigOfRank 6 rk6_R7d, sigOfRank 6 rk6_R8a,
   sigOfRank 6 rk6_R8b, sigOfRank 6 rk6_R9,  sigOfRank 6 rk6_R10, sigOfRank 6 rk6_R11,
   sigOfRank 6 rk6_R12]

/-- The canonical, mover- and rank-independent stage-6 atlas (21 pairwise-distinct signatures). -/
def canonicalAtlas6 : Finset (Signature 6) :=
  {sigOfRank 6 rk6_R0,  sigOfRank 6 rk6_R1,  sigOfRank 6 rk6_R2,  sigOfRank 6 rk6_R3,
   sigOfRank 6 rk6_R4,  sigOfRank 6 rk6_R5a, sigOfRank 6 rk6_R5b, sigOfRank 6 rk6_R5c,
   sigOfRank 6 rk6_R5d, sigOfRank 6 rk6_R5e, sigOfRank 6 rk6_R6,  sigOfRank 6 rk6_R7a,
   sigOfRank 6 rk6_R7b, sigOfRank 6 rk6_R7c, sigOfRank 6 rk6_R7d, sigOfRank 6 rk6_R8a,
   sigOfRank 6 rk6_R8b, sigOfRank 6 rk6_R9,  sigOfRank 6 rk6_R10, sigOfRank 6 rk6_R11,
   sigOfRank 6 rk6_R12}

private def sigKey6 (s : Signature 6) : List Bool :=
  [s.1 ⟨63, by decide⟩, s.1 ⟨31, by decide⟩, s.1 ⟨15, by decide⟩, s.1 ⟨11, by decide⟩,
   s.1 ⟨7, by decide⟩,  s.1 ⟨3, by decide⟩,  s.1 ⟨2, by decide⟩,  s.1 ⟨1, by decide⟩,
   s.1 ⟨0, by decide⟩,  s.1 ⟨14, by decide⟩, s.1 ⟨22, by decide⟩, s.1 ⟨30, by decide⟩,
   s.2 ⟨0, by decide⟩ ⟨1, by decide⟩,   s.2 ⟨1, by decide⟩ ⟨0, by decide⟩,
   s.2 ⟨0, by decide⟩ ⟨2, by decide⟩,   s.2 ⟨2, by decide⟩ ⟨0, by decide⟩,
   s.2 ⟨1, by decide⟩ ⟨2, by decide⟩,   s.2 ⟨2, by decide⟩ ⟨1, by decide⟩,
   s.2 ⟨11, by decide⟩ ⟨0, by decide⟩,  s.2 ⟨11, by decide⟩ ⟨2, by decide⟩,
   s.2 ⟨11, by decide⟩ ⟨19, by decide⟩, s.2 ⟨19, by decide⟩ ⟨11, by decide⟩,
   s.2 ⟨11, by decide⟩ ⟨23, by decide⟩, s.2 ⟨23, by decide⟩ ⟨11, by decide⟩,
   s.2 ⟨19, by decide⟩ ⟨23, by decide⟩, s.2 ⟨23, by decide⟩ ⟨19, by decide⟩,
   s.2 ⟨14, by decide⟩ ⟨22, by decide⟩, s.2 ⟨22, by decide⟩ ⟨14, by decide⟩,
   s.2 ⟨31, by decide⟩ ⟨15, by decide⟩, s.2 ⟨11, by decide⟩ ⟨1, by decide⟩]

private theorem canonicalAtlas6List_nodup : canonicalAtlas6List.Nodup :=
  List.Nodup.of_map sigKey6 (by decide)

/-- Exact cardinality of the canonical stage-6 atlas (pure kernel `decide`, zero `native_decide`). -/
theorem canonicalAtlas6_card : canonicalAtlas6.card = 21 := by
  have heq : canonicalAtlas6 = canonicalAtlas6List.toFinset := by
    simp [canonicalAtlas6, canonicalAtlas6List]
  rw [heq, List.toFinset_card_of_nodup canonicalAtlas6List_nodup]
  rfl

end CanonicalAtlas6

section Stage5To6Lifting

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private def rk5_R0 : Letters 5 → Option ℕ := fun _ => some 0
private def rk5_R1 : Letters 5 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 2 = 0 then some 0
  else if m % 4 = 1 then some 1
  else if m % 8 = 3 then some 2
  else if m % 16 = 7 then some 3
  else if m = 15 then some 4
  else none
private def rk5_R2 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 => some 0
  | 1 | 2 | 9 | 10 | 17 | 18 | 25 | 26 => some 1
  | 3 | 5 | 6 | 19 | 21 | 22 => some 2
  | 7 | 11 | 13 | 14 => some 3
  | _ => none
private def rk5_R3 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 => some 0
  | 2 | 10 | 18 | 26 => some 1
  | 1 | 9 | 17 | 25 => some 2
  | 6 | 22 => some 3
  | 5 | 21 => some 4
  | 3 | 19 => some 5
  | 14 => some 6
  | 13 => some 7
  | 11 => some 8
  | 7 => some 9
  | _ => none
private def rk5_R4 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 => some 0
  | 3 | 19 => some 1
  | 2 | 18 => some 2
  | 1 | 17 => some 3
  | _ => none
private def rk5_R5a : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 1 | 2 | 3 | 12 => some 2
  | _ => none
private def rk5_R5b : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 1 | 2 => some 3
  | 3 => some 4
  | _ => none
private def rk5_R5c : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 2 | 12 => some 2
  | 1 => some 3
  | 3 => some 4
  | _ => none
private def rk5_R5d : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 2 => some 3
  | 1 => some 4
  | 3 => some 5
  | _ => none
private def rk5_R5e : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 3 => some 3
  | 2 => some 4
  | 1 => some 5
  | _ => none
private def rk5_R6 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 | 24 | 32 => some 0
  | 4 | 20 => some 1
  | 12 => some 2
  | 3 => some 3
  | _ => none
private def rk5_R7a : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 16 | 32 => some 0
  | 4 | 8 => some 1
  | _ => none
private def rk5_R7b : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 16 | 32 => some 0
  | 8 => some 1
  | 4 => some 2
  | _ => none
private def rk5_R8 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 16 | 32 => some 0
  | _ => none
private def rk5_R9 : Letters 5 → Option ℕ := fun a =>
  match a.val + 1 with
  | 32 => some 0
  | _ => none
private def rk5_R10 : Letters 5 → Option ℕ := fun _ => none

private theorem canonicalAtlas5_eq :
    canonicalAtlas5 =
      {sigOfRank 5 rk5_R0,  sigOfRank 5 rk5_R1,  sigOfRank 5 rk5_R2,  sigOfRank 5 rk5_R3,
       sigOfRank 5 rk5_R4,  sigOfRank 5 rk5_R5a, sigOfRank 5 rk5_R5b, sigOfRank 5 rk5_R5c,
       sigOfRank 5 rk5_R5d, sigOfRank 5 rk5_R5e, sigOfRank 5 rk5_R6,  sigOfRank 5 rk5_R7a,
       sigOfRank 5 rk5_R7b, sigOfRank 5 rk5_R8,  sigOfRank 5 rk5_R9,  sigOfRank 5 rk5_R10} := by
  decide

/-! ### Power-of-Two Shift & Action Helpers at Stage 6 -/

private theorem crit_num_4 (z : Self ho) : (Alg).crit (num (Alg) z 4) = gamma (Alg) z 2 := by
  have h := crit_num_pow2 z 2; rwa [show (2 ^ 2 : ℕ) = 4 from rfl] at h

private theorem crit_num_12 (z : Self ho) : (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 := by
  have hlow : gamma (Alg) z 2 < gamma (Alg) z 3 := gamma_lt z (by decide)
  have htab := RealizeAbstractTables.table (Alg) z 3 hlow (shiftWord 11)
  have hev : evalL 3 (shiftWord 11) = 4 := by rw [shiftWord_eval]; decide
  rw [hev] at htab
  exact (htab.crit (.inr (by rw [crit_num_4 z]))).trans (crit_num_4 z)

private theorem crit_num_32 (z : Self ho) : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 := by
  have h := crit_num_pow2 z 5; rwa [show (2 ^ 5 : ℕ) = 32 from rfl] at h

private theorem crit_num_64 (z : Self ho) : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := by
  have h := crit_num_pow2 z 6; rwa [show (2 ^ 6 : ℕ) = 64 from rfl] at h

private theorem act_fix_of_dvd' (z : Self ho) {m k : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m)
    {x : Set.Iio o} (hx : x < gamma (Alg) z k) :
    (Alg).act (num (Alg) z m) x = x :=
  (Alg).crit_fix (num (Alg) z m) x (hx.trans_le (crit_num_ge_gamma_of_dvd z hm hdvd))

private theorem a7_32_add : ∀ k, 1 ≤ k → k ≤ 31 → a7 32 k = 32 + k := by decide
private theorem a7_16_add : ∀ k, 1 ≤ k → k ≤ 15 → a7 16 k = 16 + k := by decide
private theorem a7_12_add : ∀ k, 1 ≤ k → k ≤ 3 → a7 12 k = 12 + k := by decide
private theorem a7_4_add : ∀ k, 1 ≤ k → k ≤ 3 → a7 4 k = 4 + k := by decide

private theorem act_add_32_lt (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 5)
    (hkx : (Alg).act (num (Alg) z k) x < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z (32 + k)) x = (Alg).act (num (Alg) z k) x := by
  have hm := match_mul_six z (a := 32) (b := k) (c := 32 + k)
    (by decide) (by decide) (by omega) (by omega) (a7_32_add k hk1 hk31)
    (by rw [crit_num_32 z]; exact hx)
  have hfix : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z k) x) =
      (Alg).act (num (Alg) z k) x :=
    (Alg).crit_fix (num (Alg) z 32) _ (by rw [crit_num_32 z]; exact hkx)
  rw [hfix] at hm
  exact eq_of_match_lt hm (hkx.trans (gamma_lt z (by decide)))

private theorem act_add_32_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 5)
    (hkx : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (32 + k)) x := by
  have hm := match_mul_six z (a := 32) (b := k) (c := 32 + k)
    (by decide) (by decide) (by omega) (by omega) (a7_32_add k hk1 hk31)
    (by rw [crit_num_32 z]; exact hx)
  apply ge_of_match_ge hm
  rw [← act_num_thirtytwo_gamma_five z]
  exact ((Alg).act_strictMono (num (Alg) z 32)).monotone hkx

private theorem act_add_16_eq (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k ≤ 15)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 4)
    (hkx : (Alg).act (num (Alg) z k) x < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z (16 + k)) x =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z k) x) := by
  have hm := match_mul_six z (a := 16) (b := k) (c := 16 + k)
    (by decide) (by decide) (by omega) (by omega) (a7_16_add k hk1 hk15)
    (by rw [crit_num_16 z]; exact hx)
  exact eq_of_match_lt hm ((act_num_sixteen_lt_gamma_six_iff z _).mpr hkx)

private theorem act_add_16_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k ≤ 15)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 4)
    (hkx : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (16 + k)) x := by
  have hm := match_mul_six z (a := 16) (b := k) (c := 16 + k)
    (by decide) (by decide) (by omega) (by omega) (a7_16_add k hk1 hk15)
    (by rw [crit_num_16 z]; exact hx)
  apply ge_of_match_ge hm
  rw [← act_num_sixteen_gamma_five z]
  exact ((Alg).act_strictMono (num (Alg) z 16)).monotone hkx

private theorem act_add_12_eq (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 2)
    (hkx : (Alg).act (num (Alg) z k) x < mu3 z) :
    (Alg).act (num (Alg) z (12 + k)) x =
      (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z k) x) := by
  have hm := match_mul_six z (a := 12) (b := k) (c := 12 + k)
    (by decide) (by decide) (by omega) (by omega) (a7_12_add k hk1 hk3)
    (by rw [crit_num_12 z]; exact hx)
  exact eq_of_match_lt hm ((act_num_twelve_lt_gamma_six_iff z _).mpr hkx)

private theorem act_add_12_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 2)
    (hkx : mu3 z ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (12 + k)) x := by
  have hm := match_mul_six z (a := 12) (b := k) (c := 12 + k)
    (by decide) (by decide) (by omega) (by omega) (a7_12_add k hk1 hk3)
    (by rw [crit_num_12 z]; exact hx)
  apply ge_of_match_ge hm
  by_contra! hlt
  exact hkx.not_gt ((act_num_twelve_lt_gamma_six_iff z _).mp hlt)

private theorem act_add_4_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 2)
    (hkx : mu4 z ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (4 + k)) x := by
  have hm := match_mul_six z (a := 4) (b := k) (c := 4 + k)
    (by decide) (by decide) (by omega) (by omega) (a7_4_add k hk1 hk3)
    (by rw [crit_num_4 z]; exact hx)
  apply ge_of_match_ge hm
  by_contra! hlt
  exact hkx.not_gt ((act_num_four_lt_gamma_six_iff z _).mp hlt)

private theorem act_add_8_ge (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (heq : a7 8 k = 8 + k) {x : Set.Iio o} (hx : x < gamma (Alg) z 3)
    (hkx : mu4 z ≤ (Alg).act (num (Alg) z k) x) :
    gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (8 + k)) x := by
  have hm := match_mul_six z (a := 8) (b := k) (c := 8 + k)
    (by decide) (by decide) (by omega) (by omega) heq
    (by rw [crit_num_8 z]; exact hx)
  apply ge_of_match_ge hm
  by_contra! hlt
  exact hkx.not_gt ((act_num_eight_lt_gamma_six_iff z _).mp hlt)

/-- For every `x < γ 2`, `3(x) < mu3 z` (since `mu3 z = 2(mu z) = sup_{w < γ 2} 3(w)`). -/
theorem act_num_three_lt_mu3_of_lt_gamma_two (z : Self ho) {x : Set.Iio o}
    (hx : x < gamma (Alg) z 2) : (Alg).act (num (Alg) z 3) x < mu3 z := by
  rw [← act_num_two_mu z]
  have hsup := (act_sup_of_strict_sup (num (Alg) z 2) z
    (fun y hy => act_z_lt_mu z hy) (fun w hw => lt_mu_exists z hw)).1
  have hx' : x < (Alg).act (num (Alg) z 2) (k1 z) := by
    have h2 : (Alg).act (num (Alg) z 2) (k1 z) = gamma (Alg) z 2 := by
      have hc2 : (Alg).crit (num (Alg) z 2) = k1 z := (Alg).crit_app z z
      have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
        (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
      have h30 : (Alg).act (num (Alg) z 3) (k0 z) = (Alg).act (num (Alg) z 2) (k1 z) := by
        change (Alg).act ((Alg).app (num (Alg) z 2) z) (k0 z) =
          (Alg).act (num (Alg) z 2) ((Alg).act z (k0 z))
        conv_lhs => rw [← hfix, (Alg).act_app]
      rw [← h30]
      exact act_num_three_gamma_zero z
    rwa [h2]
  exact hsup x hx'

private theorem mu_lt_gamma_two (z : Self ho) : mu z < gamma (Alg) z 2 := by
  have h := mu_lt_k2 z
  have hk2 : (Alg).act z ((Alg).act z (k0 z)) = gamma (Alg) z 2 := by
    have hc2 : (Alg).crit (num (Alg) z 2) = k1 z := (Alg).crit_app z z
    have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
      (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
    have h30 : (Alg).act (num (Alg) z 3) (k0 z) = (Alg).act z ((Alg).act z (k0 z)) := by
      change (Alg).act ((Alg).app (num (Alg) z 2) z) (k0 z) = _
      conv_lhs => rw [← hfix, (Alg).act_app]
      change (Alg).act ((Alg).app z z) ((Alg).act z (k0 z)) = _
      rw [(Alg).act_app]
    rw [← h30]; exact act_num_three_gamma_zero z
  exact h.trans_eq hk2

/-- On `x < mu z`, `23(x) ≤ 15(x)`, with equality iff `x ∈ range(1)`. -/
theorem act_num_twentythree_le_fifteen (z : Self ho) {x : Set.Iio o} (hx : x < mu z) :
    (Alg).act (num (Alg) z 23) x ≤ (Alg).act (num (Alg) z 15) x := by
  have hx2 : x < gamma (Alg) z 2 := hx.trans (mu_lt_gamma_two z)
  have h3x : (Alg).act (num (Alg) z 3) x < mu4 z := act_num_three_lt_mu4_of_lt_mu z hx
  have h3x4 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 4 := h3x.trans (mu4_lt_gamma_four z)
  have h7x : (Alg).act (num (Alg) z 7) x = (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) x) :=
    eq_of_match_lt (match_mul_six z (a := 4) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [crit_num_4 z]; exact hx2))
      ((act_num_four_lt_gamma_six_iff z _).mpr h3x)
  have h7x5 : (Alg).act (num (Alg) z 7) x < gamma (Alg) z 5 := by
    rw [h7x]; exact (act_num_four_lt_gamma_five_iff z _).mpr h3x
  have h23 : (Alg).act (num (Alg) z 23) x = (Alg).act (num (Alg) z 20) ((Alg).act (num (Alg) z 3) x) := by
    rw [act_add_16_eq z (k := 7) (by decide) (by decide) (hx2.trans (gamma_lt z (by decide))) h7x5, h7x]
    symm
    exact act_add_16_eq z (k := 4) (by decide) (by decide) h3x4 ((act_num_four_lt_gamma_five_iff z _).mpr h3x)
  have h15 : (Alg).act (num (Alg) z 15) x = (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) x) :=
    act_add_12_eq z (k := 3) (by decide) (by decide) hx2 (h3x.trans (mu4_lt_mu3 z))
  rw [h23, h15]
  exact act_num_twenty_le_twelve z h3x

theorem act_num_twentythree_eq_fifteen_iff (z : Self ho) {x : Set.Iio o} (hx : x < mu z) :
    (Alg).act (num (Alg) z 23) x = (Alg).act (num (Alg) z 15) x ↔
      ∃ u : Set.Iio o, (Alg).act z u = x := by
  have hx2 : x < gamma (Alg) z 2 := hx.trans (mu_lt_gamma_two z)
  have h3x : (Alg).act (num (Alg) z 3) x < mu4 z := act_num_three_lt_mu4_of_lt_mu z hx
  have h3x4 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 4 := h3x.trans (mu4_lt_gamma_four z)
  have h7x : (Alg).act (num (Alg) z 7) x = (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) x) :=
    eq_of_match_lt (match_mul_six z (a := 4) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [crit_num_4 z]; exact hx2))
      ((act_num_four_lt_gamma_six_iff z _).mpr h3x)
  have h7x5 : (Alg).act (num (Alg) z 7) x < gamma (Alg) z 5 := by
    rw [h7x]; exact (act_num_four_lt_gamma_five_iff z _).mpr h3x
  have h23 : (Alg).act (num (Alg) z 23) x = (Alg).act (num (Alg) z 20) ((Alg).act (num (Alg) z 3) x) := by
    rw [act_add_16_eq z (k := 7) (by decide) (by decide) (hx2.trans (gamma_lt z (by decide))) h7x5, h7x]
    symm
    exact act_add_16_eq z (k := 4) (by decide) (by decide) h3x4 ((act_num_four_lt_gamma_five_iff z _).mpr h3x)
  have h15 : (Alg).act (num (Alg) z 15) x = (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) x) :=
    act_add_12_eq z (k := 3) (by decide) (by decide) hx2 (h3x.trans (mu4_lt_mu3 z))
  rw [h23, h15, act_num_twenty_eq_twelve_iff z h3x]
  constructor
  · rintro ⟨v, hv⟩
    change (Alg).act ((Alg).app (num (Alg) z 3) z) v = (Alg).act (num (Alg) z 3) x at hv
    have hiff := (act_app_eq_act_iff (num (Alg) z 3) z v x).mp hv
    exact ⟨adj z x, hiff.2⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(Alg).act (num (Alg) z 3) u, (Alg).act_app (num (Alg) z 3) z u⟩

/-! ### Universal Stage-5-to-Stage-6 Lifter -/

private theorem rk5_alive_of_sig {z : Self ho} {x : Set.Iio o} {rk5 : Letters 5 → Option ℕ}
    (h5 : sig z 5 x = sigOfRank 5 rk5) (a : Letters 5) {r : ℕ} (hr : rk5 a = some r) :
    (Alg).act (num (Alg) z (a.val + 1)) x < gamma (Alg) z 5 := by
  have hal := congrFun (congrArg Prod.fst h5) a
  simp only [sig, sigOfRank, hr, output, Option.isSome_some, decide_eq_true_eq] at hal
  exact hal

private theorem rk5_dead_of_sig {z : Self ho} {x : Set.Iio o} {rk5 : Letters 5 → Option ℕ}
    (h5 : sig z 5 x = sigOfRank 5 rk5) (a : Letters 5) (hr : rk5 a = none) :
    gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z (a.val + 1)) x := by
  have hal := congrFun (congrArg Prod.fst h5) a
  simp only [sig, sigOfRank, hr, output, Option.isSome_none, decide_eq_false_iff_not, not_lt] at hal
  exact hal

private theorem rk5_lt_iff_of_sig {z : Self ho} {x : Set.Iio o} {rk5 : Letters 5 → Option ℕ}
    (h5 : sig z 5 x = sigOfRank 5 rk5) {a b : Letters 5} {r1 r2 : ℕ}
    (ha : rk5 a = some r1) (hb : rk5 b = some r2) :
    (Alg).act (num (Alg) z (a.val + 1)) x < (Alg).act (num (Alg) z (b.val + 1)) x ↔ r1 < r2 := by
  have hlt := congrFun (congrFun (congrArg Prod.snd h5) a) b
  have hal_a := rk5_alive_of_sig h5 a ha
  have hal_b := rk5_alive_of_sig h5 b hb
  simp only [sig, sigOfRank, ha, hb, output, hal_a, hal_b, and_true, decide_eq_decide] at hlt
  exact hlt

private theorem rk5_eq_of_sig {z : Self ho} {x : Set.Iio o} {rk5 : Letters 5 → Option ℕ}
    (h5 : sig z 5 x = sigOfRank 5 rk5) {a b : Letters 5} {r : ℕ}
    (ha : rk5 a = some r) (hb : rk5 b = some r) :
    (Alg).act (num (Alg) z (a.val + 1)) x = (Alg).act (num (Alg) z (b.val + 1)) x := by
  rcases lt_trichotomy ((Alg).act (num (Alg) z (a.val + 1)) x)
      ((Alg).act (num (Alg) z (b.val + 1)) x) with h | h | h
  · exact ((lt_irrefl r) ((rk5_lt_iff_of_sig h5 ha hb).mp h)).elim
  · exact h
  · exact ((lt_irrefl r) ((rk5_lt_iff_of_sig h5 hb ha).mp h)).elim

private theorem sig6_eq_of_stage5 (z : Self ho) {x : Set.Iio o} (hx5 : x < gamma (Alg) z 5)
    (K5 M : ℕ) (rk5 : Letters 5 → Option ℕ) (rk6 : Letters 6 → Option ℕ)
    (h5 : sig z 5 x = sigOfRank 5 rk5)
    (hrk5_lt : ∀ a : Letters 5, ∀ r, rk5 a = some r → r < K5)
    (hrk5_31 : rk5 ⟨31, by decide⟩ = some 0)
    (hrk6_lo : ∀ a : Letters 5, ∀ r, rk5 a = some r → rk6 ⟨a.val, by omega⟩ = some r)
    (hrk6_hi : ∀ a : Letters 5, a.val < 31 → rk6 ⟨a.val + 32, by omega⟩ = rk5 a)
    (hrk6_63 : rk6 ⟨63, by decide⟩ = some 0)
    (w : ℕ → Set.Iio o)
    (hw_lo : ∀ j, j < M → gamma (Alg) z 5 ≤ w j)
    (hw_hi : ∀ j, j < M → w j < gamma (Alg) z 6)
    (hw_mono : ∀ i j, i < j → j < M → w i < w j)
    (hnew : ∀ a : Letters 5, rk5 a = none →
      match rk6 ⟨a.val, by omega⟩ with
      | none => gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (a.val + 1)) x
      | some r => K5 ≤ r ∧ r < K5 + M ∧ (Alg).act (num (Alg) z (a.val + 1)) x = w (r - K5)) :
    sig z 6 x = sigOfRank 6 rk6 := by
  have hw_lt_iff : ∀ i j, i < M → j < M → (w i < w j ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact (lt_irrefl _ h).elim
      · exact ((hw_mono j i hji hi).trans h |> lt_irrefl _).elim
    · exact fun hij => hw_mono i j hij hj
  have hclass : ∀ a : Letters 6,
      match rk6 a with
      | none => gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (a.val + 1)) x
      | some r =>
        (r < K5 ∧ ∃ a5 : Letters 5, rk5 a5 = some r ∧
          (Alg).act (num (Alg) z (a.val + 1)) x = (Alg).act (num (Alg) z (a5.val + 1)) x ∧
          (Alg).act (num (Alg) z (a.val + 1)) x < gamma (Alg) z 5) ∨
        (K5 ≤ r ∧ r < K5 + M ∧ (Alg).act (num (Alg) z (a.val + 1)) x = w (r - K5)) := by
    intro a
    by_cases hlt32 : a.val < 32
    · let a5 : Letters 5 := ⟨a.val, hlt32⟩
      cases hr : rk5 a5 with
      | some r =>
        have h6 : rk6 a = some r := hrk6_lo a5 r hr
        rw [h6]
        exact Or.inl ⟨hrk5_lt a5 r hr, a5, hr, rfl, rk5_alive_of_sig h5 a5 hr⟩
      | none =>
        have hn := hnew a5 hr
        cases h6 : rk6 a with
        | none => rw [show rk6 ⟨a5.val, by omega⟩ = none from h6] at hn; exact hn
        | some r =>
          rw [show rk6 ⟨a5.val, by omega⟩ = some r from h6] at hn
          exact Or.inr hn
    · by_cases h63 : a.val = 63
      · have ha63 : a = ⟨63, by decide⟩ := Fin.ext h63
        rw [ha63, hrk6_63]
        refine Or.inl ⟨hrk5_lt ⟨31, by decide⟩ 0 hrk5_31, ⟨31, by decide⟩, hrk5_31, ?_, ?_⟩
        · rw [act_fix_of_dvd' z (m := 64) (k := 6) (by decide) (by decide) (hx5.trans (gamma_lt z (by decide))),
              act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5]
        · rw [act_fix_of_dvd' z (m := 64) (k := 6) (by decide) (by decide) (hx5.trans (gamma_lt z (by decide)))]
          exact hx5
      · have hlt31 : a.val - 32 < 31 := by omega
        let a5 : Letters 5 := ⟨a.val - 32, by omega⟩
        have haeq : a = ⟨a5.val + 32, by omega⟩ := Fin.ext (by simp [a5]; omega)
        have h6 : rk6 a = rk5 a5 := by rw [haeq]; exact hrk6_hi a5 hlt31
        rw [h6]
        have hsum : a.val + 1 = 32 + (a5.val + 1) := by simp [a5]; omega
        rw [hsum]
        cases hr : rk5 a5 with
        | none =>
          exact act_add_32_ge z (by omega) (by omega) hx5 (rk5_dead_of_sig h5 a5 hr)
        | some r =>
          have hal := rk5_alive_of_sig h5 a5 hr
          have heq := act_add_32_lt z (by omega) (by omega) hx5 hal
          exact Or.inl ⟨hrk5_lt a5 r hr, a5, hr, heq, heq.symm ▸ hal⟩
  have hlt6_of_some : ∀ a : Letters 6, ∀ r, rk6 a = some r →
      (Alg).act (num (Alg) z (a.val + 1)) x < gamma (Alg) z 6 := by
    intro a r hr
    have hc := hclass a; rw [hr] at hc
    rcases hc with ⟨_, _, _, _, hlt5⟩ | ⟨hk, hkm, heq⟩
    · exact hlt5.trans (gamma_lt z (by decide))
    · rw [heq]; exact hw_hi (r - K5) (by omega)
  ext a b
  · simp only [sig, sigOfRank, output]
    have hc := hclass a
    cases hr : rk6 a with
    | none => rw [hr] at hc; simp [hc.not_gt]
    | some r => simp [hlt6_of_some a r hr]
  · simp only [sig, sigOfRank, output]
    have hca := hclass a; have hcb := hclass b
    cases hra : rk6 a with
    | none => rw [hra] at hca; simp [hca.not_gt]
    | some r1 =>
      rw [hra] at hca
      cases hrb : rk6 b with
      | none => rw [hrb] at hcb; simp [hcb.not_gt]
      | some r2 =>
        rw [hrb] at hcb
        simp only [hlt6_of_some a r1 hra, hlt6_of_some b r2 hrb, and_true, decide_eq_decide]
        rcases hca with ⟨hr1, a5, ha5, heqa, hlt5a⟩ | ⟨hr1lo, hr1hi, heqa⟩
        · rcases hcb with ⟨hr2, b5, hb5, heqb, hlt5b⟩ | ⟨hr2lo, hr2hi, heqb⟩
          · rw [heqa, heqb]; exact rk5_lt_iff_of_sig h5 ha5 hb5
          · have hlt_val : (Alg).act (num (Alg) z (a.val + 1)) x < (Alg).act (num (Alg) z (b.val + 1)) x :=
              hlt5a.trans_le (heqb ▸ hw_lo (r2 - K5) (by omega))
            exact ⟨fun _ => by omega, fun _ => hlt_val⟩
        · rcases hcb with ⟨hr2, b5, hb5, heqb, hlt5b⟩ | ⟨hr2lo, hr2hi, heqb⟩
          · have hgt_val : (Alg).act (num (Alg) z (b.val + 1)) x < (Alg).act (num (Alg) z (a.val + 1)) x :=
              hlt5b.trans_le (heqa ▸ hw_lo (r1 - K5) (by omega))
            exact ⟨fun h => (hgt_val.not_gt h).elim, fun h => by omega⟩
          · rw [heqa, heqb, hw_lt_iff (r1 - K5) (r2 - K5) (by omega) (by omega)]
            omega

/-- Universal lower-bound criterion from `A_7`: if `2 ^ p ∣ a7 a (2 ^ k)` (`p ≤ 6`) and `γ k ≤ x`,
    then `γ p ≤ a(x)`. -/
private theorem act_ge_gamma_of_a7_dvd (z : Self ho) {a k p : ℕ}
    (ha : 0 < a) (ha' : a ≤ 64) (hk : k ≤ 5) (hp : p ≤ 6) (hdvd : 2 ^ p ∣ a7 a (2 ^ k))
    {x : Set.Iio o} (hx : gamma (Alg) z k ≤ x) :
    gamma (Alg) z p ≤ (Alg).act (num (Alg) z a) x := by
  have hb : 0 < 2 ^ k := Nat.two_pow_pos k
  have hb' : 2 ^ k ≤ 128 := by
    have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hk
    omega
  have hag := agree_mul_six z ha (by omega) hb hb' (rfl : a7 a (2 ^ k) = a7 a (2 ^ k))
  have hc_pos : 0 < a7 a (2 ^ k) := by
    have hpos : ∀ a ≤ 64, 0 < a → ∀ k ≤ 5, 0 < a7 a (2 ^ k) := by decide
    exact hpos a ha' ha k hk
  have hge : gamma (Alg) z p ≤ (Alg).crit (num (Alg) z (a7 a (2 ^ k))) :=
    crit_num_ge_gamma_of_dvd z hc_pos hdvd
  have hp6 : gamma (Alg) z p ≤ gamma (Alg) z 6 := (RealizeAbstractTables.strict (Alg) z).monotone hp
  have hbase : gamma (Alg) z p ≤ (Alg).act (num (Alg) z a) (gamma (Alg) z k) := by
    by_contra! hlt
    have hlt6 : (Alg).act (num (Alg) z a) (gamma (Alg) z k) < gamma (Alg) z 6 := hlt.trans_le hp6
    have heq : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z (2 ^ k))) =
        (Alg).crit (num (Alg) z (a7 a (2 ^ k))) :=
      hag.crit (.inl (by rw [(Alg).crit_app, crit_num_pow2 z k]; exact hlt6.le))
    rw [(Alg).crit_app, crit_num_pow2 z k] at heq
    exact hlt.not_ge (heq ▸ hge)
  exact hbase.trans (((Alg).act_strictMono (num (Alg) z a)).monotone hx)

private theorem lt_gamma_five_of_act_32_lt (z : Self ho) {x : Set.Iio o}
    (h : (Alg).act (num (Alg) z 32) x < gamma (Alg) z 5) : x < gamma (Alg) z 5 :=
  (act_num_thirtytwo_lt_gamma_six_iff z x).mp (h.trans (gamma_lt z (by decide)))

private theorem lt_gamma_four_of_act_16_lt (z : Self ho) {x : Set.Iio o}
    (h : (Alg).act (num (Alg) z 16) x < gamma (Alg) z 5) : x < gamma (Alg) z 4 := by
  by_contra! hge
  have := act_ge_gamma_of_a7_dvd z (a := 16) (k := 4) (p := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) hge
  exact h.not_ge this

private theorem lt_gamma_three_of_act_3_lt (z : Self ho) {x : Set.Iio o}
    (h : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5) : x < gamma (Alg) z 3 := by
  by_contra! hge
  have := act_ge_gamma_of_a7_dvd z (a := 3) (k := 3) (p := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) hge
  exact h.not_ge this

private theorem lt_gamma_two_of_eq_four (z : Self ho) {x : Set.Iio o}
    (hx3 : x < gamma (Alg) z 3) (h4 : (Alg).act (num (Alg) z 4) x = x) :
    x < gamma (Alg) z 2 := by
  by_contra! hge
  have h4ge : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 4) x :=
    act_ge_gamma_of_a7_dvd z (a := 4) (k := 2) (p := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) hge
  rw [h4] at h4ge
  exact hx3.not_ge h4ge

private theorem ge_gamma_of_ne_fix (z : Self ho) {m k : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m)
    {x : Set.Iio o} (hne : (Alg).act (num (Alg) z m) x ≠ x) :
    gamma (Alg) z k ≤ x := by
  by_contra! hlt
  exact hne (act_fix_of_dvd z hm hdvd hlt)

/-! ### Band-by-Band Lifting from Stage 5 to Stage 6 -/

private theorem lift_R0 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R0) :
    sig z 6 x = sigOfRank 6 rk6_R0 := by
  have hx5 : x < gamma (Alg) z 5 :=
    lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  exact sig6_eq_of_stage5 z hx5 1 0 rk5_R0 rk6_R0 h5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => x) (fun _ h => by omega) (fun _ h => by omega) (fun _ _ _ h => by omega)
    (fun a ha => by exfalso; revert a ha; decide)

private theorem lift_R1 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R1) :
    sig z 6 x = sigOfRank 6 rk6_R1 := by
  have hx5 : x < gamma (Alg) z 5 :=
    lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 :=
    lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have h15_lt : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 5 :=
    rk5_alive_of_sig h5 ⟨14, by decide⟩ rfl
  have h0_le : gamma (Alg) z 0 ≤ x := by
    have hne : (Alg).act (num (Alg) z 1) x ≠ x := by
      have hlt := (rk5_lt_iff_of_sig h5 (a := ⟨31, by decide⟩) (b := ⟨0, by decide⟩) rfl rfl).mpr (by decide)
      rw [act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5] at hlt
      exact hlt.ne'
    exact ge_gamma_of_ne_fix z (m := 1) (k := 0) (by decide) (by decide) hne
  have h15_ge : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 15) x :=
    act_ge_gamma_of_a7_dvd z (a := 15) (k := 0) (p := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h0_le
  have h31_eq : (Alg).act (num (Alg) z 31) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 15) x) :=
    act_add_16_eq z (k := 15) (by decide) (by decide) hx4 h15_lt
  exact sig6_eq_of_stage5 z hx5 5 1 rk5_R1 rk6_R1 h5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => (Alg).act (num (Alg) z 31) x)
    (fun j hj => by
      rw [h31_eq, ← act_num_sixteen_gamma_four z]
      exact ((Alg).act_strictMono (num (Alg) z 16)).monotone h15_ge)
    (fun j hj => by rw [h31_eq]; exact (act_num_sixteen_lt_gamma_six_iff z _).mpr h15_lt)
    (fun i j hij hj => by omega)
    (fun a ha => by
      have ha30 : a = ⟨30, by decide⟩ := by revert a ha; decide
      subst ha30
      exact ⟨by decide, by decide, rfl⟩)

private theorem lift_R2 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R2) :
    sig z 6 x = sigOfRank 6 rk6_R2 := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have hx3 : x < gamma (Alg) z 3 := lt_gamma_three_of_act_3_lt z (rk5_alive_of_sig h5 ⟨2, by decide⟩ rfl)
  have h32x : (Alg).act (num (Alg) z 32) x = x := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5
  have hx2 : x < gamma (Alg) z 2 :=
    lt_gamma_two_of_eq_four z hx3 ((rk5_eq_of_sig h5 (a := ⟨3, by decide⟩) (b := ⟨31, by decide⟩) rfl rfl).trans h32x)
  have h1_le : gamma (Alg) z 1 ≤ x := by
    have hlt := (rk5_lt_iff_of_sig h5 (a := ⟨31, by decide⟩) (b := ⟨1, by decide⟩) rfl rfl).mpr (by decide)
    rw [h32x] at hlt
    exact ge_gamma_of_ne_fix z (m := 2) (k := 1) (by decide) (by decide) hlt.ne'
  have hx_mu : x < mu z := by
    by_contra! hge
    have h1ge : mu4 z ≤ (Alg).act z x :=
      ((mu4_lt_mu3 z).trans (mu3_lt_act_z_mu z)).le.trans (((Alg).act_strictMono z).monotone hge)
    have h5ge : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 5) x :=
      act_add_4_ge z (k := 1) (by decide) (by decide) hx2 h1ge
    exact ((rk5_alive_of_sig h5 ⟨4, by decide⟩ rfl).trans (gamma_lt z (by decide))).not_ge h5ge
  have h1eq2 : (Alg).act (num (Alg) z 2) x = (Alg).act z x :=
    rk5_eq_of_sig h5 (a := ⟨1, by decide⟩) (b := ⟨0, by decide⟩) rfl rfl
  have hrng1 : ∃ u : Set.Iio o, (Alg).act z u = x := (self_app_eq_iff_mem_range z x).mp h1eq2
  have h7_lt : (Alg).act (num (Alg) z 7) x < gamma (Alg) z 5 := rk5_alive_of_sig h5 ⟨6, by decide⟩ rfl
  have h7_ge : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 7) x :=
    act_ge_gamma_of_a7_dvd z (a := 7) (k := 1) (p := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1_le
  have h23_eq : (Alg).act (num (Alg) z 23) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 7) x) :=
    act_add_16_eq z (k := 7) (by decide) (by decide) hx4 h7_lt
  have h15_eq : (Alg).act (num (Alg) z 15) x = (Alg).act (num (Alg) z 23) x :=
    ((act_num_twentythree_eq_fifteen_iff z hx_mu).mpr hrng1).symm
  exact sig6_eq_of_stage5 z hx5 4 1 rk5_R2 rk6_R2 h5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => (Alg).act (num (Alg) z 23) x)
    (fun _ _ => by rw [h23_eq, ← act_num_sixteen_gamma_four z]; exact ((Alg).act_strictMono _).monotone h7_ge)
    (fun _ _ => by rw [h23_eq]; exact (act_num_sixteen_lt_gamma_six_iff z _).mpr h7_lt)
    (fun _ _ _ h => by omega)
    (fun a ha => by
      have hcases : a = ⟨14, by decide⟩ ∨ a = ⟨22, by decide⟩ ∨ a = ⟨26, by decide⟩ ∨
          a = ⟨28, by decide⟩ ∨ a = ⟨29, by decide⟩ ∨ a = ⟨30, by decide⟩ := by
        revert a ha; decide
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, h15_eq⟩
      · exact ⟨by decide, by decide, rfl⟩
      · refine ⟨by decide, by decide, ?_⟩
        rw [act_add_16_eq z (k := 11) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨10, by decide⟩ rfl),
            h23_eq, rk5_eq_of_sig h5 (a := ⟨10, by decide⟩) (b := ⟨6, by decide⟩) rfl rfl]
      · refine ⟨by decide, by decide, ?_⟩
        rw [act_add_16_eq z (k := 13) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨12, by decide⟩ rfl),
            h23_eq, rk5_eq_of_sig h5 (a := ⟨12, by decide⟩) (b := ⟨6, by decide⟩) rfl rfl]
      · refine ⟨by decide, by decide, ?_⟩
        rw [act_add_16_eq z (k := 14) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨13, by decide⟩ rfl),
            h23_eq, rk5_eq_of_sig h5 (a := ⟨13, by decide⟩) (b := ⟨6, by decide⟩) rfl rfl]
      · exact act_ge_gamma_six_of_a7_dvd64 z (a := 31) (k := 1) (by decide) (by decide) (by decide) (by decide) h1_le)

private theorem lift_R3 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R3) :
    sig z 6 x = sigOfRank 6 rk6_R3 := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have hx3 : x < gamma (Alg) z 3 := lt_gamma_three_of_act_3_lt z (rk5_alive_of_sig h5 ⟨2, by decide⟩ rfl)
  have h32x : (Alg).act (num (Alg) z 32) x = x := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5
  have hx2 : x < gamma (Alg) z 2 :=
    lt_gamma_two_of_eq_four z hx3 ((rk5_eq_of_sig h5 (a := ⟨3, by decide⟩) (b := ⟨31, by decide⟩) rfl rfl).trans h32x)
  have h1_le : gamma (Alg) z 1 ≤ x := by
    have hlt := (rk5_lt_iff_of_sig h5 (a := ⟨31, by decide⟩) (b := ⟨1, by decide⟩) rfl rfl).mpr (by decide)
    rw [h32x] at hlt
    exact ge_gamma_of_ne_fix z (m := 2) (k := 1) (by decide) (by decide) hlt.ne'
  have hx_mu : x < mu z := by
    by_contra! hge
    have h1ge : mu4 z ≤ (Alg).act z x :=
      ((mu4_lt_mu3 z).trans (mu3_lt_act_z_mu z)).le.trans (((Alg).act_strictMono z).monotone hge)
    have h5ge : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 5) x :=
      act_add_4_ge z (k := 1) (by decide) (by decide) hx2 h1ge
    exact ((rk5_alive_of_sig h5 ⟨4, by decide⟩ rfl).trans (gamma_lt z (by decide))).not_ge h5ge
  have h2lt1 : (Alg).act (num (Alg) z 2) x < (Alg).act z x :=
    (rk5_lt_iff_of_sig h5 (a := ⟨1, by decide⟩) (b := ⟨0, by decide⟩) rfl rfl).mpr (by decide)
  have hnrng1 : ¬ ∃ u : Set.Iio o, (Alg).act z u = x :=
    (self_app_lt_iff_not_mem_range z x).mp h2lt1
  have h30 : (Alg).act (num (Alg) z 30) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 14) x) :=
    act_add_16_eq z (k := 14) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨13, by decide⟩ rfl)
  have h29 : (Alg).act (num (Alg) z 29) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 13) x) :=
    act_add_16_eq z (k := 13) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨12, by decide⟩ rfl)
  have h27 : (Alg).act (num (Alg) z 27) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 11) x) :=
    act_add_16_eq z (k := 11) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨10, by decide⟩ rfl)
  have h23 : (Alg).act (num (Alg) z 23) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 7) x) :=
    act_add_16_eq z (k := 7) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨6, by decide⟩ rfl)
  have h30_ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 30) x := by
    rw [h30, ← act_num_sixteen_gamma_four z]
    exact ((Alg).act_strictMono _).monotone
      (act_ge_gamma_of_a7_dvd z (a := 14) (k := 1) (p := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1_le)
  have h30_29 : (Alg).act (num (Alg) z 30) x < (Alg).act (num (Alg) z 29) x := by
    rw [h30, h29]; exact (Alg).act_strictMono _ ((rk5_lt_iff_of_sig h5 (a := ⟨13, by decide⟩) (b := ⟨12, by decide⟩) rfl rfl).mpr (by decide))
  have h29_27 : (Alg).act (num (Alg) z 29) x < (Alg).act (num (Alg) z 27) x := by
    rw [h29, h27]; exact (Alg).act_strictMono _ ((rk5_lt_iff_of_sig h5 (a := ⟨12, by decide⟩) (b := ⟨10, by decide⟩) rfl rfl).mpr (by decide))
  have h27_23 : (Alg).act (num (Alg) z 27) x < (Alg).act (num (Alg) z 23) x := by
    rw [h27, h23]; exact (Alg).act_strictMono _ ((rk5_lt_iff_of_sig h5 (a := ⟨10, by decide⟩) (b := ⟨6, by decide⟩) rfl rfl).mpr (by decide))
  have h23_15 : (Alg).act (num (Alg) z 23) x < (Alg).act (num (Alg) z 15) x :=
    lt_of_le_of_ne (act_num_twentythree_le_fifteen z hx_mu)
      (mt (act_num_twentythree_eq_fifteen_iff z hx_mu).mp hnrng1)
  have h15_lt : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 6 := by
    rw [act_add_12_eq z (k := 3) (by decide) (by decide) hx2 (act_num_three_lt_mu3_of_lt_gamma_two z hx2)]
    exact (act_num_twelve_lt_gamma_six_iff z _).mpr (act_num_three_lt_mu3_of_lt_gamma_two z hx2)
  let w : ℕ → Set.Iio o := fun i => match i with
    | 0 => (Alg).act (num (Alg) z 30) x
    | 1 => (Alg).act (num (Alg) z 29) x
    | 2 => (Alg).act (num (Alg) z 27) x
    | 3 => (Alg).act (num (Alg) z 23) x
    | _ => (Alg).act (num (Alg) z 15) x
  have hw_mono : ∀ i j, i < j → j < 5 → w i < w j := by
    intro i j hij hj
    have hi : i < 5 := hij.trans hj
    interval_cases i <;> interval_cases j
    · exact h30_29
    · exact h30_29.trans h29_27
    · exact (h30_29.trans h29_27).trans h27_23
    · exact ((h30_29.trans h29_27).trans h27_23).trans h23_15
    · exact h29_27
    · exact h29_27.trans h27_23
    · exact (h29_27.trans h27_23).trans h23_15
    · exact h27_23
    · exact h27_23.trans h23_15
    · exact h23_15
  exact sig6_eq_of_stage5 z hx5 10 5 rk5_R3 rk6_R3 h5
    (by decide) (by decide) (by decide) (by decide) (by decide) w
    (fun j hj => by
      interval_cases j
      · exact h30_ge
      · exact h30_ge.trans h30_29.le
      · exact h30_ge.trans (h30_29.trans h29_27).le
      · exact h30_ge.trans ((h30_29.trans h29_27).trans h27_23).le
      · exact h30_ge.trans (((h30_29.trans h29_27).trans h27_23).trans h23_15).le)
    (fun j hj => by
      interval_cases j
      · exact (((h30_29.trans h29_27).trans h27_23).trans h23_15).trans h15_lt
      · exact ((h29_27.trans h27_23).trans h23_15).trans h15_lt
      · exact (h27_23.trans h23_15).trans h15_lt
      · exact h23_15.trans h15_lt
      · exact h15_lt)
    hw_mono
    (fun a ha => by
      have hcases : a = ⟨14, by decide⟩ ∨ a = ⟨22, by decide⟩ ∨ a = ⟨26, by decide⟩ ∨
          a = ⟨28, by decide⟩ ∨ a = ⟨29, by decide⟩ ∨ a = ⟨30, by decide⟩ := by
        revert a ha; decide
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, rfl⟩
      · exact act_ge_gamma_six_of_a7_dvd64 z (a := 31) (k := 1) (by decide) (by decide) (by decide) (by decide) h1_le)

private theorem lift_R4 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R4) :
    sig z 6 x = sigOfRank 6 rk6_R4 := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have hx3 : x < gamma (Alg) z 3 := lt_gamma_three_of_act_3_lt z (rk5_alive_of_sig h5 ⟨2, by decide⟩ rfl)
  have h32x : (Alg).act (num (Alg) z 32) x = x := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5
  have hx2 : x < gamma (Alg) z 2 :=
    lt_gamma_two_of_eq_four z hx3 ((rk5_eq_of_sig h5 (a := ⟨3, by decide⟩) (b := ⟨31, by decide⟩) rfl rfl).trans h32x)
  have h1_le : gamma (Alg) z 1 ≤ x := by
    have hlt := (rk5_lt_iff_of_sig h5 (a := ⟨31, by decide⟩) (b := ⟨1, by decide⟩) rfl rfl).mpr (by decide)
    rw [h32x] at hlt
    exact ge_gamma_of_ne_fix z (m := 2) (k := 1) (by decide) (by decide) hlt.ne'
  have hmu_le : mu z ≤ x := by
    by_contra! hlt
    have h1lt : (Alg).act z x < mu4 z :=
      ((act_z_lt_gamma_three_iff z x).mpr hlt).trans (gamma_three_lt_mu4 z)
    have h5lt : (Alg).act (num (Alg) z 5) x < gamma (Alg) z 5 := by
      have hm := match_mul_six z (a := 4) (b := 1) (c := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [crit_num_4 z]; exact hx2)
      have h41 := (act_num_four_lt_gamma_five_iff z _).mpr h1lt
      rw [eq_of_match_lt hm (h41.trans (gamma_lt z (by decide)))]
      exact h41
    exact (rk5_dead_of_sig h5 ⟨4, by decide⟩ rfl).not_gt h5lt
  have h3x_ge : mu4 z ≤ (Alg).act (num (Alg) z 3) x := by
    rw [← act_num_three_mu z]; exact ((Alg).act_strictMono _).monotone hmu_le
  have h3x_lt : (Alg).act (num (Alg) z 3) x < mu3 z := act_num_three_lt_mu3_of_lt_gamma_two z hx2
  have h2x_ge : mu3 z ≤ (Alg).act (num (Alg) z 2) x := by
    rw [← act_num_two_mu z]; exact ((Alg).act_strictMono _).monotone hmu_le
  have h1x_ge : mu3 z ≤ (Alg).act z x :=
    (mu3_lt_act_z_mu z).le.trans (((Alg).act_strictMono z).monotone hmu_le)
  have h15_eq : (Alg).act (num (Alg) z 15) x = (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) x) :=
    act_add_12_eq z (k := 3) (by decide) (by decide) hx2 h3x_lt
  have h15_lo : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 15) x := rk5_dead_of_sig h5 ⟨14, by decide⟩ rfl
  have h15_hi : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 6 := by
    rw [h15_eq]; exact (act_num_twelve_lt_gamma_six_iff z _).mpr h3x_lt
  exact sig6_eq_of_stage5 z hx5 4 1 rk5_R4 rk6_R4 h5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => (Alg).act (num (Alg) z 15) x)
    (fun _ _ => h15_lo) (fun _ _ => h15_hi) (fun _ _ _ h => by omega)
    (fun a ha => by
      have hcases : a = ⟨4, by decide⟩ ∨ a = ⟨5, by decide⟩ ∨ a = ⟨6, by decide⟩ ∨
          a = ⟨8, by decide⟩ ∨ a = ⟨9, by decide⟩ ∨ a = ⟨10, by decide⟩ ∨
          a = ⟨12, by decide⟩ ∨ a = ⟨13, by decide⟩ ∨ a = ⟨14, by decide⟩ ∨
          a = ⟨20, by decide⟩ ∨ a = ⟨21, by decide⟩ ∨ a = ⟨22, by decide⟩ ∨
          a = ⟨24, by decide⟩ ∨ a = ⟨25, by decide⟩ ∨ a = ⟨26, by decide⟩ ∨
          a = ⟨28, by decide⟩ ∨ a = ⟨29, by decide⟩ ∨ a = ⟨30, by decide⟩ := by
        revert a ha; decide
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact act_add_4_ge z (k := 1) (by decide) (by decide) hx2 ((mu4_lt_mu3 z).le.trans h1x_ge)
      · exact act_add_4_ge z (k := 2) (by decide) (by decide) hx2 ((mu4_lt_mu3 z).le.trans h2x_ge)
      · exact act_add_4_ge z (k := 3) (by decide) (by decide) hx2 h3x_ge
      · exact act_add_8_ge z (k := 1) (by decide) (by decide) (by decide) hx3 ((mu4_lt_mu3 z).le.trans h1x_ge)
      · exact act_add_8_ge z (k := 2) (by decide) (by decide) (by decide) hx3 ((mu4_lt_mu3 z).le.trans h2x_ge)
      · exact act_add_8_ge z (k := 3) (by decide) (by decide) (by decide) hx3 h3x_ge
      · exact act_add_12_ge z (k := 1) (by decide) (by decide) hx2 h1x_ge
      · exact act_add_12_ge z (k := 2) (by decide) (by decide) hx2 h2x_ge
      · exact ⟨by decide, by decide, rfl⟩
      · exact act_add_16_ge z (k := 5) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨4, by decide⟩ rfl)
      · exact act_add_16_ge z (k := 6) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨5, by decide⟩ rfl)
      · exact act_add_16_ge z (k := 7) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨6, by decide⟩ rfl)
      · exact act_add_16_ge z (k := 9) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨8, by decide⟩ rfl)
      · exact act_add_16_ge z (k := 10) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨9, by decide⟩ rfl)
      · exact act_add_16_ge z (k := 11) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨10, by decide⟩ rfl)
      · exact act_add_16_ge z (k := 13) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨12, by decide⟩ rfl)
      · exact act_add_16_ge z (k := 14) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨13, by decide⟩ rfl)
      · exact act_ge_gamma_six_of_a7_dvd64 z (a := 31) (k := 1) (by decide) (by decide) (by decide) (by decide) h1_le)

/-- Parametric lifter for all five regions `R5a..R5e` on `[γ 2, σ)`. -/
private theorem lift_R5 (z : Self ho) {x : Set.Iio o}
    (K5 M : ℕ) (rk5 : Letters 5 → Option ℕ) (rk6 : Letters 6 → Option ℕ)
    (src : ℕ → Letters 5)
    (h5 : sig z 5 x = sigOfRank 5 rk5)
    (hrk5_lt : ∀ a : Letters 5, ∀ r, rk5 a = some r → r < K5)
    (hrk5_31 : rk5 ⟨31, by decide⟩ = some 0)
    (hrk5_15 : rk5 ⟨15, by decide⟩ = some 0)
    (hrk5_3 : rk5 ⟨3, by decide⟩ = some 1)
    (hrk6_lo : ∀ a : Letters 5, ∀ r, rk5 a = some r → rk6 ⟨a.val, by omega⟩ = some r)
    (hrk6_hi : ∀ a : Letters 5, a.val < 31 → rk6 ⟨a.val + 32, by omega⟩ = rk5 a)
    (hrk6_63 : rk6 ⟨63, by decide⟩ = some 0)
    (hsrc_rk : ∀ j, j < M → rk5 (src j) = some (j + 2))
    (hsrc_dvd : ∀ j, j < M → 16 ∣ a7 ((src j).val + 1) 4)
    (hnew_spec : ∀ a : Letters 5, rk5 a = none →
      (match rk6 ⟨a.val, by omega⟩ with
      | none => decide (a7 (a.val + 1) 4 % 64 = 0)
      | some r => decide (K5 ≤ r ∧ r < K5 + M ∧ 17 ≤ a.val + 1 ∧
          rk5 ⟨a.val - 16, by omega⟩ = some (r - K5 + 2))) = true) :
    sig z 6 x = sigOfRank 6 rk6 := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ hrk5_31)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ hrk5_15)
  have h32x : (Alg).act (num (Alg) z 32) x = x := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5
  have h2_le : gamma (Alg) z 2 ≤ x := by
    have hlt := (rk5_lt_iff_of_sig h5 hrk5_31 hrk5_3).mpr (by decide)
    rw [h32x] at hlt
    exact ge_gamma_of_ne_fix z (m := 4) (k := 2) (by decide) (by decide) hlt.ne'
  let w : ℕ → Set.Iio o := fun j => (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z ((src j).val + 1)) x)
  exact sig6_eq_of_stage5 z hx5 K5 M rk5 rk6 h5 hrk5_lt hrk5_31 hrk6_lo hrk6_hi hrk6_63 w
    (fun j hj => by
      dsimp only [w]
      rw [← act_num_sixteen_gamma_four z]
      exact ((Alg).act_strictMono _).monotone
        (act_ge_gamma_of_a7_dvd z (k := 2) (p := 4) (by omega) (by omega) (by decide) (by decide) (hsrc_dvd j hj) h2_le))
    (fun j hj => (act_num_sixteen_lt_gamma_six_iff z _).mpr (rk5_alive_of_sig h5 (src j) (hsrc_rk j hj)))
    (fun i j hij hj =>
      (Alg).act_strictMono _ ((rk5_lt_iff_of_sig h5 (hsrc_rk i (hij.trans hj)) (hsrc_rk j hj)).mpr (by omega)))
    (fun a ha => by
      have hsp := hnew_spec a ha
      cases h6 : rk6 ⟨a.val, by omega⟩ with
      | none =>
        rw [h6] at hsp
        have hdvd : 64 ∣ a7 (a.val + 1) 4 := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hsp)
        exact act_ge_gamma_six_of_a7_dvd64 z (k := 2) (by omega) (by omega) (by decide) hdvd h2_le
      | some r =>
        rw [h6] at hsp
        rcases of_decide_eq_true hsp with ⟨hrlo, hrhi, ha17, hrk_sub⟩
        refine ⟨hrlo, hrhi, ?_⟩
        dsimp only [w]
        have haLt : a.val < 32 := a.isLt
        have haNe31 : a.val ≠ 31 := fun h => by
          have ha31 : a = ⟨31, by decide⟩ := Fin.ext h
          rw [ha31, hrk5_31] at ha
          simp at ha
        have hsum : a.val + 1 = 16 + (a.val - 16 + 1) := by omega
        rw [hsum, act_add_16_eq z (k := a.val - 16 + 1) (by omega) (by omega) hx4
          (rk5_alive_of_sig h5 ⟨a.val - 16, by omega⟩ hrk_sub)]
        congr 1
        have hrM : r - K5 < M := by omega
        exact rk5_eq_of_sig h5 hrk_sub (hsrc_rk (r - K5) hrM))

private theorem lift_R6 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R6) :
    sig z 6 x = sigOfRank 6 rk6_R6 := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have hx3 : x < gamma (Alg) z 3 := lt_gamma_three_of_act_3_lt z (rk5_alive_of_sig h5 ⟨2, by decide⟩ rfl)
  have h32x : (Alg).act (num (Alg) z 32) x = x := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5
  have h2_le : gamma (Alg) z 2 ≤ x := by
    have hlt := (rk5_lt_iff_of_sig h5 (a := ⟨31, by decide⟩) (b := ⟨3, by decide⟩) rfl rfl).mpr (by decide)
    rw [h32x] at hlt
    exact ge_gamma_of_ne_fix z (m := 4) (k := 2) (by decide) (by decide) hlt.ne'
  have hsig_le : sigma z ≤ x := by
    by_contra! hlt
    exact (rk5_dead_of_sig h5 ⟨0, by decide⟩ rfl).not_gt ((act_z_lt_gamma_five_iff z x).mpr hlt)
  have h28 : (Alg).act (num (Alg) z 28) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x) :=
    act_add_16_eq z (k := 12) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨11, by decide⟩ rfl)
  have h19 : (Alg).act (num (Alg) z 19) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) :=
    act_add_16_eq z (k := 3) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨2, by decide⟩ rfl)
  have h28_lo : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 28) x := by
    rw [h28, ← act_num_sixteen_gamma_four z]
    exact ((Alg).act_strictMono _).monotone
      (act_ge_gamma_of_a7_dvd z (a := 12) (k := 2) (p := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h2_le)
  have h28_19 : (Alg).act (num (Alg) z 28) x < (Alg).act (num (Alg) z 19) x := by
    rw [h28, h19]
    exact (Alg).act_strictMono _ ((rk5_lt_iff_of_sig h5 (a := ⟨11, by decide⟩) (b := ⟨2, by decide⟩) rfl rfl).mpr (by decide))
  have h19_2 : (Alg).act (num (Alg) z 19) x < (Alg).act (num (Alg) z 2) x :=
    act_num_nineteen_lt_two_of_ge_sigma z hsig_le hx3
  have h2_lt : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 6 :=
    (act_num_two_lt_gamma_six_iff z x).mpr hx3
  let w : ℕ → Set.Iio o := fun i => match i with
    | 0 => (Alg).act (num (Alg) z 28) x
    | 1 => (Alg).act (num (Alg) z 19) x
    | _ => (Alg).act (num (Alg) z 2) x
  exact sig6_eq_of_stage5 z hx5 4 3 rk5_R6 rk6_R6 h5
    (by decide) (by decide) (by decide) (by decide) (by decide) w
    (fun j hj => by
      interval_cases j
      · exact h28_lo
      · exact h28_lo.trans h28_19.le
      · exact h28_lo.trans (h28_19.trans h19_2).le)
    (fun j hj => by
      interval_cases j
      · exact (h28_19.trans h19_2).trans h2_lt
      · exact h19_2.trans h2_lt
      · exact h2_lt)
    (fun i j hij hj => by
      have hi : i < 3 := hij.trans hj
      interval_cases i <;> interval_cases j
      · exact h28_19
      · exact h28_19.trans h19_2
      · exact h19_2)
    (fun a ha => by
      by_cases h1 : a = ⟨0, by decide⟩
      · subst h1; change gamma (Alg) z 6 ≤ (Alg).act z x; by_contra! hlt; exact hsig_le.not_gt ((act_z_lt_gamma_six_iff z x).mp hlt)
      · by_cases h2 : a = ⟨1, by decide⟩
        · subst h2; exact ⟨by decide, by decide, rfl⟩
        · by_cases h17 : a = ⟨16, by decide⟩
          · subst h17; exact act_add_16_ge z (k := 1) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨0, by decide⟩ rfl)
          · by_cases h18 : a = ⟨17, by decide⟩
            · subst h18; exact act_add_16_ge z (k := 2) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨1, by decide⟩ rfl)
            · by_cases h19' : a = ⟨18, by decide⟩
              · subst h19'; exact ⟨by decide, by decide, rfl⟩
              · by_cases h28' : a = ⟨27, by decide⟩
                · subst h28'; exact ⟨by decide, by decide, rfl⟩
                · have hdead : rk6_R6 ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 4 := by
                    revert a ha h1 h2 h17 h18 h19' h28'; decide
                  rw [hdead.1]
                  exact act_ge_gamma_six_of_a7_dvd64 z (k := 2) (by omega) (by omega) (by decide) hdead.2 h2_le)

private theorem lift_R7a (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R7a) :
    sig z 6 x = sigOfRank 6 rk6_R7a ∨ sig z 6 x = sigOfRank 6 rk6_R7b := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have h32x : (Alg).act (num (Alg) z 32) x = x := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5
  have h3_le : gamma (Alg) z 3 ≤ x := by
    have hlt := (rk5_lt_iff_of_sig h5 (a := ⟨31, by decide⟩) (b := ⟨7, by decide⟩) rfl rfl).mpr (by decide)
    rw [h32x] at hlt
    exact ge_gamma_of_ne_fix z (m := 8) (k := 3) (by decide) (by decide) hlt.ne'
  have hx_mu4 : x < mu4 z := (act_num_four_lt_gamma_five_iff z x).mp (rk5_alive_of_sig h5 ⟨3, by decide⟩ rfl)
  have hx_mu3 : x < mu3 z := hx_mu4.trans (mu4_lt_mu3 z)
  have h8eq4 : (Alg).act (num (Alg) z 8) x = (Alg).act (num (Alg) z 4) x :=
    rk5_eq_of_sig h5 (a := ⟨7, by decide⟩) (b := ⟨3, by decide⟩) rfl rfl
  have hrng4 : ∃ u : Set.Iio o, (Alg).act (num (Alg) z 4) u = x :=
    (act_num_eight_eq_four_iff_of_lt_mu4 z hx_mu4).mp h8eq4
  have h24 : (Alg).act (num (Alg) z 24) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 8) x) :=
    act_add_16_eq z (k := 8) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨7, by decide⟩ rfl)
  have h20 : (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) :=
    act_add_16_eq z (k := 4) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨3, by decide⟩ rfl)
  have h24eq20 : (Alg).act (num (Alg) z 24) x = (Alg).act (num (Alg) z 20) x := by rw [h24, h20, h8eq4]
  have h20eq12 : (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 12) x :=
    (act_num_twenty_eq_twelve_iff z hx_mu4).mpr hrng4
  have h12_lo : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 12) x := rk5_dead_of_sig h5 ⟨11, by decide⟩ rfl
  have h3_hi : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 6 := (act_num_three_lt_gamma_six_iff z x).mpr hx_mu3
  have h12le3 : (Alg).act (num (Alg) z 12) x ≤ (Alg).act (num (Alg) z 3) x :=
    act_num_twelve_le_three_of_lt_mu3 z hx_mu3
  rcases h12le3.eq_or_lt with h12eq3 | h12lt3
  · left
    exact sig6_eq_of_stage5 z hx5 2 1 rk5_R7a rk6_R7a h5
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => (Alg).act (num (Alg) z 12) x)
      (fun _ _ => h12_lo) (fun _ _ => h12eq3 ▸ h3_hi) (fun _ _ _ h => by omega)
      (fun a ha => by
        by_cases h3 : a = ⟨2, by decide⟩
        · subst h3; exact ⟨by decide, by decide, h12eq3.symm⟩
        · by_cases h12 : a = ⟨11, by decide⟩
          · subst h12; exact ⟨by decide, by decide, rfl⟩
          · by_cases h20' : a = ⟨19, by decide⟩
            · subst h20'; exact ⟨by decide, by decide, h20eq12⟩
            · by_cases h24' : a = ⟨23, by decide⟩
              · subst h24'; exact ⟨by decide, by decide, h24eq20.trans h20eq12⟩
              · have hdead : rk6_R7a ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 8 := by
                  revert a ha h3 h12 h20' h24'; decide
                rw [hdead.1]
                exact act_ge_gamma_six_of_a7_dvd64 z (k := 3) (by omega) (by omega) (by decide) hdead.2 h3_le)
  · right
    let w : ℕ → Set.Iio o := fun i => if i = 0 then (Alg).act (num (Alg) z 12) x else (Alg).act (num (Alg) z 3) x
    exact sig6_eq_of_stage5 z hx5 2 2 rk5_R7a rk6_R7b h5
      (by decide) (by decide) (by decide) (by decide) (by decide) w
      (fun j hj => by interval_cases j; exact h12_lo; exact h12_lo.trans h12lt3.le)
      (fun j hj => by interval_cases j; exact h12lt3.trans h3_hi; exact h3_hi)
      (fun i j hij hj => by have hi : i < 2 := hij.trans hj; interval_cases i <;> interval_cases j; exact h12lt3)
      (fun a ha => by
        by_cases h3 : a = ⟨2, by decide⟩
        · subst h3; exact ⟨by decide, by decide, rfl⟩
        · by_cases h12 : a = ⟨11, by decide⟩
          · subst h12; exact ⟨by decide, by decide, rfl⟩
          · by_cases h20' : a = ⟨19, by decide⟩
            · subst h20'; exact ⟨by decide, by decide, h20eq12⟩
            · by_cases h24' : a = ⟨23, by decide⟩
              · subst h24'; exact ⟨by decide, by decide, h24eq20.trans h20eq12⟩
              · have hdead : rk6_R7b ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 8 := by
                  revert a ha h3 h12 h20' h24'; decide
                rw [hdead.1]
                exact act_ge_gamma_six_of_a7_dvd64 z (k := 3) (by omega) (by omega) (by decide) hdead.2 h3_le)

private theorem lift_R7b (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R7b) :
    sig z 6 x = sigOfRank 6 rk6_R7c ∨ sig z 6 x = sigOfRank 6 rk6_R7d := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have h32x : (Alg).act (num (Alg) z 32) x = x := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hx5
  have h3_le : gamma (Alg) z 3 ≤ x := by
    have hlt := (rk5_lt_iff_of_sig h5 (a := ⟨31, by decide⟩) (b := ⟨7, by decide⟩) rfl rfl).mpr (by decide)
    rw [h32x] at hlt
    exact ge_gamma_of_ne_fix z (m := 8) (k := 3) (by decide) (by decide) hlt.ne'
  have hx_mu4 : x < mu4 z := (act_num_four_lt_gamma_five_iff z x).mp (rk5_alive_of_sig h5 ⟨3, by decide⟩ rfl)
  have hx_mu3 : x < mu3 z := hx_mu4.trans (mu4_lt_mu3 z)
  have h8lt4 : (Alg).act (num (Alg) z 8) x < (Alg).act (num (Alg) z 4) x :=
    (rk5_lt_iff_of_sig h5 (a := ⟨7, by decide⟩) (b := ⟨3, by decide⟩) rfl rfl).mpr (by decide)
  have hnrng4 : ¬ ∃ u : Set.Iio o, (Alg).act (num (Alg) z 4) u = x :=
    fun h => h8lt4.ne ((act_num_eight_eq_four_iff_of_lt_mu4 z hx_mu4).mpr h)
  have h24 : (Alg).act (num (Alg) z 24) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 8) x) :=
    act_add_16_eq z (k := 8) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨7, by decide⟩ rfl)
  have h20 : (Alg).act (num (Alg) z 20) x = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) x) :=
    act_add_16_eq z (k := 4) (by decide) (by decide) hx4 (rk5_alive_of_sig h5 ⟨3, by decide⟩ rfl)
  have h24_lo : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 24) x := by
    rw [h24, ← act_num_sixteen_gamma_four z]
    exact ((Alg).act_strictMono _).monotone
      (act_ge_gamma_of_a7_dvd z (a := 8) (k := 3) (p := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h3_le)
  have h24lt20 : (Alg).act (num (Alg) z 24) x < (Alg).act (num (Alg) z 20) x := by
    rw [h24, h20]; exact (Alg).act_strictMono _ h8lt4
  have h20lt12 : (Alg).act (num (Alg) z 20) x < (Alg).act (num (Alg) z 12) x :=
    lt_of_le_of_ne (act_num_twenty_le_twelve z hx_mu4) (mt (act_num_twenty_eq_twelve_iff z hx_mu4).mp hnrng4)
  have h12le3 : (Alg).act (num (Alg) z 12) x ≤ (Alg).act (num (Alg) z 3) x :=
    act_num_twelve_le_three_of_lt_mu3 z hx_mu3
  have h3_hi : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 6 := (act_num_three_lt_gamma_six_iff z x).mpr hx_mu3
  rcases h12le3.eq_or_lt with h12eq3 | h12lt3
  · left
    let w : ℕ → Set.Iio o := fun i => match i with
      | 0 => (Alg).act (num (Alg) z 24) x
      | 1 => (Alg).act (num (Alg) z 20) x
      | _ => (Alg).act (num (Alg) z 12) x
    exact sig6_eq_of_stage5 z hx5 3 3 rk5_R7b rk6_R7c h5
      (by decide) (by decide) (by decide) (by decide) (by decide) w
      (fun j hj => by interval_cases j; exact h24_lo; exact h24_lo.trans h24lt20.le; exact h24_lo.trans (h24lt20.trans h20lt12).le)
      (fun j hj => by
        interval_cases j
        · exact (h24lt20.trans h20lt12).trans (h12eq3 ▸ h3_hi)
        · exact h20lt12.trans (h12eq3 ▸ h3_hi)
        · dsimp only [w]; rw [h12eq3]; exact h3_hi)
      (fun i j hij hj => by have hi : i < 3 := hij.trans hj; interval_cases i <;> interval_cases j; exact h24lt20; exact h24lt20.trans h20lt12; exact h20lt12)
      (fun a ha => by
        by_cases h3 : a = ⟨2, by decide⟩
        · subst h3; exact ⟨by decide, by decide, h12eq3.symm⟩
        · by_cases h12 : a = ⟨11, by decide⟩
          · subst h12; exact ⟨by decide, by decide, rfl⟩
          · by_cases h20' : a = ⟨19, by decide⟩
            · subst h20'; exact ⟨by decide, by decide, rfl⟩
            · by_cases h24' : a = ⟨23, by decide⟩
              · subst h24'; exact ⟨by decide, by decide, rfl⟩
              · have hdead : rk6_R7c ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 8 := by
                  revert a ha h3 h12 h20' h24'; decide
                rw [hdead.1]
                exact act_ge_gamma_six_of_a7_dvd64 z (k := 3) (by omega) (by omega) (by decide) hdead.2 h3_le)
  · right
    let w : ℕ → Set.Iio o := fun i => match i with
      | 0 => (Alg).act (num (Alg) z 24) x
      | 1 => (Alg).act (num (Alg) z 20) x
      | 2 => (Alg).act (num (Alg) z 12) x
      | _ => (Alg).act (num (Alg) z 3) x
    exact sig6_eq_of_stage5 z hx5 3 4 rk5_R7b rk6_R7d h5
      (by decide) (by decide) (by decide) (by decide) (by decide) w
      (fun j hj => by
        interval_cases j
        · exact h24_lo
        · exact h24_lo.trans h24lt20.le
        · exact h24_lo.trans (h24lt20.trans h20lt12).le
        · exact h24_lo.trans ((h24lt20.trans h20lt12).trans h12lt3).le)
      (fun j hj => by
        interval_cases j
        · exact ((h24lt20.trans h20lt12).trans h12lt3).trans h3_hi
        · exact (h20lt12.trans h12lt3).trans h3_hi
        · exact h12lt3.trans h3_hi
        · exact h3_hi)
      (fun i j hij hj => by
        have hi : i < 4 := hij.trans hj
        interval_cases i <;> interval_cases j
        · exact h24lt20
        · exact h24lt20.trans h20lt12
        · exact (h24lt20.trans h20lt12).trans h12lt3
        · exact h20lt12
        · exact h20lt12.trans h12lt3
        · exact h12lt3)
      (fun a ha => by
        by_cases h3 : a = ⟨2, by decide⟩
        · subst h3; exact ⟨by decide, by decide, rfl⟩
        · by_cases h12 : a = ⟨11, by decide⟩
          · subst h12; exact ⟨by decide, by decide, rfl⟩
          · by_cases h20' : a = ⟨19, by decide⟩
            · subst h20'; exact ⟨by decide, by decide, rfl⟩
            · by_cases h24' : a = ⟨23, by decide⟩
              · subst h24'; exact ⟨by decide, by decide, rfl⟩
              · have hdead : rk6_R7d ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 8 := by
                  revert a ha h3 h12 h20' h24'; decide
                rw [hdead.1]
                exact act_ge_gamma_six_of_a7_dvd64 z (k := 3) (by omega) (by omega) (by decide) hdead.2 h3_le)

private theorem lift_R8 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R8) :
    sig z 6 x = sigOfRank 6 rk6_R8a ∨ sig z 6 x = sigOfRank 6 rk6_R8b ∨ sig z 6 x = sigOfRank 6 rk6_R9 := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have hx4 : x < gamma (Alg) z 4 := lt_gamma_four_of_act_16_lt z (rk5_alive_of_sig h5 ⟨15, by decide⟩ rfl)
  have hmu4_le : mu4 z ≤ x := by
    by_contra! hlt
    exact (rk5_dead_of_sig h5 ⟨3, by decide⟩ rfl).not_gt ((act_num_four_lt_gamma_five_iff z x).mpr hlt)
  have h3_le : gamma (Alg) z 3 ≤ x := (gamma_three_lt_mu4 z).le.trans hmu4_le
  have hdead48 : ∀ a : Letters 5, a = ⟨3, by decide⟩ ∨ a = ⟨7, by decide⟩ ∨ a = ⟨19, by decide⟩ ∨ a = ⟨23, by decide⟩ →
      gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (a.val + 1)) x := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl
    · by_contra! hlt; exact hmu4_le.not_gt ((act_num_four_lt_gamma_six_iff z x).mp hlt)
    · by_contra! hlt; exact hmu4_le.not_gt ((act_num_eight_lt_gamma_six_iff z x).mp hlt)
    · exact act_add_16_ge z (k := 4) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨3, by decide⟩ rfl)
    · exact act_add_16_ge z (k := 8) (by decide) (by decide) hx4 (rk5_dead_of_sig h5 ⟨7, by decide⟩ rfl)
  by_cases hlt_mu3 : x < mu3 z
  · have h12_lo : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 12) x := rk5_dead_of_sig h5 ⟨11, by decide⟩ rfl
    have h3_hi : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 6 := (act_num_three_lt_gamma_six_iff z x).mpr hlt_mu3
    have h12le3 : (Alg).act (num (Alg) z 12) x ≤ (Alg).act (num (Alg) z 3) x :=
      act_num_twelve_le_three_of_lt_mu3 z hlt_mu3
    rcases h12le3.eq_or_lt with h12eq3 | h12lt3
    · left
      exact sig6_eq_of_stage5 z hx5 1 1 rk5_R8 rk6_R8a h5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ => (Alg).act (num (Alg) z 12) x)
        (fun _ _ => h12_lo) (fun _ _ => h12eq3 ▸ h3_hi) (fun _ _ _ h => by omega)
        (fun a ha => by
          by_cases h3 : a = ⟨2, by decide⟩
          · subst h3; exact ⟨by decide, by decide, h12eq3.symm⟩
          · by_cases h12 : a = ⟨11, by decide⟩
            · subst h12; exact ⟨by decide, by decide, rfl⟩
            · by_cases h48 : a = ⟨3, by decide⟩ ∨ a = ⟨7, by decide⟩ ∨ a = ⟨19, by decide⟩ ∨ a = ⟨23, by decide⟩
              · have hnone : rk6_R8a ⟨a.val, by omega⟩ = none := by revert a h48; decide
                rw [hnone]; exact hdead48 a h48
              · have hdead : rk6_R8a ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 8 := by
                  revert a ha h3 h12 h48; decide
                rw [hdead.1]
                exact act_ge_gamma_six_of_a7_dvd64 z (k := 3) (by omega) (by omega) (by decide) hdead.2 h3_le)
    · right; left
      let w : ℕ → Set.Iio o := fun i => if i = 0 then (Alg).act (num (Alg) z 12) x else (Alg).act (num (Alg) z 3) x
      exact sig6_eq_of_stage5 z hx5 1 2 rk5_R8 rk6_R8b h5
        (by decide) (by decide) (by decide) (by decide) (by decide) w
        (fun j hj => by interval_cases j; exact h12_lo; exact h12_lo.trans h12lt3.le)
        (fun j hj => by interval_cases j; exact h12lt3.trans h3_hi; exact h3_hi)
        (fun i j hij hj => by have hi : i < 2 := hij.trans hj; interval_cases i <;> interval_cases j; exact h12lt3)
        (fun a ha => by
          by_cases h3 : a = ⟨2, by decide⟩
          · subst h3; exact ⟨by decide, by decide, rfl⟩
          · by_cases h12 : a = ⟨11, by decide⟩
            · subst h12; exact ⟨by decide, by decide, rfl⟩
            · by_cases h48 : a = ⟨3, by decide⟩ ∨ a = ⟨7, by decide⟩ ∨ a = ⟨19, by decide⟩ ∨ a = ⟨23, by decide⟩
              · have hnone : rk6_R8b ⟨a.val, by omega⟩ = none := by revert a h48; decide
                rw [hnone]; exact hdead48 a h48
              · have hdead : rk6_R8b ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 8 := by
                  revert a ha h3 h12 h48; decide
                rw [hdead.1]
                exact act_ge_gamma_six_of_a7_dvd64 z (k := 3) (by omega) (by omega) (by decide) hdead.2 h3_le)
  · right; right
    push Not at hlt_mu3
    exact sig6_eq_of_stage5 z hx5 1 0 rk5_R8 rk6_R9 h5
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => x) (fun _ h => by omega) (fun _ h => by omega) (fun _ _ _ h => by omega)
      (fun a ha => by
        by_cases h3 : a = ⟨2, by decide⟩
        · subst h3; change gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 3) x; by_contra! hlt; exact hlt_mu3.not_gt ((act_num_three_lt_gamma_six_iff z x).mp hlt)
        · by_cases h12 : a = ⟨11, by decide⟩
          · subst h12; change gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 12) x; by_contra! hlt; exact hlt_mu3.not_gt ((act_num_twelve_lt_gamma_six_iff z x).mp hlt)
          · by_cases h48 : a = ⟨3, by decide⟩ ∨ a = ⟨7, by decide⟩ ∨ a = ⟨19, by decide⟩ ∨ a = ⟨23, by decide⟩
            · have hnone : rk6_R9 ⟨a.val, by omega⟩ = none := by revert a h48; decide
              rw [hnone]; exact hdead48 a h48
            · have hdead : rk6_R9 ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 8 := by
                revert a ha h3 h12 h48; decide
              rw [hdead.1]
              exact act_ge_gamma_six_of_a7_dvd64 z (k := 3) (by omega) (by omega) (by decide) hdead.2 h3_le)

private theorem lift_R9 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R9) :
    sig z 6 x = sigOfRank 6 rk6_R10 := by
  have hx5 : x < gamma (Alg) z 5 := lt_gamma_five_of_act_32_lt z (rk5_alive_of_sig h5 ⟨31, by decide⟩ rfl)
  have h4_le : gamma (Alg) z 4 ≤ x := by
    by_contra! hlt
    have h16 := act_fix_of_dvd' z (m := 16) (k := 4) (by decide) (by decide) hlt
    exact (rk5_dead_of_sig h5 ⟨15, by decide⟩ rfl).not_gt (h16 ▸ hx5)
  exact sig6_eq_of_stage5 z hx5 1 1 rk5_R9 rk6_R10 h5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => (Alg).act (num (Alg) z 16) x)
    (fun _ _ => rk5_dead_of_sig h5 ⟨15, by decide⟩ rfl)
    (fun _ _ => (act_num_sixteen_lt_gamma_six_iff z x).mpr hx5)
    (fun _ _ _ h => by omega)
    (fun a ha => by
      by_cases h16 : a = ⟨15, by decide⟩
      · subst h16; exact ⟨by decide, by decide, rfl⟩
      · have hdead : rk6_R10 ⟨a.val, by omega⟩ = none ∧ 64 ∣ a7 (a.val + 1) 16 := by
          revert a ha h16; decide
        rw [hdead.1]
        exact act_ge_gamma_six_of_a7_dvd64 z (k := 4) (by omega) (by omega) (by decide) hdead.2 h4_le)

private theorem lift_R10 (z : Self ho) {x : Set.Iio o} (h5 : sig z 5 x = sigOfRank 5 rk5_R10) :
    sig z 6 x = sigOfRank 6 rk6_R11 ∨ sig z 6 x = sigOfRank 6 rk6_R12 := by
  have h5_le : gamma (Alg) z 5 ≤ x := by
    by_contra! hlt
    have h32 := act_fix_of_dvd' z (m := 32) (k := 5) (by decide) (by decide) hlt
    exact (rk5_dead_of_sig h5 ⟨31, by decide⟩ rfl).not_gt (h32 ▸ hlt)
  by_cases hx6 : x < gamma (Alg) z 6
  · left
    ext a b
    · simp only [sig, sigOfRank, output]
      by_cases h63 : a.val = 63
      · have ha63 : a = ⟨63, by decide⟩ := Fin.ext h63
        rw [ha63, show rk6_R11 ⟨63, by decide⟩ = some 0 from rfl]
        simp only [act_fix_of_dvd' z (m := 64) (k := 6) (by decide) (by decide) hx6, hx6, decide_true, Option.isSome_some]
      · have hdead : rk6_R11 a = none ∧ 64 ∣ a7 (a.val + 1) 32 := by revert a h63; decide
        rw [hdead.1]
        have hge := act_ge_gamma_six_of_a7_dvd64 z (k := 5) (by omega) (by omega) (by decide) hdead.2 h5_le
        simp [hge.not_gt]
    · simp only [sig, sigOfRank, output]
      by_cases ha63 : a.val = 63
      · by_cases hb63 : b.val = 63
        · have ha' : a = ⟨63, by decide⟩ := Fin.ext ha63
          have hb' : b = ⟨63, by decide⟩ := Fin.ext hb63
          rw [ha', hb']; simp [rk6_R11]
        · have hdead : rk6_R11 b = none ∧ 64 ∣ a7 (b.val + 1) 32 := by revert b hb63; decide
          rw [hdead.1]
          have hge := act_ge_gamma_six_of_a7_dvd64 z (k := 5) (by omega) (by omega) (by decide) hdead.2 h5_le
          simp [hge.not_gt]
      · have hdead : rk6_R11 a = none ∧ 64 ∣ a7 (a.val + 1) 32 := by revert a ha63; decide
        rw [hdead.1]
        have hge := act_ge_gamma_six_of_a7_dvd64 z (k := 5) (by omega) (by omega) (by decide) hdead.2 h5_le
        simp [hge.not_gt]
  · right
    push Not at hx6
    ext a b
    · simp only [sig, sigOfRank, rk6_R12, output]
      have hge : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (a.val + 1)) x :=
        hx6.trans (((Alg).act_strictMono (num (Alg) z (a.val + 1))).le_apply)
      simp [hge.not_gt]
    · simp only [sig, sigOfRank, rk6_R12, output]
      have hge : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z (a.val + 1)) x :=
        hx6.trans (((Alg).act_strictMono (num (Alg) z (a.val + 1))).le_apply)
      simp [hge.not_gt]

/-- Upper bound: every stage-6 signature of any strong mover `z` lies in `canonicalAtlas6`. -/
theorem atlas_six_subset (z : Self ho) : Atlas z 6 ⊆ (canonicalAtlas6 : Set (Signature 6)) := by
  rintro _ ⟨x, rfl⟩
  have hmem5 : sig z 5 x ∈ (canonicalAtlas5 : Set (Signature 5)) := by
    rw [← GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z]
    exact ⟨x, rfl⟩
  rw [canonicalAtlas5_eq] at hmem5
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem5
  simp only [canonicalAtlas6, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hmem5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (lift_R0 z h)
  · exact Or.inr (Or.inl (lift_R1 z h))
  · exact Or.inr (Or.inr (Or.inl (lift_R2 z h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (lift_R3 z h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R4 z h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R5 z 3 1 rk5_R5a rk6_R5a
      (fun _ => ⟨11, by decide⟩) h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R5 z 5 3 rk5_R5b rk6_R5b
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩)
      h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R5 z 5 3 rk5_R5c rk6_R5c
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩)
      h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R5 z 6 4 rk5_R5d rk6_R5d
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩)
      h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R5 z 6 4 rk5_R5e rk6_R5e
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩)
      h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R6 z h)))))))))))
  · rcases lift_R7a z h with h7a | h7b
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7a)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7b))))))))))))
  · rcases lift_R7b z h with h7c | h7d
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7c)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7d))))))))))))))
  · rcases lift_R8 z h with h8a | h8b | h9
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8a)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8b))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lift_R9 z h)))))))))))))))))))
  · rcases lift_R10 z h with h11 | h12
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h12)))))))))))))))))))

end Stage5To6Lifting

/-! ## Section 4. Universal Realization of All 21 Canonical Stage-6 Signatures -/

section Realization6

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem mem_atlas5_of_mem_canon5 (z : Self ho) {s : Signature 5}
    (hs : s ∈ (canonicalAtlas5 : Set (Signature 5))) : ∃ x : Set.Iio o, sig z 5 x = s := by
  rw [← GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z] at hs
  exact hs

private theorem crit_num_3 (z : Self ho) : (Alg).crit (num (Alg) z 3) = gamma (Alg) z 0 := by
  change (Alg).crit ((Alg).app (num (Alg) z 2) z) = k0 z
  rw [(Alg).crit_app]
  exact (Alg).crit_fix (num (Alg) z 2) (k0 z) (by
    change k0 z < (Alg).crit ((Alg).app z z); rw [(Alg).crit_app]; exact (Alg).crit_lt z)

private theorem act_add_sub {g : Self ho} {a b : Set.Iio o} (hab : a.val + b.val < o) :
    (Alg).act g ⟨a.val + b.val, hab⟩ =
      ⟨((Alg).act g a).val + ((Alg).act g b).val,
        by
          have := act_add g a b hab
          exact (this ▸ ((Alg).act g ⟨a.val + b.val, hab⟩).prop)⟩ := by
  ext; exact act_add g a b hab

private theorem not_mem_range_of_between {g : Self ho} {u x : Set.Iio o}
    (h1 : (Alg).act g u < x) (h2 : ∀ v : Set.Iio o, u < v → x < (Alg).act g v) :
    ¬ ∃ w : Set.Iio o, (Alg).act g w = x := by
  rintro ⟨w, hw⟩
  rcases lt_trichotomy w u with hlt | rfl | hgt
  · exact ((((Alg).act_strictMono g) hlt).trans h1).ne hw
  · exact h1.ne hw
  · exact (h2 w hgt).ne' hw

/-- Helper: if `x ∈ [γ 3, μ₄)`, then `sig z 5 x` is `R7a` (if `x ∈ range 4`) or `R7b` (if `x ∉ range 4`). -/
private theorem sig5_of_band3_lt_mu4 (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 3 ≤ x) (hhi : x < mu4 z) :
    ((∃ u : Set.Iio o, (Alg).act (num (Alg) z 4) u = x) → sig z 5 x = sigOfRank 5 rk5_R7a) ∧
    ((¬ ∃ u : Set.Iio o, (Alg).act (num (Alg) z 4) u = x) → sig z 5 x = sigOfRank 5 rk5_R7b) := by
  have hmem5 : sig z 5 x ∈ (canonicalAtlas5 : Set (Signature 5)) := by
    rw [← GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z]; exact ⟨x, rfl⟩
  rw [canonicalAtlas5_eq] at hmem5
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem5
  have h3_dead : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 3) x :=
    act_ge_gamma_of_a7_dvd z (a := 3) (k := 3) (p := 5) (by decide) (by decide) (by decide) (by decide) (by decide) hlo
  have h4_alive : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 :=
    (act_num_four_lt_gamma_five_iff z x).mpr hhi
  have h7_or : sig z 5 x = sigOfRank 5 rk5_R7a ∨ sig z 5 x = sigOfRank 5 rk5_R7b := by
    rcases hmem5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exfalso; exact h3_dead.not_gt (rk5_alive_of_sig h ⟨2, by decide⟩ rfl)
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; exact (rk5_dead_of_sig h ⟨3, by decide⟩ rfl).not_gt h4_alive
    · exfalso; exact (rk5_dead_of_sig h ⟨3, by decide⟩ rfl).not_gt h4_alive
    · exfalso; exact (rk5_dead_of_sig h ⟨3, by decide⟩ rfl).not_gt h4_alive
  constructor
  · intro hrng4
    rcases h7_or with h | h
    · exact h
    · exfalso
      have hlt := (rk5_lt_iff_of_sig h (a := ⟨7, by decide⟩) (b := ⟨3, by decide⟩) rfl rfl).mpr (by decide)
      exact hlt.ne ((act_num_eight_eq_four_iff_of_lt_mu4 z hhi).mpr hrng4)
  · intro hnrng4
    rcases h7_or with h | h
    · exfalso
      have heq := rk5_eq_of_sig h (a := ⟨7, by decide⟩) (b := ⟨3, by decide⟩) rfl rfl
      exact hnrng4 ((act_num_eight_eq_four_iff_of_lt_mu4 z hhi).mp heq)
    · exact h

/-- Helper: if `x ∈ [μ₄, γ 4)`, then `sig z 5 x = R8`. -/
private theorem sig5_of_band3_ge_mu4 (z : Self ho) {x : Set.Iio o}
    (hlo : mu4 z ≤ x) (hhi : x < gamma (Alg) z 4) :
    sig z 5 x = sigOfRank 5 rk5_R8 := by
  have hmem5 : sig z 5 x ∈ (canonicalAtlas5 : Set (Signature 5)) := by
    rw [← GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z]; exact ⟨x, rfl⟩
  rw [canonicalAtlas5_eq] at hmem5
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem5
  have h4_dead : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 4) x := by
    by_contra! hlt; exact hlo.not_gt ((act_num_four_lt_gamma_five_iff z x).mp hlt)
  have h16_alive : (Alg).act (num (Alg) z 16) x < gamma (Alg) z 5 := by
    rw [act_fix_of_dvd' z (m := 16) (k := 4) (by decide) (by decide) hhi]
    exact hhi.trans (gamma_lt z (by decide))
  rcases hmem5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exfalso; exact h4_dead.not_gt (rk5_alive_of_sig h ⟨3, by decide⟩ rfl)
  · exact h
  · exfalso; exact (rk5_dead_of_sig h ⟨15, by decide⟩ rfl).not_gt h16_alive
  · exfalso; exact (rk5_dead_of_sig h ⟨15, by decide⟩ rfl).not_gt h16_alive

/-- Helper: if `x ≥ γ 5`, then `sig z 5 x = R10`. -/
private theorem sig5_of_ge_gamma_five (z : Self ho) {x : Set.Iio o} (hlo : gamma (Alg) z 5 ≤ x) :
    sig z 5 x = sigOfRank 5 rk5_R10 := by
  have hmem5 : sig z 5 x ∈ (canonicalAtlas5 : Set (Signature 5)) := by
    rw [← GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z]; exact ⟨x, rfl⟩
  rw [canonicalAtlas5_eq] at hmem5
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem5
  have h32_dead : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 32) x :=
    hlo.trans (((Alg).act_strictMono (num (Alg) z 32)).le_apply)
  rcases hmem5 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exfalso; exact h32_dead.not_gt (rk5_alive_of_sig h ⟨31, by decide⟩ rfl)
  · exact h

private theorem crit_num_2 (z : Self ho) : (Alg).crit (num (Alg) z 2) = gamma (Alg) z 1 :=
  crit_num_pow2 z 1

private theorem act_z_gamma_zero (z : Self ho) : (Alg).act z (gamma (Alg) z 0) = gamma (Alg) z 1 := by
  have h0 : gamma (Alg) z 0 = (Alg).crit z := (crit_num_pow2 z 0).symm
  rw [h0, ← (Alg).crit_app]
  exact crit_num_pow2 z 1

private theorem act_z_lt_mu_of_lt_gamma_one (z : Self ho) {v : Set.Iio o}
    (hv : v < gamma (Alg) z 1) : (Alg).act z v < mu z := by
  refine act_z_lt_mu z ?_
  change v.val < ((Alg).act z ((Alg).crit z)).val
  rw [← (Alg).crit_app, show (Alg).crit ((Alg).app z z) = gamma (Alg) z 1 from crit_num_2 z]
  exact hv

private theorem witness_R7a (z : Self ho) : sigOfRank 6 rk6_R7a ∈ Atlas z 6 := by
  refine ⟨gamma (Alg) z 3, ?_⟩
  have h5 := (sig5_of_band3_lt_mu4 z le_rfl (gamma_three_lt_mu4 z)).1
    ⟨gamma (Alg) z 2, act_num_four_gamma_two z⟩
  rcases lift_R7a z h5 with h | h
  · exact h
  · exfalso
    have hlt := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨2, by decide⟩
    have heq : (Alg).act (num (Alg) z 12) (gamma (Alg) z 3) = (Alg).act (num (Alg) z 3) (gamma (Alg) z 3) :=
      (act_num_twelve_eq_three_iff_of_lt_mu3 z ((gamma_three_lt_mu4 z).trans (mu4_lt_mu3 z))).mpr
        ⟨gamma (Alg) z 1, act_num_three_gamma_one z⟩
    simp only [sig, sigOfRank, rk6_R7b, output, heq, lt_irrefl, false_and, decide_false] at hlt
    exact Bool.false_ne_true hlt

private theorem witness_R7b (z : Self ho) : sigOfRank 6 rk6_R7b ∈ Atlas z 6 := by
  have hg20_lt : (gamma (Alg) z 2).val + (gamma (Alg) z 0).val < (gamma (Alg) z 3).val := by
    have h := add_lt_crit (num (Alg) z 8)
      (by rw [crit_num_8 z]; exact gamma_lt z (by decide : 2 < 3))
      (by rw [crit_num_8 z]; exact gamma_lt z (by decide : 0 < 3))
    rwa [crit_num_8 z] at h
  let u : Set.Iio o := ⟨(gamma (Alg) z 2).val + (gamma (Alg) z 0).val, hg20_lt.trans (gamma (Alg) z 3).prop⟩
  let x : Set.Iio o := (Alg).act (num (Alg) z 4) u
  have hx_val : x.val = (gamma (Alg) z 3).val + (gamma (Alg) z 0).val := by
    have h := act_add (num (Alg) z 4) (gamma (Alg) z 2) (gamma (Alg) z 0) (hg20_lt.trans (gamma (Alg) z 3).prop)
    rw [act_num_four_gamma_two z, act_fix_of_dvd' z (m := 4) (k := 2) (by decide) (by decide) (gamma_lt z (by decide))] at h
    exact h
  have hlo : gamma (Alg) z 3 ≤ x := by
    change (gamma (Alg) z 3).val ≤ x.val; rw [hx_val]; exact le_self_add
  have hhi : x < mu4 z :=
    act_z_lt_mu (num (Alg) z 4) (by
      change u < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2)
      rwa [act_num_four_gamma_two z])
  have hnrng3 : ¬ ∃ w : Set.Iio o, (Alg).act (num (Alg) z 3) w = x := by
    rintro ⟨w, hw⟩
    by_cases hw1 : w < gamma (Alg) z 1
    · have h3w : (Alg).act (num (Alg) z 3) w < gamma (Alg) z 3 := by
        rw [← act_num_three_gamma_one z]; exact (Alg).act_strictMono _ hw1
      exact h3w.not_ge (hw ▸ hlo)
    · push Not at hw1
      let β := w.val - (gamma (Alg) z 1).val
      have hβ_lt : β < o := (Ordinal.sub_le_self _ _).trans_lt w.prop
      have hw_eq : w = ⟨(gamma (Alg) z 1).val + β, (Ordinal.add_sub_cancel_of_le hw1).symm ▸ w.prop⟩ :=
        Subtype.ext (Ordinal.add_sub_cancel_of_le hw1).symm
      have h3w : x.val = (gamma (Alg) z 3).val + ((Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩).val := by
        rw [← hw]; conv_lhs => rw [hw_eq]
        rw [act_add (num (Alg) z 3) (gamma (Alg) z 1) ⟨β, hβ_lt⟩, act_num_three_gamma_one z]
      rw [hx_val] at h3w
      have h3β : ((Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩).val = (gamma (Alg) z 0).val :=
        add_left_cancel h3w.symm
      by_cases hβ0 : β < (gamma (Alg) z 0).val
      · have hfix : (Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩ = ⟨β, hβ_lt⟩ :=
          (Alg).crit_fix (num (Alg) z 3) _ (by rw [crit_num_3 z]; exact hβ0)
        have hEq : β = (gamma (Alg) z 0).val := by
          have hv := congrArg Subtype.val hfix
          exact hv.symm.trans h3β
        exact hβ0.ne hEq
      · push Not at hβ0
        have hge : gamma (Alg) z 2 ≤ (Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩ := by
          rw [← act_num_three_gamma_zero z]; exact ((Alg).act_strictMono _).monotone hβ0
        have hle : (gamma (Alg) z 2).val ≤ (gamma (Alg) z 0).val := h3β ▸ hge
        exact (gamma_lt z (by decide : 0 < 2)).not_ge hle
  refine ⟨x, ?_⟩
  have h5 := (sig5_of_band3_lt_mu4 z hlo hhi).1 ⟨u, rfl⟩
  rcases lift_R7a z h5 with h | h
  · exfalso
    have hlt : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x :=
      lt_of_le_of_ne (act_num_twelve_le_three_of_lt_mu3 z (hhi.trans (mu4_lt_mu3 z)))
        (mt (act_num_twelve_eq_three_iff_of_lt_mu3 z (hhi.trans (mu4_lt_mu3 z))).mp hnrng3)
    have hfalse := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨2, by decide⟩
    have h3lt := (act_num_three_lt_gamma_six_iff z x).mpr (hhi.trans (mu4_lt_mu3 z))
    have h12lt := hlt.trans h3lt
    simp only [sig, sigOfRank, rk6_R7a, output, hlt, h12lt, h3lt, and_self, decide_true] at hfalse
    exact Bool.noConfusion hfalse
  · exact h

private theorem witness_R7c (z : Self ho) : sigOfRank 6 rk6_R7c ∈ Atlas z 6 := by
  have hg10_lt : (gamma (Alg) z 1).val + (gamma (Alg) z 0).val < (gamma (Alg) z 2).val := by
    have h := add_lt_crit (num (Alg) z 4)
      (by rw [crit_num_4 z]; exact gamma_lt z (by decide : 1 < 2))
      (by rw [crit_num_4 z]; exact gamma_lt z (by decide : 0 < 2))
    rwa [crit_num_4 z] at h
  let u : Set.Iio o := ⟨(gamma (Alg) z 1).val + (gamma (Alg) z 0).val, hg10_lt.trans (gamma (Alg) z 2).prop⟩
  let x : Set.Iio o := (Alg).act (num (Alg) z 3) u
  have hx_val : x.val = (gamma (Alg) z 3).val + (gamma (Alg) z 2).val := by
    have h := act_add (num (Alg) z 3) (gamma (Alg) z 1) (gamma (Alg) z 0) (hg10_lt.trans (gamma (Alg) z 2).prop)
    rw [act_num_three_gamma_one z, act_num_three_gamma_zero z] at h
    exact h
  have hlo : gamma (Alg) z 3 ≤ x := by
    change (gamma (Alg) z 3).val ≤ x.val; rw [hx_val]; exact le_self_add
  have hhi : x < mu4 z := by
    have hlt_mu : u < mu z := by
      -- γ 1 + γ 0 < 1(γ 0 + γ 0) < μ!
      have hg00 : (gamma (Alg) z 0).val + (gamma (Alg) z 0).val < (gamma (Alg) z 1).val := by
        have h := add_lt_crit (num (Alg) z 2)
          (by rw [crit_num_2 z]; exact gamma_lt z (by decide : 0 < 1))
          (by rw [crit_num_2 z]; exact gamma_lt z (by decide : 0 < 1))
        rwa [crit_num_2 z] at h
      let v : Set.Iio o := ⟨(gamma (Alg) z 0).val + (gamma (Alg) z 0).val, hg00.trans (gamma (Alg) z 1).prop⟩
      have h1v : ((Alg).act z v).val = (gamma (Alg) z 1).val + (gamma (Alg) z 1).val := by
        have h := act_add z (gamma (Alg) z 0) (gamma (Alg) z 0) (hg00.trans (gamma (Alg) z 1).prop)
        rwa [act_z_gamma_zero z] at h
      have huv : u < (Alg).act z v := by
        change (gamma (Alg) z 1).val + (gamma (Alg) z 0).val < ((Alg).act z v).val
        rw [h1v]
        exact (add_lt_add_iff_left _).2 (gamma_lt z (by decide : 0 < 1))
      exact huv.trans (act_z_lt_mu_of_lt_gamma_one z hg00)
    exact act_num_three_lt_mu4_of_lt_mu z hlt_mu
  have hnrng4 : ¬ ∃ w : Set.Iio o, (Alg).act (num (Alg) z 4) w = x := by
    rintro ⟨w, hw⟩
    by_cases hw2 : w < gamma (Alg) z 2
    · have hfix := act_fix_of_dvd' z (m := 4) (k := 2) (by decide) (by decide) hw2
      rw [hw] at hfix
      exact (hw2.trans (gamma_lt z (by decide : 2 < 3))).not_ge (hfix ▸ hlo)
    · push Not at hw2
      let β := w.val - (gamma (Alg) z 2).val
      have hβ_lt : β < o := (Ordinal.sub_le_self _ _).trans_lt w.prop
      have hw_eq : w = ⟨(gamma (Alg) z 2).val + β, (Ordinal.add_sub_cancel_of_le hw2).symm ▸ w.prop⟩ :=
        Subtype.ext (Ordinal.add_sub_cancel_of_le hw2).symm
      have h4w : x.val = (gamma (Alg) z 3).val + ((Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩).val := by
        rw [← hw]; conv_lhs => rw [hw_eq]
        rw [act_add (num (Alg) z 4) (gamma (Alg) z 2) ⟨β, hβ_lt⟩, act_num_four_gamma_two z]
      rw [hx_val] at h4w
      have h4β : ((Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩).val = (gamma (Alg) z 2).val :=
        add_left_cancel h4w.symm
      by_cases hβ2 : β < (gamma (Alg) z 2).val
      · have hfix := act_fix_of_dvd' z (m := 4) (k := 2) (by decide) (by decide)
          (show (⟨β, hβ_lt⟩ : Set.Iio o) < gamma (Alg) z 2 from hβ2)
        have hEq : β = (gamma (Alg) z 2).val := (congrArg Subtype.val hfix).symm.trans h4β
        exact hβ2.ne hEq
      · push Not at hβ2
        have hge : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩ := by
          rw [← act_num_four_gamma_two z]; exact ((Alg).act_strictMono _).monotone hβ2
        have hle : (gamma (Alg) z 3).val ≤ (gamma (Alg) z 2).val := h4β ▸ hge
        exact (gamma_lt z (by decide : 2 < 3)).not_ge hle
  refine ⟨x, ?_⟩
  have h5 := (sig5_of_band3_lt_mu4 z hlo hhi).2 hnrng4
  rcases lift_R7b z h5 with h | h
  · exact h
  · exfalso
    have hlt := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨2, by decide⟩
    have heq : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x :=
      (act_num_twelve_eq_three_iff_of_lt_mu3 z (hhi.trans (mu4_lt_mu3 z))).mpr ⟨u, rfl⟩
    simp only [sig, sigOfRank, rk6_R7d, output, heq, lt_irrefl, false_and, decide_false] at hlt
    exact Bool.false_ne_true hlt

private theorem witness_R7d (z : Self ho) : sigOfRank 6 rk6_R7d ∈ Atlas z 6 := by
  have hlt32 : (gamma (Alg) z 3).val + (gamma (Alg) z 2).val < (mu4 z).val := by
    have hg10_lt : (gamma (Alg) z 1).val + (gamma (Alg) z 0).val < (gamma (Alg) z 2).val := by
      have h := add_lt_crit (num (Alg) z 4)
        (by rw [crit_num_4 z]; exact gamma_lt z (by decide : 1 < 2))
        (by rw [crit_num_4 z]; exact gamma_lt z (by decide : 0 < 2))
      rwa [crit_num_4 z] at h
    have hg00 : (gamma (Alg) z 0).val + (gamma (Alg) z 0).val < (gamma (Alg) z 1).val := by
      have h := add_lt_crit (num (Alg) z 2)
        (by rw [crit_num_2 z]; exact gamma_lt z (by decide : 0 < 1))
        (by rw [crit_num_2 z]; exact gamma_lt z (by decide : 0 < 1))
      rwa [crit_num_2 z] at h
    let v : Set.Iio o := ⟨(gamma (Alg) z 0).val + (gamma (Alg) z 0).val, hg00.trans (gamma (Alg) z 1).prop⟩
    have h1v : ((Alg).act z v).val = (gamma (Alg) z 1).val + (gamma (Alg) z 1).val := by
      have h := act_add z (gamma (Alg) z 0) (gamma (Alg) z 0) (hg00.trans (gamma (Alg) z 1).prop)
      rwa [act_z_gamma_zero z] at h
    have hu_lt_mu : (⟨(gamma (Alg) z 1).val + (gamma (Alg) z 0).val, hg10_lt.trans (gamma (Alg) z 2).prop⟩ : Set.Iio o) < mu z := by
      refine (show _ < (Alg).act z v from ?_).trans (act_z_lt_mu_of_lt_gamma_one z hg00)
      change (gamma (Alg) z 1).val + (gamma (Alg) z 0).val < ((Alg).act z v).val
      rw [h1v]; exact (add_lt_add_iff_left _).2 (gamma_lt z (by decide : 0 < 1))
    have h3u := act_num_three_lt_mu4_of_lt_mu z hu_lt_mu
    have h3u_val := act_add (num (Alg) z 3) (gamma (Alg) z 1) (gamma (Alg) z 0) (hg10_lt.trans (gamma (Alg) z 2).prop)
    rw [act_num_three_gamma_one z, act_num_three_gamma_zero z] at h3u_val
    rwa [← h3u_val]
  -- Now add γ 0: `x = (γ 3 + γ 2) + γ 0 < μ₄` since `μ₄ = 3(μ)` is closed under `+ γ 0`
  have hlt_mu4 : ((gamma (Alg) z 3).val + (gamma (Alg) z 2).val) + (gamma (Alg) z 0).val < (mu4 z).val := by
    have hlt_add : (gamma (Alg) z 3).val + ((gamma (Alg) z 2).val + (gamma (Alg) z 0).val) < (mu4 z).val := by
      have hg00 : (gamma (Alg) z 0).val + (gamma (Alg) z 0).val < (gamma (Alg) z 1).val := by
        have h := add_lt_crit (num (Alg) z 2)
          (by rw [crit_num_2 z]; exact gamma_lt z (by decide : 0 < 1))
          (by rw [crit_num_2 z]; exact gamma_lt z (by decide : 0 < 1))
        rwa [crit_num_2 z] at h
      let v : Set.Iio o := ⟨(gamma (Alg) z 0).val + (gamma (Alg) z 0).val, hg00.trans (gamma (Alg) z 1).prop⟩
      have hg100 : (gamma (Alg) z 1).val + ((gamma (Alg) z 0).val + (gamma (Alg) z 0).val) < (gamma (Alg) z 2).val := by
        have h := add_lt_crit (num (Alg) z 4)
          (α := gamma (Alg) z 1) (β := v)
          (by rw [crit_num_4 z]; exact gamma_lt z (by decide : 1 < 2))
          (by rw [crit_num_4 z]; exact show v.val < (gamma (Alg) z 2).val from hg00.trans (gamma_lt z (by decide : 1 < 2)))
        rwa [crit_num_4 z] at h
      have h100_mu : (⟨(gamma (Alg) z 1).val + ((gamma (Alg) z 0).val + (gamma (Alg) z 0).val),
          hg100.trans (gamma (Alg) z 2).prop⟩ : Set.Iio o) < mu z := by
        have h1v : ((Alg).act z v).val = (gamma (Alg) z 1).val + (gamma (Alg) z 1).val := by
          have h := act_add z (gamma (Alg) z 0) (gamma (Alg) z 0) (hg00.trans (gamma (Alg) z 1).prop)
          rwa [act_z_gamma_zero z] at h
        refine (show _ < (Alg).act z v from ?_).trans (act_z_lt_mu_of_lt_gamma_one z hg00)
        change (gamma (Alg) z 1).val + ((gamma (Alg) z 0).val + (gamma (Alg) z 0).val) < ((Alg).act z v).val
        rw [h1v]; exact (add_lt_add_iff_left _).2 hg00
      have h3u := act_num_three_lt_mu4_of_lt_mu z h100_mu
      have hg00_lt : (gamma (Alg) z 0).val + (gamma (Alg) z 0).val < o :=
        hg00.trans (gamma (Alg) z 1).prop
      have h3_00 : ((Alg).act (num (Alg) z 3) ⟨(gamma (Alg) z 0).val + (gamma (Alg) z 0).val, hg00_lt⟩).val =
          (gamma (Alg) z 2).val + (gamma (Alg) z 2).val := by
        rw [act_add (num (Alg) z 3) (gamma (Alg) z 0) (gamma (Alg) z 0) hg00_lt, act_num_three_gamma_zero z]
      have h3u_val : ((Alg).act (num (Alg) z 3) ⟨(gamma (Alg) z 1).val + ((gamma (Alg) z 0).val + (gamma (Alg) z 0).val),
          hg100.trans (gamma (Alg) z 2).prop⟩).val =
          (gamma (Alg) z 3).val + ((gamma (Alg) z 2).val + (gamma (Alg) z 2).val) := by
        rw [act_add (num (Alg) z 3) (gamma (Alg) z 1) ⟨_, hg00_lt⟩, act_num_three_gamma_one z, h3_00]
      have h02 : (gamma (Alg) z 0).val < (gamma (Alg) z 2).val := gamma_lt z (by decide : 0 < 2)
      have hstep : (gamma (Alg) z 3).val + ((gamma (Alg) z 2).val + (gamma (Alg) z 0).val) <
          (gamma (Alg) z 3).val + ((gamma (Alg) z 2).val + (gamma (Alg) z 2).val) :=
        (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 h02)
      exact hstep.trans (h3u_val ▸ (show _ < (mu4 z).val from h3u))
    rwa [add_assoc]
  let x : Set.Iio o := ⟨((gamma (Alg) z 3).val + (gamma (Alg) z 2).val) + (gamma (Alg) z 0).val,
    hlt_mu4.trans (mu4 z).prop⟩
  have hlo : gamma (Alg) z 3 ≤ x := by
    change (gamma (Alg) z 3).val ≤ ((gamma (Alg) z 3).val + (gamma (Alg) z 2).val) + (gamma (Alg) z 0).val
    exact le_self_add.trans le_self_add
  have hnrng4 : ¬ ∃ w : Set.Iio o, (Alg).act (num (Alg) z 4) w = x := by
    rintro ⟨w, hw⟩
    by_cases hw2 : w < gamma (Alg) z 2
    · have hfix := act_fix_of_dvd' z (m := 4) (k := 2) (by decide) (by decide) hw2
      rw [hw] at hfix
      exact (hw2.trans (gamma_lt z (by decide : 2 < 3))).not_ge (hfix ▸ hlo)
    · push Not at hw2
      let β := w.val - (gamma (Alg) z 2).val
      have hβ_lt : β < o := (Ordinal.sub_le_self _ _).trans_lt w.prop
      have hw_eq : w = ⟨(gamma (Alg) z 2).val + β, (Ordinal.add_sub_cancel_of_le hw2).symm ▸ w.prop⟩ :=
        Subtype.ext (Ordinal.add_sub_cancel_of_le hw2).symm
      have h4w : x.val = (gamma (Alg) z 3).val + ((Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩).val := by
        rw [← hw]; conv_lhs => rw [hw_eq]
        rw [act_add (num (Alg) z 4) (gamma (Alg) z 2) ⟨β, hβ_lt⟩, act_num_four_gamma_two z]
      have h4β : ((Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩).val = (gamma (Alg) z 2).val + (gamma (Alg) z 0).val := by
        have : (gamma (Alg) z 3).val + ((gamma (Alg) z 2).val + (gamma (Alg) z 0).val) =
            (gamma (Alg) z 3).val + ((Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩).val := by
          rw [← add_assoc]; exact h4w
        exact (add_left_cancel this).symm
      by_cases hβ2 : β < (gamma (Alg) z 2).val
      · have hfix := act_fix_of_dvd' z (m := 4) (k := 2) (by decide) (by decide)
          (show (⟨β, hβ_lt⟩ : Set.Iio o) < gamma (Alg) z 2 from hβ2)
        have hle : (gamma (Alg) z 2).val ≤ β := by
          have hv : ((Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩).val = β := congrArg Subtype.val hfix
          rw [← hv, h4β]; exact le_self_add
        exact hβ2.not_ge hle
      · push Not at hβ2
        have hge : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 4) ⟨β, hβ_lt⟩ := by
          rw [← act_num_four_gamma_two z]; exact ((Alg).act_strictMono _).monotone hβ2
        have h20_lt3 : (gamma (Alg) z 2).val + (gamma (Alg) z 0).val < (gamma (Alg) z 3).val := by
          have h := add_lt_crit (num (Alg) z 8)
            (by rw [crit_num_8 z]; exact gamma_lt z (by decide : 2 < 3))
            (by rw [crit_num_8 z]; exact gamma_lt z (by decide : 0 < 3))
          rwa [crit_num_8 z] at h
        exact h20_lt3.not_ge (h4β ▸ hge)
  have hnrng3 : ¬ ∃ w : Set.Iio o, (Alg).act (num (Alg) z 3) w = x := by
    rintro ⟨w, hw⟩
    by_cases hw1 : w < gamma (Alg) z 1
    · have h3w : (Alg).act (num (Alg) z 3) w < gamma (Alg) z 3 := by
        rw [← act_num_three_gamma_one z]; exact (Alg).act_strictMono _ hw1
      exact h3w.not_ge (hw ▸ hlo)
    · push Not at hw1
      let β := w.val - (gamma (Alg) z 1).val
      have hβ_lt : β < o := (Ordinal.sub_le_self _ _).trans_lt w.prop
      have hw_eq : w = ⟨(gamma (Alg) z 1).val + β, (Ordinal.add_sub_cancel_of_le hw1).symm ▸ w.prop⟩ :=
        Subtype.ext (Ordinal.add_sub_cancel_of_le hw1).symm
      have h3w : x.val = (gamma (Alg) z 3).val + ((Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩).val := by
        rw [← hw]; conv_lhs => rw [hw_eq]
        rw [act_add (num (Alg) z 3) (gamma (Alg) z 1) ⟨β, hβ_lt⟩, act_num_three_gamma_one z]
      have h3β : ((Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩).val = (gamma (Alg) z 2).val + (gamma (Alg) z 0).val := by
        have : (gamma (Alg) z 3).val + ((gamma (Alg) z 2).val + (gamma (Alg) z 0).val) =
            (gamma (Alg) z 3).val + ((Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩).val := by
          rw [← add_assoc]; exact h3w
        exact (add_left_cancel this).symm
      by_cases hβ0 : β < (gamma (Alg) z 0).val
      · have hfix : (Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩ = ⟨β, hβ_lt⟩ :=
          (Alg).crit_fix (num (Alg) z 3) _ (by rw [crit_num_3 z]; exact hβ0)
        have hle : (gamma (Alg) z 2).val ≤ β := by
          have hv : ((Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩).val = β := congrArg Subtype.val hfix
          rw [← hv, h3β]; exact le_self_add
        exact (hβ0.trans (gamma_lt z (by decide : 0 < 2))).not_ge hle
      · push Not at hβ0
        let δ := β - (gamma (Alg) z 0).val
        have hδ_lt : δ < o := (Ordinal.sub_le_self _ _).trans_lt hβ_lt
        have hβ_eq : (⟨β, hβ_lt⟩ : Set.Iio o) = ⟨(gamma (Alg) z 0).val + δ, (Ordinal.add_sub_cancel_of_le hβ0).symm ▸ hβ_lt⟩ :=
          Subtype.ext (Ordinal.add_sub_cancel_of_le hβ0).symm
        have h3β' : ((Alg).act (num (Alg) z 3) ⟨β, hβ_lt⟩).val = (gamma (Alg) z 2).val + ((Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩).val := by
          conv_lhs => rw [hβ_eq]
          rw [act_add (num (Alg) z 3) (gamma (Alg) z 0) ⟨δ, hδ_lt⟩, act_num_three_gamma_zero z]
        rw [h3β'] at h3β
        have h3δ : ((Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩).val = (gamma (Alg) z 0).val :=
          add_left_cancel h3β
        by_cases hδ0 : δ < (gamma (Alg) z 0).val
        · have hfix : (Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩ = ⟨δ, hδ_lt⟩ :=
            (Alg).crit_fix (num (Alg) z 3) _ (by rw [crit_num_3 z]; exact hδ0)
          have hEq : δ = (gamma (Alg) z 0).val := (congrArg Subtype.val hfix).symm.trans h3δ
          exact hδ0.ne hEq
        · push Not at hδ0
          have hge : gamma (Alg) z 2 ≤ (Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩ := by
            rw [← act_num_three_gamma_zero z]; exact ((Alg).act_strictMono _).monotone hδ0
          have hle : (gamma (Alg) z 2).val ≤ (gamma (Alg) z 0).val := h3δ ▸ hge
          exact (gamma_lt z (by decide : 0 < 2)).not_ge hle
  refine ⟨x, ?_⟩
  have h5 := (sig5_of_band3_lt_mu4 z hlo hlt_mu4).2 hnrng4
  rcases lift_R7b z h5 with h | h
  · exfalso
    have hlt : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x :=
      lt_of_le_of_ne (act_num_twelve_le_three_of_lt_mu3 z (hlt_mu4.trans (mu4_lt_mu3 z)))
        (mt (act_num_twelve_eq_three_iff_of_lt_mu3 z (hlt_mu4.trans (mu4_lt_mu3 z))).mp hnrng3)
    have hfalse := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨2, by decide⟩
    have h3lt := (act_num_three_lt_gamma_six_iff z x).mpr (hlt_mu4.trans (mu4_lt_mu3 z))
    have h12lt := hlt.trans h3lt
    simp only [sig, sigOfRank, rk6_R7c, output, hlt, h12lt, h3lt, and_self, decide_true] at hfalse
    exact Bool.noConfusion hfalse
  · exact h

private theorem witness_R8a (z : Self ho) : sigOfRank 6 rk6_R8a ∈ Atlas z 6 := by
  refine ⟨mu4 z, ?_⟩
  have h5 := sig5_of_band3_ge_mu4 z le_rfl (mu4_lt_gamma_four z)
  rcases lift_R8 z h5 with h | h | h
  · exact h
  · exfalso
    have hlt := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨2, by decide⟩
    have heq : (Alg).act (num (Alg) z 12) (mu4 z) = (Alg).act (num (Alg) z 3) (mu4 z) :=
      (act_num_twelve_eq_three_iff_of_lt_mu3 z (mu4_lt_mu3 z)).mpr ⟨mu z, act_num_three_mu z⟩
    simp only [sig, sigOfRank, rk6_R8b, output, heq, lt_irrefl, false_and, decide_false] at hlt
    exact Bool.false_ne_true hlt
  · exfalso
    have hal := congrFun (congrArg Prod.fst h) ⟨2, by decide⟩
    have h3lt := (act_num_three_lt_gamma_six_iff z (mu4 z)).mpr (mu4_lt_mu3 z)
    simp only [sig, sigOfRank, rk6_R9, output, h3lt, decide_true] at hal
    exact Bool.noConfusion hal

private theorem witness_R8b (z : Self ho) : sigOfRank 6 rk6_R8b ∈ Atlas z 6 := by
  have hlt_mu3 : (mu4 z).val + (gamma (Alg) z 0).val < (mu3 z).val := by
    have hmu_add : (mu z).val + (gamma (Alg) z 0).val < (gamma (Alg) z 2).val := by
      have h := add_lt_crit (num (Alg) z 4)
        (by rw [crit_num_4 z]; exact mu_lt_gamma_two z)
        (by rw [crit_num_4 z]; exact gamma_lt z (by decide : 0 < 2))
      rwa [crit_num_4 z] at h
    let v : Set.Iio o := ⟨(mu z).val + (gamma (Alg) z 0).val, hmu_add.trans (gamma (Alg) z 2).prop⟩
    have h3v_lt : (Alg).act (num (Alg) z 3) v < mu3 z := act_num_three_lt_mu3_of_lt_gamma_two z hmu_add
    have h3v_val : ((Alg).act (num (Alg) z 3) v).val = (mu4 z).val + (gamma (Alg) z 2).val := by
      rw [act_add (num (Alg) z 3) (mu z) (gamma (Alg) z 0) (hmu_add.trans (gamma (Alg) z 2).prop),
          act_num_three_mu z, act_num_three_gamma_zero z]
    have h02 : (gamma (Alg) z 0).val < (gamma (Alg) z 2).val := gamma_lt z (by decide : 0 < 2)
    exact ((add_lt_add_iff_left _).2 h02).trans (h3v_val ▸ (show _ < (mu3 z).val from h3v_lt))
  let x : Set.Iio o := ⟨(mu4 z).val + (gamma (Alg) z 0).val, hlt_mu3.trans (mu3 z).prop⟩
  have hlo : mu4 z ≤ x := by change (mu4 z).val ≤ (mu4 z).val + (gamma (Alg) z 0).val; exact le_self_add
  have hnrng3 : ¬ ∃ w : Set.Iio o, (Alg).act (num (Alg) z 3) w = x := by
    rintro ⟨w, hw⟩
    by_cases hwmu : w < mu z
    · exact (act_num_three_lt_mu4_of_lt_mu z hwmu).not_ge (hw ▸ hlo)
    · push Not at hwmu
      let δ := w.val - (mu z).val
      have hδ_lt : δ < o := (Ordinal.sub_le_self _ _).trans_lt w.prop
      have hw_eq : w = ⟨(mu z).val + δ, (Ordinal.add_sub_cancel_of_le hwmu).symm ▸ w.prop⟩ :=
        Subtype.ext (Ordinal.add_sub_cancel_of_le hwmu).symm
      have h3w : x.val = (mu4 z).val + ((Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩).val := by
        rw [← hw]; conv_lhs => rw [hw_eq]
        rw [act_add (num (Alg) z 3) (mu z) ⟨δ, hδ_lt⟩, act_num_three_mu z]
      have h3δ : ((Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩).val = (gamma (Alg) z 0).val :=
        add_left_cancel h3w.symm
      by_cases hδ0 : δ < (gamma (Alg) z 0).val
      · have hfix : (Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩ = ⟨δ, hδ_lt⟩ :=
          (Alg).crit_fix (num (Alg) z 3) _ (by rw [crit_num_3 z]; exact hδ0)
        have hEq : δ = (gamma (Alg) z 0).val := (congrArg Subtype.val hfix).symm.trans h3δ
        exact hδ0.ne hEq
      · push Not at hδ0
        have hge : gamma (Alg) z 2 ≤ (Alg).act (num (Alg) z 3) ⟨δ, hδ_lt⟩ := by
          rw [← act_num_three_gamma_zero z]; exact ((Alg).act_strictMono _).monotone hδ0
        have hle : (gamma (Alg) z 2).val ≤ (gamma (Alg) z 0).val := h3δ ▸ hge
        exact (gamma_lt z (by decide : 0 < 2)).not_ge hle
  refine ⟨x, ?_⟩
  have h5 := sig5_of_band3_ge_mu4 z hlo (hlt_mu3.trans (mu3_lt_gamma_four z))
  rcases lift_R8 z h5 with h | h | h
  · exfalso
    have hlt : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x :=
      lt_of_le_of_ne (act_num_twelve_le_three_of_lt_mu3 z hlt_mu3)
        (mt (act_num_twelve_eq_three_iff_of_lt_mu3 z hlt_mu3).mp hnrng3)
    have hfalse := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨2, by decide⟩
    have h3lt := (act_num_three_lt_gamma_six_iff z x).mpr hlt_mu3
    have h12lt := hlt.trans h3lt
    simp only [sig, sigOfRank, rk6_R8a, output, hlt, h12lt, h3lt, and_self, decide_true] at hfalse
    exact Bool.noConfusion hfalse
  · exact h
  · exfalso
    have hal := congrFun (congrArg Prod.fst h) ⟨2, by decide⟩
    have h3lt := (act_num_three_lt_gamma_six_iff z x).mpr hlt_mu3
    simp only [sig, sigOfRank, rk6_R9, output, h3lt, decide_true] at hal
    exact Bool.noConfusion hal

private theorem witness_R9 (z : Self ho) : sigOfRank 6 rk6_R9 ∈ Atlas z 6 := by
  refine ⟨mu3 z, ?_⟩
  have h5 := sig5_of_band3_ge_mu4 z (mu4_lt_mu3 z).le (mu3_lt_gamma_four z)
  rcases lift_R8 z h5 with h | h | h
  · exfalso
    have hal := congrFun (congrArg Prod.fst h) ⟨2, by decide⟩
    have h3ge : ¬ (Alg).act (num (Alg) z 3) (mu3 z) < gamma (Alg) z 6 :=
      fun hlt => (lt_irrefl (mu3 z)) ((act_num_three_lt_gamma_six_iff z _).mp hlt)
    simp only [sig, sigOfRank, rk6_R8a, output, h3ge, decide_false] at hal
    exact Bool.false_ne_true hal
  · exfalso
    have hal := congrFun (congrArg Prod.fst h) ⟨2, by decide⟩
    have h3ge : ¬ (Alg).act (num (Alg) z 3) (mu3 z) < gamma (Alg) z 6 :=
      fun hlt => (lt_irrefl (mu3 z)) ((act_num_three_lt_gamma_six_iff z _).mp hlt)
    simp only [sig, sigOfRank, rk6_R8b, output, h3ge, decide_false] at hal
    exact Bool.false_ne_true hal
  · exact h

private theorem witness_R11 (z : Self ho) : sigOfRank 6 rk6_R11 ∈ Atlas z 6 := by
  refine ⟨gamma (Alg) z 5, ?_⟩
  have h5 := sig5_of_ge_gamma_five z le_rfl
  rcases lift_R10 z h5 with h | h
  · exact h
  · exfalso
    have hal := congrFun (congrArg Prod.fst h) ⟨63, by decide⟩
    have h64 : (Alg).act (num (Alg) z 64) (gamma (Alg) z 5) < gamma (Alg) z 6 := by
      rw [act_fix_of_dvd' z (m := 64) (k := 6) (by decide) (by decide) (gamma_lt z (by decide))]
      exact gamma_lt z (by decide)
    simp only [sig, sigOfRank, rk6_R12, output, h64, decide_true] at hal
    exact Bool.noConfusion hal

private theorem witness_R12 (z : Self ho) : sigOfRank 6 rk6_R12 ∈ Atlas z 6 := by
  refine ⟨gamma (Alg) z 6, ?_⟩
  have h5 := sig5_of_ge_gamma_five z (gamma_lt z (by decide : 5 < 6)).le
  rcases lift_R10 z h5 with h | h
  · exfalso
    have hal := congrFun (congrArg Prod.fst h) ⟨63, by decide⟩
    have h64 : ¬ (Alg).act (num (Alg) z 64) (gamma (Alg) z 6) < gamma (Alg) z 6 :=
      (((Alg).act_strictMono (num (Alg) z 64)).le_apply).not_gt
    simp only [sig, sigOfRank, rk6_R11, output, h64, decide_false] at hal
    exact Bool.false_ne_true hal
  · exact h

/-- Lower bound: all 21 canonical stage-6 signatures are realized by every strong mover `z`. -/
theorem canonicalAtlas6_subset (z : Self ho) :
    (canonicalAtlas6 : Set (Signature 6)) ⊆ Atlas z 6 := by
  intro s hs
  simp only [canonicalAtlas6, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  have hmem5 : ∀ r ∈ ({sigOfRank 5 rk5_R0, sigOfRank 5 rk5_R1, sigOfRank 5 rk5_R2, sigOfRank 5 rk5_R3,
      sigOfRank 5 rk5_R4, sigOfRank 5 rk5_R5a, sigOfRank 5 rk5_R5b, sigOfRank 5 rk5_R5c,
      sigOfRank 5 rk5_R5d, sigOfRank 5 rk5_R5e, sigOfRank 5 rk5_R6, sigOfRank 5 rk5_R7a,
      sigOfRank 5 rk5_R7b, sigOfRank 5 rk5_R8, sigOfRank 5 rk5_R9, sigOfRank 5 rk5_R10} : Finset (Signature 5)),
      ∃ x : Set.Iio o, sig z 5 x = r := fun r hr =>
    mem_atlas5_of_mem_canon5 z (by rw [canonicalAtlas5_eq]; exact hr)
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R0) (by simp); exact ⟨x, lift_R0 z hx⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R1) (by simp); exact ⟨x, lift_R1 z hx⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R2) (by simp); exact ⟨x, lift_R2 z hx⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R3) (by simp); exact ⟨x, lift_R3 z hx⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R4) (by simp); exact ⟨x, lift_R4 z hx⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R5a) (by simp)
    exact ⟨x, lift_R5 z 3 1 rk5_R5a rk6_R5a (fun _ => ⟨11, by decide⟩) hx
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R5b) (by simp)
    exact ⟨x, lift_R5 z 5 3 rk5_R5b rk6_R5b
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩) hx
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R5c) (by simp)
    exact ⟨x, lift_R5 z 5 3 rk5_R5c rk6_R5c
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩) hx
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R5d) (by simp)
    exact ⟨x, lift_R5 z 6 4 rk5_R5d rk6_R5d
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩) hx
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R5e) (by simp)
    exact ⟨x, lift_R5 z 6 4 rk5_R5e rk6_R5e
      (fun j => match j with | 0 => ⟨11, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩) hx
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R6) (by simp); exact ⟨x, lift_R6 z hx⟩
  · exact witness_R7a z
  · exact witness_R7b z
  · exact witness_R7c z
  · exact witness_R7d z
  · exact witness_R8a z
  · exact witness_R8b z
  · exact witness_R9 z
  · obtain ⟨x, hx⟩ := hmem5 (sigOfRank 5 rk5_R9) (by simp); exact ⟨x, lift_R9 z hx⟩
  · exact witness_R11 z
  · exact witness_R12 z

end Realization6

/-! ## Section 5. Main Stage-6 Atlas Invariance and `RECOVER` Reduction Theorems -/

section MainTheorems

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- Exact canonical stage-6 atlas identity for any strong mover `z` at any limit rank `o`. -/
theorem atlas_eq_canonical6 (z : Self ho) :
    Atlas z 6 = (canonicalAtlas6 : Set (Signature 6)) :=
  Set.Subset.antisymm (atlas_six_subset z) (canonicalAtlas6_subset z)

/-- Unrelated-mover, cross-rank stage-6 atlas invariance. -/
theorem atlas_six_eq (z : Self ho) (z' : Self ho') :
    Atlas z 6 = Atlas z' 6 := by
  rw [atlas_eq_canonical6 z, atlas_eq_canonical6 z']

/-- Complete atlas equality through stage `n = 6` (`0 ≤ n ≤ 6`). -/
theorem atlas_eq_through_six (z : Self ho) (z' : Self ho') {n : ℕ} (hn : n ≤ 6) :
    Atlas z n = Atlas z' n := by
  by_cases h : n ≤ 5
  · exact atlas_eq_through_five z z' h
  · have : n = 6 := by omega
    subst n
    exact atlas_six_eq z z'

/-- Full `RECOVER` reduces to stage `n ≥ 7` (advancing `recover_iff_from_six`). -/
theorem recover_iff_from_seven (z : Self ho) (z' : Self ho') :
    (∀ (I : Type) [Finite I] (W : Set Code), W.Finite → ∀ P : Pattern I,
      Observes (universeComp ho) z W P → Observes (universeComp ho') z' W P) ↔
    ∀ n, 7 ≤ n → Atlas z n ⊆ Atlas z' n := by
  rw [recover_iff_from_six z z']
  constructor
  · exact fun h n hn => h n (by omega)
  · intro h n hn
    by_cases h6 : n = 6
    · subst h6; exact (atlas_six_eq z z').subset
    · exact h n (by omega)

/-- Any failure of graph-age transfer first appears at stage `k + 1 ≥ 7` (`6 ≤ k`). -/
theorem failure_iff_first_missing_from_six (z : Self ho) (z' : Self ho') :
    ¬ GraphAgeTransfer (actualCore z).act (actualCore z').act ↔
    ∃ (k : ℕ) (x : Set.Iio o), 6 ≤ k ∧
      (∀ m, m ≤ k → Atlas z m ⊆ Atlas z' m) ∧
      (∀ n, k < n → sig z n x ∉ Atlas z' n) := by
  rw [failure_iff_first_missing z z']
  constructor
  · rintro ⟨k, x, hk, hle, hgt⟩
    have hk6 : 6 ≤ k := by
      by_contra! hlt
      have hk5 : k = 5 := by omega
      subst hk5
      exact hgt 6 (by decide) ((atlas_six_eq z z').subset (Set.mem_range_self x))
    exact ⟨k, x, hk6, hle, hgt⟩
  · rintro ⟨k, x, hk, hle, hgt⟩
    exact ⟨k, x, by omega, hle, hgt⟩

/-- Unconditional equality of the two-point `EqBandAtlas` at stage 6 across all strong movers
    `z, z'` at any limit ranks `o, o'` (Row 24 corollary). -/
theorem eqBandAtlas_six_eq (z : Self ho) (z' : Self ho') :
    GeminiRecoverTwoPoints.EqBandAtlas z 6 = GeminiRecoverTwoPoints.EqBandAtlas z' 6 :=
  Set.Subset.antisymm
    (GeminiRecoverTwoPoints.eqBandAtlas_subset_of_atlas z z' (atlas_six_eq z z').subset)
    (GeminiRecoverTwoPoints.eqBandAtlas_subset_of_atlas z' z (atlas_six_eq z' z).subset)

/-- Unconditional equality of the two-point `EqBandAtlas` through stage `n = 6` (`0 ≤ n ≤ 6`). -/
theorem eqBandAtlas_eq_through_six (z : Self ho) (z' : Self ho') {n : ℕ} (hn : n ≤ 6) :
    GeminiRecoverTwoPoints.EqBandAtlas z n = GeminiRecoverTwoPoints.EqBandAtlas z' n :=
  Set.Subset.antisymm
    (GeminiRecoverTwoPoints.eqBandAtlas_subset_of_atlas z z' (atlas_eq_through_six z z' hn).subset)
    (GeminiRecoverTwoPoints.eqBandAtlas_subset_of_atlas z' z (atlas_eq_through_six z' z hn).subset)

/-- Unconditional transfer of every two-point pattern witnessed below `γ 6` (with all
    codes of critical index `≤ 6`), for any two strong movers at any two limit ranks. -/
theorem two_invariant_below_gamma_six (H : Leveled) (z : Self ho) (z' : Self ho')
    {W : Set Code} (hW : W.Finite) {P : Pattern (Fin 2)} {x : Fin 2 → Set.Iio o}
    (hx : Shows (universeComp ho) z W P x)
    (hbound : ∀ i : Fin 2, x i < gamma (universeAlgebra ho) z 6)
    (hidx : ∀ w ∈ W, RealizeQiComparison.index H w ≤ 6) :
    Observes (universeComp ho') z' W P := by
  by_cases hno : (∀ w ∈ W, ¬ P.move w 0 1) ∧ (∀ w ∈ W, ¬ P.move w 1 0)
  · exact (GeminiRecoverTwoPoints.two_invariant_of_no_edge z z' hW P hno.1 hno.2).mp ⟨x, hx⟩
  · by_cases h01 : P.lt 0 1
    · have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
      have hno10 : ∀ w ∈ W, ¬ P.move w 1 0 := fun w hw hm => by
        have heq := (hx.2 w hw 1 0).mpr hm
        have hle : x 1 ≤ (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w) (x 1) :=
          ((universeAlgebra ho).act_strictMono _).le_apply
        rw [heq] at hle
        exact hx01.not_ge hle
      have hedge_ex : ∃ w₀ ∈ W, P.move w₀ 0 1 := by
        by_contra hnot
        push Not at hnot
        exact hno ⟨hnot, hno10⟩
      obtain ⟨w₀, hw₀, hedge⟩ := hedge_ex
      exact GeminiRecoverTwoPoints.two_transfer_of_eqBandAtlas_at H z z'
        (eqBandAtlas_six_eq z z').subset hx h01 hw₀ hedge (hbound 1) hidx
    · by_cases h10 : P.lt 1 0
      · rw [← GeminiRecoverTwoPoints.observes_swap (P := P) (z := z')]
        have hx' : Shows (universeComp ho) z W (GeminiRecoverTwoPoints.swapPattern P)
            (x ∘ GeminiRecoverTwoPoints.swapFin2) :=
          GeminiRecoverTwoPoints.shows_swap.mpr hx
        have hx01 : (x ∘ GeminiRecoverTwoPoints.swapFin2) 0 < (x ∘ GeminiRecoverTwoPoints.swapFin2) 1 :=
          (hx'.1 0 1).mpr h10
        have hno10 : ∀ w ∈ W, ¬ (GeminiRecoverTwoPoints.swapPattern P).move w 1 0 := fun w hw hm => by
          have heq := (hx'.2 w hw 1 0).mpr hm
          have hle : (x ∘ GeminiRecoverTwoPoints.swapFin2) 1 ≤
              (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w)
                ((x ∘ GeminiRecoverTwoPoints.swapFin2) 1) :=
            ((universeAlgebra ho).act_strictMono _).le_apply
          rw [heq] at hle
          exact hx01.not_ge hle
        have hedge_ex : ∃ w₀ ∈ W, (GeminiRecoverTwoPoints.swapPattern P).move w₀ 0 1 := by
          by_contra hnot
          push Not at hnot
          exact hno ⟨hno10, hnot⟩
        obtain ⟨w₀, hw₀, hedge⟩ := hedge_ex
        exact GeminiRecoverTwoPoints.two_transfer_of_eqBandAtlas_at H z z'
          (eqBandAtlas_six_eq z z').subset hx' h10 hw₀ hedge (hbound 0) hidx
      · exact (GeminiRecoverTwoPoints.two_invariant_of_eq z z' W P h01 h10).mp ⟨x, hx⟩

/-- Exact reduction of two-point `RECOVER` to stage 7 and above (advancing
    `GeminiRecoverTwoPoints.two_recover_iff_from_six`). -/
theorem two_recover_iff_from_seven (z : Self ho) (z' : Self ho') :
    (∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z W P → Observes (universeComp ho') z' W P) ↔
    ∀ n, 7 ≤ n → GeminiRecoverTwoPoints.EqBandAtlas z n ⊆ GeminiRecoverTwoPoints.EqBandAtlas z' n := by
  rw [GeminiRecoverTwoPoints.two_recover_iff_from_six z z']
  constructor
  · exact fun h n hn => h n (by omega)
  · intro h n hn
    by_cases h6 : n = 6
    · subst h6; exact (eqBandAtlas_six_eq z z').subset
    · exact h n (by omega)

end MainTheorems

#print axioms canonicalAtlas6_card
#print axioms act_sup_of_strict_sup
#print axioms act_mu_eq_mu_app
#print axioms atlas_eq_canonical6
#print axioms atlas_six_eq
#print axioms atlas_eq_through_six
#print axioms recover_iff_from_seven
#print axioms failure_iff_first_missing_from_six
#print axioms eqBandAtlas_six_eq
#print axioms eqBandAtlas_eq_through_six
#print axioms two_invariant_below_gamma_six
#print axioms two_recover_iff_from_seven

end LogicUnity.CrossRepo.GeminiRecoverAtlasSix
