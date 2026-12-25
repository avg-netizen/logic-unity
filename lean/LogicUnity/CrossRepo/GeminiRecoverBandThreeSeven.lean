import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER: Exact Stage-7 `[γ 3, γ 4)` Threshold Laws and Unconditional `[μ₄, γ 4)` Atlas Rigidity

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER`) at stage `n = 7` (`128` numerals,
ceiling `γ 7`), unconditionally across all limit ranks `o, o'` and all unrelated strong movers
`z : Self ho`, `z' : Self ho'` (no `Leveled` assumption, no `native_decide`):

1. **Pure-Algebra `gamma (num 16) 3 = γ 7`** (`gamma_num16_three`):
   From a kernel-checked 7th Laver table `A_7` (`N = 128`, pure `decide`) and a short algebraic
   argument in `A_8` (`N = 256`, no `A_8` table), we prove `value 256 (16 * k) 16 = 16 * (k + 1)`
   for `1 ≤ k ≤ 7`, hence `gamma (Alg) (num (Alg) z 16) 3 = gamma (Alg) z 7`.
2. **Exact Stage-7 Threshold Laws on `[γ 3, γ 4)`**:
   - `act_num_three_mu4`: `3(μ₄) = mu (num 16)`,
   - `act_num_twelve_mu4`: `12(μ₄) = mu (num 16)`,
   - `act_num_four_lt_gamma_seven_iff`, `act_num_eight_lt_gamma_seven_iff`:
     `4(x) < γ 7 ↔ 8(x) < γ 7 ↔ x < μ₄`,
   - `act_num_three_lt_gamma_seven_iff`, `act_num_twelve_lt_gamma_seven_iff`:
     `3(x) < γ 7 ↔ 12(x) < γ 7 ↔ x < μ₃`,
   - `act_num_nineteen_lt_gamma_seven_iff`, `act_num_twentyeight_lt_gamma_seven_iff`,
     `act_num_thirtyfive_lt_gamma_seven_iff`, `act_num_fortyfour_lt_gamma_seven_iff`,
     `act_num_fiftytwo_lt_gamma_seven_iff`, `act_num_fiftysix_lt_gamma_seven_iff`:
     all six `< γ 7 ↔ x < μ₄`,
   - `act_num_two_lt_gamma_seven_iff`: `2(x) < γ 7 ↔ x < 4(σ)` (with `γ 3 < 4(σ) < μ₄ < μ₃ < γ 4`).
3. **Unconditional Stage-7 `[μ₄, γ 4)` Atlas Rigidity** (`upperBand3Atlas_seven_eq_canonical`,
   `canonicalUpperBand3Atlas7_card`, `upperBand3Atlas_seven_eq`,
   `separating_not_in_mu4_gamma4_stage_seven`):
   On `[μ₄, γ 4)`, `sig z 7 x` takes exactly three mover- and rank-independent canonical values
   (`R8a`, `R8b`, `R9`), so `UpperBand3Atlas z = UpperBand3Atlas z'` and no `x ∈ [μ₄, γ 4)` can
   separate `Atlas z 7` from `Atlas z' 7`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven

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

/-! ## Section 1. Universal Supremum Equivariance and `mu3` / `mu4` / `4(σ)` Ordering -/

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

theorem act_num_three_mu (z : Self ho) :
    (Alg).act (num (Alg) z 3) (mu z) = mu4 z :=
  act_mu_eq_mu_app (num (Alg) z 3) z

noncomputable abbrev mu3 (z : Self ho) : Set.Iio o := mu (num (Alg) z 3)

theorem act_num_two_mu (z : Self ho) :
    (Alg).act (num (Alg) z 2) (mu z) = mu3 z :=
  act_mu_eq_mu_app (num (Alg) z 2) z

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

end SupremumEquivariance

/-! ## Section 2. Kernel-Verified 7th Laver Table `A_7` (`N = 128`) -/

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
  | _ => []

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

theorem a7_eq_value :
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
            have hb_pos : 0 < b + 1 := Nat.succ_pos b
            have hb_lt : b + 1 < 128 := by omega
            have hstep := checkA7Row_spec hrow (Nat.mod_lt b hL)
            have hprev : a7 a (b + 1) = value 128 a (b + 1) := ihb hb_pos (by omega)
            have hmod1 := a7_mod_period (show a ≠ 128 by omega) hL (b := b)
            have hmod2 := a7_mod_period_succ (show a ≠ 128 by omega) hL (b := b)
            rw [hmod2, hstep.1, ← hmod1]
            have hx_gt : a < a7 a (b + 1) := by rw [hmod1]; exact hstep.2.1
            have hx_le : a7 a (b + 1) ≤ 128 := by rw [hmod1]; exact hstep.2.2
            have hrec : a7 (a7 a (b + 1)) (a + 1) = value 128 (a7 a (b + 1)) (a + 1) := by
              have hsub : 128 - (128 - a7 a (b + 1)) = a7 a (b + 1) := by omega
              rw [← hsub]
              exact ih (128 - a7 a (b + 1)) (by omega) (by omega) (a + 1) (by omega) (by omega)
            rw [hrec, hprev, (value_source 128).next ha_pos ha_lt hb_pos hb_lt]
  intro a b ha ha128 hb hb128
  have hsub : 128 - (128 - a) = a := by omega
  rw [← hsub]
  exact hmain (128 - a) (by omega) b hb hb128

private theorem value_128_eq {a b c : ℕ} (ha0 : 0 < a) (ha : a ≤ 128) (hb0 : 0 < b) (hb : b ≤ 128)
    (h : a7 a b = c) : value 128 a b = c := by
  rw [← a7_eq_value a b ha0 ha hb0 hb, h]

section A7Bridge

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "γ" => gamma Alg

/-- If `value 128 a b = 128`, then `(num a)(crit (num b)) ≥ γ 7`. -/
theorem act_ge_gamma_seven_of_a7_eq_top (z : Self ho) {a b : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 128) (hb0 : 0 < b) (hb : b ≤ 128)
    (hval : value 128 a b = 128) :
    γ z 7 ≤ (Alg).act (num (Alg) z a) ((Alg).crit (num (Alg) z b)) := by
  by_contra! hlt
  have hagree := table_mul (Alg) z 128 hlt a b ha0 ha hb0 hb
  rw [hval] at hagree
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z b)) =
      (Alg).crit (num (Alg) z 128) := by
    apply hagree.crit
    left
    rw [(Alg).crit_app]
  rw [(Alg).crit_app] at hcrit
  exact hlt.ne hcrit

/-- If `value 128 a b = c`, then `app (num a) (num b)` and `num c` agree strictly below `γ 7`. -/
theorem act_app_lt_gamma_seven_iff_of_a7 (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 128) (hb0 : 0 < b) (hb : b ≤ 128)
    (hval : value 128 a b = c) (x : Set.Iio o) :
    ((Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x < γ z 7 ↔
      (Alg).act (num (Alg) z c) x < γ z 7) ∧
    ((Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x < γ z 7 →
      (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x = (Alg).act (num (Alg) z c) x) := by
  have hf : ∀ y, (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y < γ z 7 →
      (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y = (Alg).act (num (Alg) z c) y := by
    intro y hy
    have hagree := table_mul (Alg) z 128 hy a b ha0 ha hb0 hb
    rw [hval] at hagree
    exact hagree.act y (Or.inl le_rfl)
  have hg : ∀ y, (Alg).act (num (Alg) z c) y < γ z 7 →
      (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y = (Alg).act (num (Alg) z c) y := by
    intro y hy
    have hagree := table_mul (Alg) z 128 hy a b ha0 ha hb0 hb
    rw [hval] at hagree
    exact hagree.act y (Or.inr le_rfl)
  refine ⟨⟨fun h => by rw [← hf x h]; exact h, fun h => by rw [hg x h]; exact h⟩, hf x⟩

/-- If `value 128 a b = c < 128`, then `(num a)(crit (num b)) = crit (num c)`. -/
theorem act_crit_eq_crit_of_a7 (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 128) (hb0 : 0 < b) (hb : b ≤ 128)
    (hc0 : 0 < c) (hc : c < 128) (hval : value 128 a b = c) :
    (Alg).act (num (Alg) z a) ((Alg).crit (num (Alg) z b)) = (Alg).crit (num (Alg) z c) := by
  have hclt : (Alg).crit (num (Alg) z c) < γ z 7 := ladder (Alg) z 7 c hc0 hc
  have hagree := table_mul (Alg) z 128 hclt a b ha0 ha hb0 hb
  rw [hval] at hagree
  have hcrit := hagree.crit (Or.inr le_rfl)
  rw [(Alg).crit_app] at hcrit
  exact hcrit

/-- Exact critical-point evaluation for `num z m` (`1 ≤ m ≤ 128`): if `m = 2^k * d` with `d` odd,
    or more simply `crit (num m) = γ k` when `m` is an odd multiple of `2^k`. -/
private theorem crit_num_eq_gamma_of_pow_two_mul_odd (z : Self ho) {k m : ℕ} (hk : k ≤ 7)
    (hm0 : 0 < m) (hm : m ≤ 128) (hdiv : 2 ^ k ∣ m) (hndiv : ¬ 2 ^ (k + 1) ∣ m) :
    (Alg).crit (num (Alg) z m) = γ z k := by
  by_cases htop : m = 2 ^ k
  · subst htop; rfl
  · obtain ⟨q, rfl⟩ := hdiv
    have hq_odd : q % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨r, rfl⟩ := h2
      apply hndiv
      exact ⟨r, by ring⟩
    have hq_ge : 3 ≤ q := by
      have : q ≠ 0 := by rintro rfl; simp at hm0
      have : q ≠ 1 := by rintro rfl; simp at htop
      omega
    have hk_lt : k < 7 := by
      by_contra h
      have hk7 : k = 7 := by omega
      subst hk7
      have : 2 ^ 7 * q ≥ 2 ^ 7 * 3 := Nat.mul_le_mul_left _ hq_ge
      omega
    have hlt_pow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    have hq_eq : 2 ^ k * q = 2 ^ (k + 1) * (q / 2) + 2 ^ k := by
      have : q = 2 * (q / 2) + 1 := by omega
      calc 2 ^ k * q = 2 ^ k * (2 * (q / 2) + 1) := by rw [← this]
        _ = 2 ^ (k + 1) * (q / 2) + 2 ^ k := by rw [pow_succ]; ring
    have hlow : (Alg).crit (num (Alg) z (2 ^ k)) < γ z (k + 1) :=
      ladder (Alg) z (k + 1) (2 ^ k) (Nat.two_pow_pos k) hlt_pow
    have heval : evalL (k + 1) (shiftWord (2 ^ k * q - 1)) = 2 ^ k := by
      rw [shiftWord_eval, Nat.sub_add_cancel hm0]
      unfold PositiveResidue
      rw [hq_eq]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [show 2 ^ (k + 1) * (q / 2) + 2 ^ k - 1 = 2 ^ (k + 1) * (q / 2) + (2 ^ k - 1) by omega]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    have hagree := table (Alg) z (k + 1) hlow (shiftWord (2 ^ k * q - 1))
    rw [heval] at hagree
    exact hagree.crit (Or.inr le_rfl)

end A7Bridge
end LaverTableA7


/-! ## Section 3. Pure-Algebra Proof of `gamma (num 16) 3 = γ 7` in `A_8` (`N = 256`) -/

section GammaNum16Three

private theorem value_256_range {a b : ℕ} (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256) :
    0 < value 256 a b ∧ value 256 a b ≤ 256 := by
  have h := evalL_range 8 (.dot (shiftWord (a - 1)) (shiftWord (b - 1)))
  change 0 < value 256 (evalL 8 (shiftWord (a - 1))) (evalL 8 (shiftWord (b - 1))) ∧
    value 256 (evalL 8 (shiftWord (a - 1))) (evalL 8 (shiftWord (b - 1))) ≤ 256 at h
  rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel ha0, Nat.sub_add_cancel hb0] at h
  change 0 < value 256 (PositiveResidue 256 a) (PositiveResidue 256 b) ∧
    value 256 (PositiveResidue 256 a) (PositiveResidue 256 b) ≤ 256 at h
  rw [positiveResidue_identity ha0 ha, positiveResidue_identity hb0 hb] at h
  exact h

private theorem value_256_mod_128 {a b : ℕ} (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256) :
    PositiveResidue 128 (value 256 a b) =
      value 128 (PositiveResidue 128 a) (PositiveResidue 128 b) := by
  have h := evalL_proj 7 (.dot (shiftWord (a - 1)) (shiftWord (b - 1)))
  change PositiveResidue 128 (value 256 (evalL 8 (shiftWord (a - 1))) (evalL 8 (shiftWord (b - 1)))) =
    value 128 (evalL 7 (shiftWord (a - 1))) (evalL 7 (shiftWord (b - 1))) at h
  rw [shiftWord_eval, shiftWord_eval, shiftWord_eval, shiftWord_eval,
    Nat.sub_add_cancel ha0, Nat.sub_add_cancel hb0] at h
  change PositiveResidue 128 (value 256 (PositiveResidue 256 a) (PositiveResidue 256 b)) =
    value 128 (PositiveResidue 128 a) (PositiveResidue 128 b) at h
  rw [positiveResidue_identity ha0 ha, positiveResidue_identity hb0 hb] at h
  exact h

private theorem value_256_shift_top {y k : ℕ} (hy0 : 0 < y) (hy : y ≤ 128) (hk : k ≤ 7)
    (h : value 128 y (2 ^ k) = 128) : value 256 y (2 ^ (k + 1)) = 256 := by
  have hpow7 : 2 ^ k ≤ 128 := Nat.pow_le_pow_right (by decide) hk
  have hpow8 : 2 ^ (k + 1) ≤ 256 := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hk)
  have h7 : evalL 7 (.dot (shiftWord (y - 1)) (dyadic k)) = 2 ^ 7 := by
    change value 128 (evalL 7 (shiftWord (y - 1))) (evalL 7 (dyadic k)) = 128
    rw [shiftWord_eval, dyadic_eval, Nat.sub_add_cancel hy0]
    change value 128 (PositiveResidue 128 y) (PositiveResidue 128 (2 ^ k)) = 128
    rw [positiveResidue_identity hy0 hy, positiveResidue_identity (Nat.two_pow_pos k) hpow7]
    exact h
  have h8 := action_zero_shift h7
  change value 256 (evalL 8 (shiftWord (y - 1))) (evalL 8 (dyadic (k + 1))) = 256 at h8
  rw [shiftWord_eval, dyadic_eval, Nat.sub_add_cancel hy0] at h8
  change value 256 (PositiveResidue 256 y) (PositiveResidue 256 (2 ^ (k + 1))) = 256 at h8
  rw [positiveResidue_identity hy0 (by omega),
    positiveResidue_identity (Nat.two_pow_pos (k + 1)) hpow8] at h8
  exact h8

private theorem value_256_dvd_top {y d m : ℕ} (hy0 : 0 < y) (hy : y ≤ 256)
    (hd0 : 0 < d) (hd : d ≤ 256) (hm0 : 0 < m) (hm : m ≤ 256)
    (htop : value 256 y d = 256) (hdvd : d ∣ m) : value 256 y m = 256 := by
  obtain ⟨p, hp⟩ := firstHit_any_row hy0 hy
  have hpd : p ∣ d := (hit_iff_dvd hy0 hy hp hd0 hd).mp htop
  exact (hit_iff_dvd hy0 hy hp hm0 hm).mpr (dvd_trans hpd hdvd)

private theorem value_256_step_succ {y m : ℕ} (hy0 : 0 < y) (hy : y < 256)
    (hm0 : 0 < m) (hm : m < 256) (htop : value 256 y m = 256) :
    value 256 y (m + 1) = y + 1 := by
  rw [(value_source 256).next hy0 hy hm0 hm, htop, (value_source 256).top (by omega) (by omega)]

private theorem value_256_add_period {y p b : ℕ} (hy0 : 0 < y) (hy : y < 256)
    (hp0 : 0 < p) (hp : p < 256) (htop : value 256 y p = 256)
    (hb0 : 0 < b) (hbp : b + p ≤ 256) :
    value 256 y (b + p) = value 256 y b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero =>
      rw [Nat.add_comm 1 p, value_256_step_succ hy0 hy hp0 hp htop, (value_source 256).first hy0 hy]
    | succ b =>
      have h1 : b + 1 + 1 + p = (b + 1 + p) + 1 := by omega
      rw [h1, (value_source 256).next hy0 hy (by omega) (by omega),
        ih (by omega) (by omega), ← (value_source 256).next hy0 hy (by omega) (by omega)]

private theorem value_256_gt :
    ∀ a b, 0 < a → a < 256 → 0 < b → b ≤ 256 → a < value 256 a b := by
  have hmain : ∀ k, k < 256 → ∀ b, 0 < b → b ≤ 256 → 256 - k < value 256 (256 - k) b ∨ k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb256
      cases k with
      | zero => right; rfl
      | succ k =>
        left
        set a := 256 - (k + 1)
        have ha0 : 0 < a := by omega
        have ha : a < 256 := by omega
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero => rw [(value_source 256).first ha0 ha]; omega
          | succ b =>
            have hprev : a < value 256 a (b + 1) := ihb (by omega) (by omega)
            have hr := value_256_range ha0 (by omega) (by omega : 0 < b + 1) (by omega)
            rw [(value_source 256).next ha0 ha (by omega) (by omega)]
            by_cases htop : value 256 a (b + 1) = 256
            · rw [htop, (value_source 256).top (by omega) (by omega)]; omega
            · have hxlt : value 256 a (b + 1) < 256 := lt_of_le_of_ne hr.2 htop
              have hsub : 256 - (256 - value 256 a (b + 1)) = value 256 a (b + 1) := by omega
              have hnext := ih (256 - value 256 a (b + 1)) (by omega) (by omega) (a + 1) (by omega) (by omega)
              rw [hsub] at hnext
              rcases hnext with hgt | hzero
              · exact lt_trans hprev hgt
              · omega
  intro a b ha0 ha hb0 hb
  have h := hmain (256 - a) (by omega) b hb0 hb
  have hsub : 256 - (256 - a) = a := by omega
  rw [hsub] at h
  rcases h with hlt | hzero
  · exact hlt
  · omega

private theorem value_256_strict_of_lt_top {a b1 b2 : ℕ} (ha0 : 0 < a) (ha : a < 256)
    (hb1 : 0 < b1) (h12 : b1 < b2) (hb2 : b2 ≤ 256)
    (hlt : ∀ j, b1 ≤ j → j < b2 → value 256 a j < 256) :
    value 256 a b1 < value 256 a b2 := by
  induction b2 with
  | zero => omega
  | succ b2 ih =>
    have hstep : value 256 a b2 < value 256 a (b2 + 1) := by
      rw [(value_source 256).next ha0 ha (by omega) (by omega)]
      have hlt' := hlt b2 (by omega) (by omega)
      have hr := value_256_range ha0 (by omega) (by omega : 0 < b2) (by omega)
      exact value_256_gt (value 256 a b2) (a + 1) hr.1 hlt' (by omega) (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h12) with hlt12 | rfl
    · exact lt_trans (ih hlt12 (by omega) (fun j hj1 hj2 => hlt j hj1 (by omega))) hstep
    · exact hstep

private theorem value_128_top_col {a : ℕ} (ha0 : 0 < a) (ha : a ≤ 128) :
    value 128 a 128 = 128 := by
  obtain ⟨p, hp⟩ := firstHit_any_row ha0 ha
  have hdvd : p ∣ 128 := (topColumn_iff_periods_dvd 128).mp (dyadic_top 7) a p ha0 ha hp
  exact (hit_iff_dvd ha0 ha hp (by omega) (by omega)).mpr hdvd

private theorem value_128_gt {a b : ℕ} (ha0 : 0 < a) (ha : a < 128) (hb0 : 0 < b) (hb : b ≤ 128) :
    a < value 128 a b ∧ value 128 a b ≤ 128 := by
  rw [← a7_eq_value a b ha0 (by omega) hb0 hb]
  obtain ⟨hL, _, hrow⟩ := checkA7All_spec ha0 (by omega)
  have hsub : b = (b - 1) + 1 := by omega
  rw [hsub, a7_mod_period (by omega) hL]
  have hs := checkA7Row_spec hrow (Nat.mod_lt (b - 1) hL)
  exact ⟨hs.2.1, hs.2.2⟩

private theorem value_256_upper_half :
    ∀ a b, 0 < a → a < 128 → 0 < b → b ≤ 256 →
      value 256 (128 + a) b = 128 + value 128 a (PositiveResidue 128 b) := by
  have hmain : ∀ k, k < 128 → ∀ b, 0 < b → b ≤ 256 →
      k = 0 ∨ value 256 (128 + (128 - k)) b = 128 + value 128 (128 - k) (PositiveResidue 128 b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb256
      cases k with
      | zero => left; rfl
      | succ k =>
        right
        set a := 128 - (k + 1)
        have ha0 : 0 < a := by omega
        have ha : a < 128 := by omega
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero =>
            rw [(value_source 256).first (by omega) (by omega),
              positiveResidue_identity (by omega) (by omega),
              (value_source 128).first ha0 ha]
            omega
          | succ b =>
            have hprev := ihb (by omega) (by omega)
            rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), hprev]
            set r := PositiveResidue 128 (b + 1)
            have hr0 : 0 < r := positiveResidue_pos 128 (b + 1)
            have hr : r ≤ 128 := positiveResidue_le (by omega) (b + 1)
            by_cases hr128 : r = 128
            · have htop : value 128 a r = 128 := by rw [hr128]; exact value_128_top_col ha0 (by omega)
              have hpr : PositiveResidue 128 (b + 2) = 1 := by
                have hdvd : 128 ∣ b + 1 := (positiveResidue_top_iff (by omega) (by omega)).mp hr128
                obtain ⟨q, hq⟩ := hdvd
                unfold PositiveResidue
                rw [show b + 2 - 1 = 128 * q by omega, Nat.mul_mod_right]
              rw [htop, (value_source 256).top (by omega) (by omega), hpr,
                (value_source 128).first ha0 ha]
              omega
            · have hrlt : r < 128 := lt_of_le_of_ne hr hr128
              have hpr : PositiveResidue 128 (b + 2) = r + 1 := by
                have hmod : (b + 1 - 1) % 128 = r - 1 := by
                  have : r = (b + 1 - 1) % 128 + 1 := rfl
                  omega
                have hlt : (b + 1 - 1) % 128 < 127 := by omega
                unfold PositiveResidue
                rw [show b + 2 - 1 = (b + 1 - 1) + 1 by omega, Nat.add_mod, hmod]
                have h1 : (r - 1 + 1 % 128) % 128 = r := by
                  rw [Nat.mod_eq_of_lt (by omega : 1 < 128), Nat.sub_add_cancel hr0,
                    Nat.mod_eq_of_lt hrlt]
                rw [h1]
              have hv := value_128_gt ha0 ha hr0 hr
              by_cases hv128 : value 128 a r = 128
              · rw [hv128, (value_source 256).top (by omega) (by omega), hpr,
                  (value_source 128).next ha0 ha hr0 hrlt, hv128,
                  (value_source 128).top (by omega) (by omega)]
                omega
              · have hvlt : value 128 a r < 128 := lt_of_le_of_ne hv.2 hv128
                have hrec := ih (128 - value 128 a r) (by omega) (by omega) (128 + a + 1) (by omega) (by omega)
                have hsub : 128 - (128 - value 128 a r) = value 128 a r := by omega
                rw [hsub] at hrec
                rcases hrec with hzero | heq
                · omega
                · have hpr2 : PositiveResidue 128 (128 + a + 1) = a + 1 := by
                    unfold PositiveResidue
                    rw [show 128 + a + 1 - 1 = 128 + a by omega, Nat.add_mod_left,
                      Nat.mod_eq_of_lt ha]
                  rw [heq, hpr2, hpr, (value_source 128).next ha0 ha hr0 hrlt]
  intro a b ha0 ha hb0 hb
  have h := hmain (128 - a) (by omega) b hb0 hb
  have hsub : 128 - (128 - a) = a := by omega
  rw [hsub] at h
  rcases h with hzero | heq
  · omega
  · exact heq

private theorem value_256_half_row {b : ℕ} (hb0 : 0 < b) (hb : b ≤ 128) :
    value 256 128 b = 128 + b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => rw [(value_source 256).first (by omega) (by omega)]
    | succ b =>
      rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega),
        ih (by omega) (by omega), value_256_upper_half (b + 1) 129 (by omega) (by omega) (by omega) (by omega)]
      have hpr : PositiveResidue 128 129 = 1 := by decide
      rw [hpr, (value_source 128).first (by omega) (by omega)]

private theorem value_256_linear_block {a len : ℕ} (ha0 : 0 < a) (hlen : a + len ≤ 256)
    (hstep : ∀ y, a < y → y < a + len → value 256 y (a + 1) = y + 1) :
    ∀ b, 0 < b → b ≤ len → value 256 a b = a + b := by
  intro b hb0 hb
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source 256).first ha0 (by omega)
    | succ b =>
      rw [(value_source 256).next ha0 (by omega) (by omega) (by omega),
        ih (by omega) (by omega), hstep (a + (b + 1)) (by omega) (by omega)]
      omega

private def checkA7TopRange (lo col : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (a7 (lo + k) col == 128) && checkA7TopRange lo col k

private theorem checkA7TopRange_spec {lo col len y : ℕ} (h : checkA7TopRange lo col len = true)
    (hlo : lo ≤ y) (hhi : y < lo + len) : a7 y col = 128 := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkA7TopRange, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show y < lo + k + 1 by omega) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem a7_top_33_47 : checkA7TopRange 33 16 15 = true := by decide
private theorem a7_top_65_127 : checkA7TopRange 65 32 63 = true := by decide
private theorem a7_top_97_111 : checkA7TopRange 97 16 15 = true := by decide
private theorem a7_top_113_127 : checkA7TopRange 113 8 15 = true := by decide

private theorem value_256_32_16 : value 256 32 16 = 48 := by
  have h := value_256_linear_block (a := 32) (len := 16) (by omega) (by omega) (by
    intro y hy1 hy2
    have h7 : value 128 y (2 ^ 4) = 128 :=
      value_128_eq (by omega) (by omega) (by omega) (by omega)
        (checkA7TopRange_spec a7_top_33_47 (by omega) (by omega))
    have h8 : value 256 y 32 = 256 := value_256_shift_top (by omega) (by omega) (by omega) h7
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) h8)
  exact h 16 (by omega) (by omega)

private theorem value_256_64_row {b : ℕ} (hb0 : 0 < b) (hb : b ≤ 64) :
    value 256 64 b = 64 + b := by
  exact value_256_linear_block (a := 64) (len := 64) (by omega) (by omega) (by
    intro y hy1 hy2
    have h7 : value 128 y (2 ^ 5) = 128 :=
      value_128_eq (by omega) (by omega) (by omega) (by omega)
        (checkA7TopRange_spec a7_top_65_127 (by omega) (by omega))
    have h8 : value 256 y 64 = 256 := value_256_shift_top (by omega) (by omega) (by omega) h7
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) h8) b hb0 hb

private theorem value_256_96_16 : value 256 96 16 = 112 := by
  have h := value_256_linear_block (a := 96) (len := 16) (by omega) (by omega) (by
    intro y hy1 hy2
    have h7 : value 128 y (2 ^ 4) = 128 :=
      value_128_eq (by omega) (by omega) (by omega) (by omega)
        (checkA7TopRange_spec a7_top_97_111 (by omega) (by omega))
    have h8 : value 256 y 32 = 256 := value_256_shift_top (by omega) (by omega) (by omega) h7
    have h96 : value 256 y 96 = 256 :=
      value_256_dvd_top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h8 ⟨3, by norm_num⟩
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) h96)
  exact h 16 (by omega) (by omega)

private theorem value_256_113_127_top16 {y : ℕ} (hy1 : 113 ≤ y) (hy2 : y ≤ 127) :
    value 256 y 16 = 256 := by
  have h7 : value 128 y (2 ^ 3) = 128 :=
    value_128_eq (by omega) (by omega) (by omega) (by omega)
      (checkA7TopRange_spec a7_top_113_127 (by omega) (by omega))
  exact value_256_shift_top (by omega) (by omega) (by omega) h7

private theorem value_256_112_16 : value 256 112 16 = 128 := by
  have h := value_256_linear_block (a := 112) (len := 16) (by omega) (by omega) (by
    intro y hy1 hy2
    have h16 := value_256_113_127_top16 (y := y) (by omega) (by omega)
    have h112 : value 256 y 112 = 256 :=
      value_256_dvd_top (y := y) (d := 16) (m := 112) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h16 ⟨7, by norm_num⟩
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) h112)
  exact h 16 (by omega) (by omega)

private theorem value_256_63_top4 : value 256 63 4 = 256 :=
  value_256_shift_top (y := 63) (k := 1) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

private theorem value_256_63_3 : value 256 63 3 = 192 := by
  have h1 : value 256 63 1 = 64 := (value_source 256).first (by omega) (by omega)
  have h2 : value 256 63 2 = 128 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h1,
      value_256_64_row (by omega) (by omega)]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h2,
    value_256_half_row (by omega) (by omega)]

private theorem value_256_62_2 : value 256 62 2 = 192 := by
  have h1 : value 256 62 1 = 63 := (value_source 256).first (by omega) (by omega)
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h1]
  have hmod : ∀ n, value 256 63 (3 + 4 * n) = value 256 63 3 → n < 16 →
      value 256 63 (3 + 4 * (n + 1)) = value 256 63 3 := by
    intro n ih hn
    rw [show 3 + 4 * (n + 1) = (3 + 4 * n) + 4 by omega,
      value_256_add_period (by omega) (by omega) (by omega) (by omega) value_256_63_top4 (by omega) (by omega), ih]
  have h63 : value 256 63 63 = value 256 63 3 := by
    have hloop : ∀ n ≤ 15, value 256 63 (3 + 4 * n) = value 256 63 3 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro hn; exact hmod n (ih (by omega)) (by omega)
    exact hloop 15 (by omega)
  rw [h63, value_256_63_3]

private theorem value_256_62_top4 : value 256 62 4 = 256 := by
  have h3 : value 256 62 3 = 255 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), value_256_62_2,
      value_256_upper_half 64 63 (by omega) (by omega) (by omega) (by omega)]
    rw [positiveResidue_identity (by omega) (by omega),
      value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 64 63 = 127)]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h3,
    value_256_upper_half 127 63 (by omega) (by omega) (by omega) (by omega),
    positiveResidue_identity (by omega) (by omega),
    value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 127 63 = 128)]

private theorem value_256_add_mul_period {y p r k : ℕ} (hy0 : 0 < y) (hy : y < 256)
    (hp0 : 0 < p) (hp : p < 256) (htop : value 256 y p = 256)
    (hr0 : 0 < r) (hrk : r + p * k ≤ 256) :
    value 256 y (r + p * k) = value 256 y r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : r + p * (k + 1) = (r + p * k) + p := by ring
    rw [heq, value_256_add_period hy0 hy hp0 hp htop (by omega) (by omega), ih (by omega)]

private theorem value_256_61_top4 : value 256 61 4 = 256 := by
  have h1 : value 256 61 1 = 62 := (value_source 256).first (by omega) (by omega)
  have h2 : value 256 61 2 = 192 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h1]
    have h62 := value_256_add_mul_period (y := 62) (p := 4) (r := 2) (k := 15)
      (by omega) (by omega) (by omega) (by omega) value_256_62_top4 (by omega) (by omega)
    rw [show (62 : ℕ) = 2 + 4 * 15 by norm_num, h62, value_256_62_2]
  have h3 : value 256 61 3 = 254 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h2,
      value_256_upper_half 64 62 (by omega) (by omega) (by omega) (by omega),
      positiveResidue_identity (by omega) (by omega),
      value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 64 62 = 126)]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h3,
    value_256_upper_half 126 62 (by omega) (by omega) (by omega) (by omega),
    positiveResidue_identity (by omega) (by omega),
    value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 126 62 = 128)]

private theorem value_256_60_top16 : value 256 60 16 = 256 :=
  value_256_shift_top (y := 60) (k := 3) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

private theorem value_256_60_9 : value 256 60 9 = 189 := by
  have h4 : value 256 60 4 = 64 := by
    refine value_256_linear_block (a := 60) (len := 4) (by omega) (by omega) (fun y hy1 hy2 => ?_) 4 (by omega) (by omega)
    have hy4 : value 256 y 4 = 256 := by
      have : y = 61 ∨ y = 62 ∨ y = 63 := by omega
      rcases this with rfl | rfl | rfl
      · exact value_256_61_top4
      · exact value_256_62_top4
      · exact value_256_63_top4
    have hy60 := value_256_dvd_top (y := y) (d := 4) (m := 60) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy4 ⟨15, by norm_num⟩
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) hy60
  have h5 : value 256 60 5 = 125 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h4,
      value_256_64_row (by omega) (by omega)]
  have hstep125 : ∀ y, 125 ≤ y → y ≤ 127 → value 256 y 61 = y + 1 := by
    intro y hy1 hy2
    have h7 : value 128 y (2 ^ 1) = 128 := by
      have : y = 125 ∨ y = 126 ∨ y = 127 := by omega
      rcases this with rfl | rfl | rfl <;> exact value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)
    have h4y : value 256 y 4 = 256 := value_256_shift_top (by omega) (by omega) (by omega) h7
    have h60y := value_256_dvd_top (y := y) (d := 4) (m := 60) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h4y ⟨15, by norm_num⟩
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) h60y
  have h6 : value 256 60 6 = 126 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h5, hstep125 125 (by omega) (by omega)]
  have h7 : value 256 60 7 = 127 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h6, hstep125 126 (by omega) (by omega)]
  have h8 : value 256 60 8 = 128 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h7, hstep125 127 (by omega) (by omega)]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h8,
    value_256_half_row (by omega) (by omega)]

private theorem value_256_eq_256_of_gt_128 {y m : ℕ} (hy0 : 0 < y) (hy : y ≤ 128)
    (hm0 : 0 < m) (hm : m ≤ 128) (h7 : value 128 y m = 128)
    {b : ℕ} (hb0 : 0 < b) (hbm : b < m) (hgt : 128 < value 256 y b)
    (h7lt : ∀ j, b ≤ j → j < m → value 128 y j < 128) :
    value 256 y m = 256 := by
  by_contra hne
  have hr := value_256_range hy0 (by omega) hm0 (by omega)
  have hmod := value_256_mod_128 hy0 (by omega) hm0 (by omega)
  rw [positiveResidue_identity hy0 hy, positiveResidue_identity hm0 hm, h7] at hmod
  have hdvd : 128 ∣ value 256 y m := (positiveResidue_top_iff (by omega) hr.1).mp hmod
  have h128 : value 256 y m = 128 := by omega
  have hno_top : ∀ j, b ≤ j → j < m → value 256 y j < 256 := by
    intro j hj1 hj2
    by_contra! hge
    have hjr := value_256_range hy0 (by omega) (by omega : 0 < j) (by omega)
    have hjtop : value 256 y j = 256 := by omega
    have h7j : value 128 y j = 128 := by
      have hmj := value_256_mod_128 hy0 (by omega) (by omega : 0 < j) (by omega)
      rw [hjtop, positiveResidue_identity (x := y) hy0 hy,
        positiveResidue_identity (x := j) (by omega) (by omega)] at hmj
      have : PositiveResidue 128 256 = 128 := by decide
      rw [this] at hmj
      exact hmj.symm
    have := h7lt j hj1 hj2
    omega
  have hlt := value_256_strict_of_lt_top hy0 (by omega) hb0 hbm (by omega) hno_top
  omega


private def checkA7LtRange (y lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (a7 y (lo + k) < 128) && checkA7LtRange y lo k

private theorem checkA7LtRange_spec {y lo len j : ℕ} (h : checkA7LtRange y lo len = true)
    (hlo : lo ≤ j) (hhi : j < lo + len) : a7 y j < 128 := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkA7LtRange, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < lo + k + 1 by omega) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem a7_56_lt : checkA7LtRange 56 5 11 = true := by decide
private theorem a7_52_lt : checkA7LtRange 52 5 11 = true := by decide

private theorem value_256_56_5 : value 256 56 5 = 189 := by
  have h4 : value 256 56 4 = 60 := by
    refine value_256_linear_block (a := 56) (len := 4) (by omega) (by omega) (fun y hy1 hy2 => ?_) 4 (by omega) (by omega)
    have h7 : value 128 y (2 ^ 2) = 128 := by
      have : y = 57 ∨ y = 58 ∨ y = 59 := by omega
      rcases this with rfl | rfl | rfl <;> exact value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)
    have h8 : value 256 y 8 = 256 := value_256_shift_top (by omega) (by omega) (by omega) h7
    have h56 := value_256_dvd_top (y := y) (d := 8) (m := 56) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h8 ⟨7, by norm_num⟩
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) h56
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h4]
  have hmod := value_256_add_mul_period (y := 60) (p := 16) (r := 9) (k := 3)
    (by omega) (by omega) (by omega) (by omega) value_256_60_top16 (by omega) (by omega)
  rw [show (56 + 1 : ℕ) = 9 + 16 * 3 by norm_num, hmod, value_256_60_9]

private theorem value_256_56_top16 : value 256 56 16 = 256 :=
  value_256_eq_256_of_gt_128 (y := 56) (m := 16) (b := 5) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
    (by omega) (by omega) (by rw [value_256_56_5]; omega)
    (fun j hj1 hj2 => by
      rw [← a7_eq_value 56 j (by omega) (by omega) (by omega) (by omega)]
      exact checkA7LtRange_spec a7_56_lt hj1 hj2)

private theorem value_256_56_8 : value 256 56 8 = 192 := by
  have h6 : value 256 56 6 = 190 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), value_256_56_5,
      value_256_upper_half 61 57 (by omega) (by omega) (by omega) (by omega),
      positiveResidue_identity (by omega) (by omega),
      value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 61 57 = 62)]
  have h7 : value 256 56 7 = 191 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h6,
      value_256_upper_half 62 57 (by omega) (by omega) (by omega) (by omega),
      positiveResidue_identity (by omega) (by omega),
      value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 62 57 = 63)]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h7,
    value_256_upper_half 63 57 (by omega) (by omega) (by omega) (by omega),
    positiveResidue_identity (by omega) (by omega),
    value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 63 57 = 64)]

private theorem value_256_55_3 : value 256 55 3 = 248 := by
  have h1 : value 256 55 1 = 56 := (value_source 256).first (by omega) (by omega)
  have h2 : value 256 55 2 = 192 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h1]
    have hmod := value_256_add_mul_period (y := 56) (p := 16) (r := 8) (k := 3)
      (by omega) (by omega) (by omega) (by omega) value_256_56_top16 (by omega) (by omega)
    rw [show (56 : ℕ) = 8 + 16 * 3 by norm_num, hmod, value_256_56_8]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h2,
    value_256_upper_half 64 56 (by omega) (by omega) (by omega) (by omega),
    positiveResidue_identity (by omega) (by omega),
    value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 64 56 = 120)]

private theorem value_256_55_top4 : value 256 55 4 = 256 := by
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), value_256_55_3,
    value_256_upper_half 120 56 (by omega) (by omega) (by omega) (by omega),
    positiveResidue_identity (by omega) (by omega),
    value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 120 56 = 128)]

private theorem value_256_54_2 : value 256 54 2 = 248 := by
  have h1 : value 256 54 1 = 55 := (value_source 256).first (by omega) (by omega)
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h1]
  have hmod := value_256_add_mul_period (y := 55) (p := 4) (r := 3) (k := 13)
    (by omega) (by omega) (by omega) (by omega) value_256_55_top4 (by omega) (by omega)
  rw [show (55 : ℕ) = 3 + 4 * 13 by norm_num, hmod, value_256_55_3]

private theorem value_256_54_top4 : value 256 54 4 = 256 := by
  have h3 : value 256 54 3 = 255 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), value_256_54_2,
      value_256_upper_half 120 55 (by omega) (by omega) (by omega) (by omega),
      positiveResidue_identity (by omega) (by omega),
      value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 120 55 = 127)]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h3,
    value_256_upper_half 127 55 (by omega) (by omega) (by omega) (by omega),
    positiveResidue_identity (by omega) (by omega),
    value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 127 55 = 128)]

private theorem value_256_53_top4 : value 256 53 4 = 256 := by
  have h1 : value 256 53 1 = 54 := (value_source 256).first (by omega) (by omega)
  have h2 : value 256 53 2 = 248 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h1]
    have hmod := value_256_add_mul_period (y := 54) (p := 4) (r := 2) (k := 13)
      (by omega) (by omega) (by omega) (by omega) value_256_54_top4 (by omega) (by omega)
    rw [show (54 : ℕ) = 2 + 4 * 13 by norm_num, hmod, value_256_54_2]
  have h3 : value 256 53 3 = 254 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h2,
      value_256_upper_half 120 54 (by omega) (by omega) (by omega) (by omega),
      positiveResidue_identity (by omega) (by omega),
      value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 120 54 = 126)]
  rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h3,
    value_256_upper_half 126 54 (by omega) (by omega) (by omega) (by omega),
    positiveResidue_identity (by omega) (by omega),
    value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide : a7 126 54 = 128)]

private theorem value_256_52_top16 : value 256 52 16 = 256 := by
  have h4 : value 256 52 4 = 56 := by
    refine value_256_linear_block (a := 52) (len := 4) (by omega) (by omega) (fun y hy1 hy2 => ?_) 4 (by omega) (by omega)
    have hy4 : value 256 y 4 = 256 := by
      have : y = 53 ∨ y = 54 ∨ y = 55 := by omega
      rcases this with rfl | rfl | rfl
      · exact value_256_53_top4
      · exact value_256_54_top4
      · exact value_256_55_top4
    have hy52 := value_256_dvd_top (y := y) (d := 4) (m := 52) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy4 ⟨13, by norm_num⟩
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) hy52
  have h5 : value 256 52 5 = 189 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), h4]
    have hmod := value_256_add_mul_period (y := 56) (p := 16) (r := 5) (k := 3)
      (by omega) (by omega) (by omega) (by omega) value_256_56_top16 (by omega) (by omega)
    rw [show (52 + 1 : ℕ) = 5 + 16 * 3 by norm_num, hmod, value_256_56_5]
  exact value_256_eq_256_of_gt_128 (y := 52) (m := 16) (b := 5) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
    (by omega) (by omega) (by rw [h5]; omega)
    (fun j hj1 hj2 => by
      rw [← a7_eq_value 52 j (by omega) (by omega) (by omega) (by omega)]
      exact checkA7LtRange_spec a7_52_lt hj1 hj2)

private theorem value_256_48_16 : value 256 48 16 = 64 := by
  have h := value_256_linear_block (a := 48) (len := 16) (by omega) (by omega) (by
    intro y hy1 hy2
    have hy16 : value 256 y 16 = 256 := by
      have : y = 49 ∨ y = 50 ∨ y = 51 ∨ y = 52 ∨ y = 53 ∨ y = 54 ∨ y = 55 ∨ y = 56 ∨
          y = 57 ∨ y = 58 ∨ y = 59 ∨ y = 60 ∨ y = 61 ∨ y = 62 ∨ y = 63 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact value_256_shift_top (y := 49) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 50) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 51) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_52_top16
      · exact value_256_shift_top (y := 53) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 54) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 55) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_56_top16
      · exact value_256_shift_top (y := 57) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 58) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 59) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_60_top16
      · exact value_256_shift_top (y := 61) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 62) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      · exact value_256_shift_top (y := 63) (k := 3) (by omega) (by omega) (by omega) (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
    have hy48 := value_256_dvd_top (y := y) (d := 16) (m := 48) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy16 ⟨3, by norm_num⟩
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) hy48)
  exact h 16 (by omega) (by omega)

private theorem value_256_48_32 : value 256 48 32 = 128 := by
  have h17 : value 256 48 17 = 113 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), value_256_48_16,
      value_256_64_row (by omega) (by omega)]
  have hstep : ∀ k, k ≤ 15 → value 256 48 (17 + k) = 113 + k := by
    intro k
    induction k with
    | zero => intro _; exact h17
    | succ k ih =>
      intro hk
      rw [show 17 + (k + 1) = (17 + k) + 1 by omega,
        (value_source 256).next (by omega) (by omega) (by omega) (by omega), ih (by omega)]
      have h16 := value_256_113_127_top16 (y := 113 + k) (by omega) (by omega)
      have h48 := value_256_dvd_top (y := 113 + k) (d := 16) (m := 48) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h16 ⟨3, by norm_num⟩
      rw [value_256_step_succ (by omega) (by omega) (by omega) (by omega) h48]
      omega
  exact hstep 15 (by omega)

private theorem a7_32_lt : checkA7LtRange 32 17 16 = true := by decide

private theorem value_256_32_gt_128 {b : ℕ} (hb1 : 17 ≤ b) (hb2 : b ≤ 32) :
    128 < value 256 32 b := by
  have h17 : value 256 32 17 = 177 := by
    rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), value_256_32_16]
    have h48_33 : value 256 48 33 = 177 := by
      rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega), value_256_48_32,
        value_256_half_row (by omega) (by omega)]
    exact h48_33
  rcases hb1.eq_or_lt with rfl | hlt
  · rw [h17]; omega
  · have hno_top : ∀ j, 17 ≤ j → j < b → value 256 32 j < 256 := by
      intro j hj1 hj2
      by_contra! hge
      have hjr := value_256_range (by omega : 0 < 32) (by omega) (by omega : 0 < j) (by omega)
      have hjtop : value 256 32 j = 256 := by omega
      have h7j : value 128 32 j = 128 := by
        have hmj := value_256_mod_128 (by omega : 0 < 32) (by omega) (by omega : 0 < j) (by omega)
        rw [hjtop, positiveResidue_identity (x := 32) (by omega) (by omega),
          positiveResidue_identity (x := j) (by omega) (by omega)] at hmj
        have : PositiveResidue 128 256 = 128 := by decide
        rw [this] at hmj
        exact hmj.symm
      have hlt7 := checkA7LtRange_spec a7_32_lt hj1 (by omega)
      rw [a7_eq_value 32 j (by omega) (by omega) (by omega) (by omega)] at hlt7
      omega
    have hinc := value_256_strict_of_lt_top (a := 32) (by omega) (by omega) (by omega) hlt (by omega) hno_top
    omega

private theorem forbidden_band_256 :
    ∀ y, 16 ≤ y → y ≤ 31 → ∀ r, 0 < r → r ≤ 256 →
      ¬ (32 < value 256 y r ∧ value 256 y r ≤ 128) := by
  have hmain : ∀ k, k < 16 → ∀ r, 0 < r → r ≤ 256 →
      ¬ (32 < value 256 (31 - k) r ∧ value 256 (31 - k) r ≤ 128) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk r hr0 hr256
      set y := 31 - k
      induction r with
      | zero => omega
      | succ r ihr =>
        cases r with
        | zero =>
          rw [(value_source 256).first (by omega) (by omega)]
          omega
        | succ r =>
          have hprev := ihr (by omega) (by omega)
          have hpr := value_256_range (by omega : 0 < y) (by omega) (by omega : 0 < r + 1) (by omega)
          have hpgt := value_256_gt y (r + 1) (by omega) (by omega) (by omega) (by omega)
          rw [(value_source 256).next (by omega) (by omega) (by omega) (by omega)]
          set x := value 256 y (r + 1)
          by_cases hx32 : x < 32
          · have hsub : 31 - (31 - x) = x := by omega
            have hrec := ih (31 - x) (by omega) (by omega) (y + 1) (by omega) (by omega)
            rw [hsub] at hrec
            exact hrec
          · by_cases hxeq : x = 32
            · rw [hxeq]
              have hgt := value_256_32_gt_128 (b := y + 1) (by omega) (by omega)
              omega
            · by_cases hxtop : x = 256
              · rw [hxtop, (value_source 256).top (by omega) (by omega)]
                omega
              · have hx128 : 128 < x := by omega
                have hupper := value_256_upper_half (x - 128) (y + 1) (by omega) (by omega) (by omega) (by omega)
                rw [show 128 + (x - 128) = x by omega] at hupper
                rw [hupper]
                have hpos := (value_128_gt (a := x - 128) (b := PositiveResidue 128 (y + 1))
                  (by omega) (by omega) (positiveResidue_pos 128 (y + 1))
                  (positiveResidue_le (by omega) (y + 1))).1
                omega
  intro y hy1 hy2 r hr0 hr256
  have hsub : 31 - (31 - y) = y := by omega
  rw [← hsub]
  exact hmain (31 - y) (by omega) r hr0 hr256

private theorem value_256_16_16 : value 256 16 16 = 32 := by
  have h := value_256_linear_block (a := 16) (len := 16) (by omega) (by omega) (by
    intro y hy1 hy2
    have hy16 : value 256 y 16 = 256 := by
      have hmod := value_256_mod_128 (a := y) (b := 16) (by omega) (by omega) (by omega) (by omega)
      rw [positiveResidue_identity (x := y) (by omega) (by omega),
        positiveResidue_identity (x := 16) (by omega) (by omega)] at hmod
      have h7 : value 128 y 16 = 128 := by
        have hcheck : checkA7TopRange 17 16 15 = true := by decide
        exact value_128_eq (by omega) (by omega) (by omega) (by omega)
          (checkA7TopRange_spec hcheck (by omega) (by omega))
      rw [h7] at hmod
      have hr := value_256_range (by omega : 0 < y) (by omega) (by omega : 0 < 16) (by omega)
      have hdvd : 128 ∣ value 256 y 16 := (positiveResidue_top_iff (by omega) hr.1).mp hmod
      have hforb := forbidden_band_256 y (by omega) (by omega) 16 (by omega) (by omega)
      omega
    exact value_256_step_succ (by omega) (by omega) (by omega) (by omega) hy16)
  exact h 16 (by omega) (by omega)

private theorem value_256_80_16 : value 256 80 16 = 96 := by
  have h80_top64 : value 256 80 64 = 256 :=
    value_256_shift_top (y := 80) (k := 5) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
  have hmod := value_256_add_period (y := 80) (p := 64) (b := 16)
    (by omega) (by omega) (by omega) (by omega) h80_top64 (by omega) (by omega)
  have hld := dyadic_left_distrib 8 (a := 64) (b := 16) (c := 16)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  change value 256 64 (value 256 16 16) = value 256 (value 256 64 16) (value 256 64 16) at hld
  have h64_16 : value 256 64 16 = 80 := value_256_64_row (by omega) (by omega)
  have h64_32 : value 256 64 32 = 96 := value_256_64_row (by omega) (by omega)
  rw [h64_16, value_256_16_16, h64_32] at hld
  rw [← hmod, ← hld]

private theorem value_256_mul16_step {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    value 256 (16 * k) 16 = 16 * (k + 1) := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact value_256_16_16
  · exact value_256_32_16
  · exact value_256_48_16
  · exact value_256_64_row (by omega) (by omega)
  · exact value_256_80_16
  · exact value_256_96_16
  · exact value_256_112_16

section GammaNum16Bridge

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "γ" => gamma Alg

/-- Pure-algebra proof that the 3rd critical point of `num z 16` equals `γ z 7`,
    unconditionally for every strong mover `z : Self ho`. -/
theorem gamma_num16_three (z : Self ho) :
    RealizeAbstractTables.gamma (Alg) (num (Alg) z 16) 3 = γ z 7 := by
  have hhigh : γ z 7 < (Alg).crit (num (Alg) z 256) := by
    have hs : γ z 7 < γ z 8 := strict (Alg) z (by omega : 7 < 8)
    unfold RealizeAbstractTables.gamma at hs
    rw [show (2 ^ 8 : ℕ) = 256 by norm_num] at hs
    exact hs
  have hstep : ∀ k, 1 ≤ k → k ≤ 8 →
      RealizeAbstractRestriction.Agree (Alg) (γ z 7) (num (Alg) (num (Alg) z 16) k) (num (Alg) z (16 * k)) := by
    intro k hk1 hk8
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact .refl _ _
      | succ k =>
        have hkpos : 0 < k + 1 := Nat.succ_pos k
        rw [RealizeAbstractTables.succ (Alg) (num (Alg) z 16) hkpos]
        have h1 := (ih (by omega) (by omega)).app (.refl _ (num (Alg) z 16))
        have h2 := table_mul (Alg) z 256 hhigh (16 * (k + 1)) 16
          (by omega) (by omega) (by omega) (by omega)
        rw [value_256_mul16_step (k := k + 1) (by omega) (by omega)] at h2
        exact h1.trans h2
  have h8 := hstep 8 (by omega) (by omega)
  have hle : (Alg).crit (num (Alg) z (16 * 8)) ≤ γ z 7 := by
    unfold RealizeAbstractTables.gamma
    rw [show (16 * 8 : ℕ) = 2 ^ 7 by norm_num]
  have hcrit := h8.crit (.inr hle)
  unfold RealizeAbstractTables.gamma
  rw [show (2 ^ 3 : ℕ) = 8 by norm_num, show (2 ^ 7 : ℕ) = 16 * 8 by norm_num]
  exact hcrit

end GammaNum16Bridge
end GammaNum16Three


/-! ## Section 4. Exact Stage-7 `[γ 3, γ 4)` Threshold Laws -/

section StageSevenThresholds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "γ" => RealizeAbstractTables.gamma Alg

private theorem crit_num_eq_gamma (z : Self ho) {k m : ℕ} (hk : k ≤ 7)
    (hm0 : 0 < m) (hm : m ≤ 128) (hdiv : 2 ^ k ∣ m) (hndiv : ¬ 2 ^ (k + 1) ∣ m) :
    (Alg).crit (num (Alg) z m) = γ z k :=
  crit_num_eq_gamma_of_pow_two_mul_odd z hk hm0 hm hdiv hndiv

private theorem crit_num16 (z : Self ho) : (Alg).crit (num (Alg) z 16) = γ z 4 :=
  crit_num_eq_gamma z (k := 4) (m := 16) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

private theorem crit_num32 (z : Self ho) : (Alg).crit (num (Alg) z 32) = γ z 5 :=
  crit_num_eq_gamma z (k := 5) (m := 32) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

private theorem crit_num64 (z : Self ho) : (Alg).crit (num (Alg) z 64) = γ z 6 :=
  crit_num_eq_gamma z (k := 6) (m := 64) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

private theorem act_num16_gamma4 (z : Self ho) : (Alg).act (num (Alg) z 16) (γ z 4) = γ z 5 := by
  rw [← crit_num16 z, ← crit_num32 z]
  exact act_crit_eq_crit_of_a7 z (a := 16) (b := 16) (c := 32)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

private theorem act_num16_gamma5 (z : Self ho) : (Alg).act (num (Alg) z 16) (γ z 5) = γ z 6 := by
  rw [← crit_num32 z, ← crit_num64 z]
  exact act_crit_eq_crit_of_a7 z (a := 16) (b := 32) (c := 64)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

private theorem act_num16_lt_gamma7_iff (z : Self ho) (y : Set.Iio o) :
    (Alg).act (num (Alg) z 16) y < γ z 7 ↔ y < mu (num (Alg) z 16) := by
  rw [← gamma_num16_three z]
  exact act_z_lt_gamma_three_iff (num (Alg) z 16) y

private theorem act_num32_lt_gamma7_iff (z : Self ho) (y : Set.Iio o) :
    (Alg).act (num (Alg) z 32) y < γ z 7 ↔ y < mu (num (Alg) z 16) := by
  have h1 := (act_app_lt_gamma_seven_iff_of_a7 z (a := 16) (b := 16) (c := 32)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) y).1
  rw [← h1, ← gamma_num16_three z]
  exact act_num_two_lt_gamma_three_iff (num (Alg) z 16) y

private theorem act_num48_lt_gamma7_iff (z : Self ho) (y : Set.Iio o) :
    (Alg).act (num (Alg) z 48) y < γ z 7 ↔ y < γ z 5 := by
  constructor
  · intro hlt
    by_contra! hge
    have h48 : γ z 7 ≤ (Alg).act (num (Alg) z 48) (γ z 5) := by
      rw [← crit_num32 z]
      exact act_ge_gamma_seven_of_a7_eq_top z (a := 48) (b := 32)
        (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
    exact hlt.not_ge (h48.trans (((Alg).act_strictMono _).monotone hge))
  · intro hy
    have hfix : (Alg).act (num (Alg) z 32) y = y :=
      (Alg).crit_fix (num (Alg) z 32) y (by rw [crit_num32 z]; exact hy)
    have hlt16 : (Alg).act (num (Alg) z 16) y < mu (num (Alg) z 16) := by
      have hk1 : (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) = γ z 5 := by
        rw [crit_num16 z, act_num16_gamma4 z]
      exact act_z_lt_mu (num (Alg) z 16) (show y < (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) by
        rw [hk1]; exact hy)
    have hlt32 : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 16) y) < γ z 7 :=
      (act_num32_lt_gamma7_iff z _).mpr hlt16
    rw [← (Alg).act_app, hfix] at hlt32
    exact (act_app_lt_gamma_seven_iff_of_a7 z (a := 32) (b := 16) (c := 48)
      (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) y).1.mp hlt32

private theorem mu_eq_of_act_agree {g h : Self ho}
    (hk1 : (Alg).act g ((Alg).crit g) = (Alg).act h ((Alg).crit h))
    (hact : ∀ y, y < (Alg).act g ((Alg).crit g) → (Alg).act g y = (Alg).act h y) :
    mu g = mu h := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨y, hy, hlt'⟩ := lt_mu_exists g hlt
    have hyg : y < (Alg).act g ((Alg).crit g) := hy
    rw [hact y hyg] at hlt'
    exact hlt'.not_ge (act_z_le_mu h (show y < (Alg).act h ((Alg).crit h) by rw [← hk1]; exact hyg))
  · by_contra! hlt
    obtain ⟨y, hy, hlt'⟩ := lt_mu_exists h hlt
    have hyg : y < (Alg).act g ((Alg).crit g) := by rw [hk1]; exact hy
    rw [← hact y hyg] at hlt'
    exact hlt'.not_ge (act_z_le_mu g hyg)

private theorem mu_num80_eq_mu_num16 (z : Self ho) :
    mu (num (Alg) z 80) = mu (num (Alg) z 16) := by
  have hc80 : (Alg).crit (num (Alg) z 80) = γ z 4 :=
    crit_num_eq_gamma z (k := 4) (m := 80) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hk1_80 : (Alg).act (num (Alg) z 80) ((Alg).crit (num (Alg) z 80)) = γ z 5 := by
    rw [hc80, ← crit_num16 z, ← crit_num32 z]
    have hcrit96 : (Alg).crit (num (Alg) z 96) = γ z 5 :=
      crit_num_eq_gamma z (k := 5) (m := 96) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [crit_num32 z, ← hcrit96]
    exact act_crit_eq_crit_of_a7 z (a := 80) (b := 16) (c := 96)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
  have hk1_16 : (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) = γ z 5 := by
    rw [crit_num16 z, act_num16_gamma4 z]
  refine mu_eq_of_act_agree (by rw [hk1_80, hk1_16]) (fun y hy => ?_)
  rw [hk1_80] at hy
  have h16lt : (Alg).act (num (Alg) z 16) y < γ z 6 := by
    rw [← act_num16_gamma5 z]
    exact (Alg).act_strictMono (num (Alg) z 16) hy
  have hfix64_y : (Alg).act (num (Alg) z 64) y = y :=
    (Alg).crit_fix (num (Alg) z 64) y (by rw [crit_num64 z]; exact hy.trans (strict (Alg) z (by omega : 5 < 6)))
  have hfix64_16y : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 16) y) = (Alg).act (num (Alg) z 16) y :=
    (Alg).crit_fix (num (Alg) z 64) _ (by rw [crit_num64 z]; exact h16lt)
  have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y = (Alg).act (num (Alg) z 16) y := by
    conv_lhs => rw [← hfix64_y]
    rw [(Alg).act_app, hfix64_16y]
  have hlt7 : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y < γ z 7 := by
    rw [happ]; exact h16lt.trans (strict (Alg) z (by omega : 6 < 7))
  have heq := (act_app_lt_gamma_seven_iff_of_a7 z (a := 64) (b := 16) (c := 80)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) y).2 hlt7
  rw [← heq, happ]

private theorem mu_app_eq_mu_num16_of_a7_80 (z : Self ho) {a : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 128) (h80 : value 128 a 4 = 80) :
    mu ((Alg).app (num (Alg) z a) (num (Alg) z 4)) = mu (num (Alg) z 16) := by
  have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
    crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hc80 : (Alg).crit (num (Alg) z 80) = γ z 4 :=
    crit_num_eq_gamma z (k := 4) (m := 80) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hcapp : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z 4)) = γ z 4 := by
    rw [(Alg).crit_app, ← hc80]
    exact act_crit_eq_crit_of_a7 z ha0 ha (by omega) (by omega) (by omega) (by omega) h80
  have hk1_80 : (Alg).act (num (Alg) z 80) ((Alg).crit (num (Alg) z 80)) = γ z 5 := by
    rw [hc80, ← crit_num16 z]
    have hcrit96 : (Alg).crit (num (Alg) z 96) = γ z 5 :=
      crit_num_eq_gamma z (k := 5) (m := 96) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [← hcrit96]
    exact act_crit_eq_crit_of_a7 z (a := 80) (b := 16) (c := 96)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
  have hact_agree : ∀ y, y < γ z 5 →
      (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z 4)) y = (Alg).act (num (Alg) z 80) y := by
    intro y hy
    have h80lt : (Alg).act (num (Alg) z 80) y < γ z 7 := by
      have h16lt : (Alg).act (num (Alg) z 16) y < γ z 6 := by
        rw [← act_num16_gamma5 z]; exact (Alg).act_strictMono (num (Alg) z 16) hy
      have hfix64_y : (Alg).act (num (Alg) z 64) y = y :=
        (Alg).crit_fix (num (Alg) z 64) y (by rw [crit_num64 z]; exact hy.trans (strict (Alg) z (by omega : 5 < 6)))
      have hfix64_16y : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 16) y) = (Alg).act (num (Alg) z 16) y :=
        (Alg).crit_fix (num (Alg) z 64) _ (by rw [crit_num64 z]; exact h16lt)
      have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y = (Alg).act (num (Alg) z 16) y := by
        conv_lhs => rw [← hfix64_y]
        rw [(Alg).act_app, hfix64_16y]
      have hlt7 : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y < γ z 7 := by
        rw [happ]; exact h16lt.trans (strict (Alg) z (by omega : 6 < 7))
      have heq := (act_app_lt_gamma_seven_iff_of_a7 z (a := 64) (b := 16) (c := 80)
        (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) y).2 hlt7
      rw [← heq]; exact hlt7
    have happlt := (act_app_lt_gamma_seven_iff_of_a7 z ha0 ha (by omega) (by omega) h80 y).1.mpr h80lt
    exact (act_app_lt_gamma_seven_iff_of_a7 z ha0 ha (by omega) (by omega) h80 y).2 happlt
  have hk1_app : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z 4))
      ((Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z 4))) = γ z 5 := by
    rw [hcapp, hact_agree (γ z 4) (strict (Alg) z (by omega : 4 < 5)), ← hc80, hk1_80]
  rw [← mu_num80_eq_mu_num16 z]
  exact mu_eq_of_act_agree (by rw [hk1_app, hk1_80]) (fun y hy => hact_agree y (by rw [hk1_app] at hy; exact hy))

/-- Exact evaluation `3(μ₄) = mu (num 16)`. -/
theorem act_num_three_mu4 (z : Self ho) :
    (Alg).act (num (Alg) z 3) (mu4 z) = mu (num (Alg) z 16) := by
  change (Alg).act (num (Alg) z 3) (mu (num (Alg) z 4)) = mu (num (Alg) z 16)
  rw [act_mu_eq_mu_app]
  exact mu_app_eq_mu_num16_of_a7_80 z (a := 3) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

/-- Exact evaluation `12(μ₄) = mu (num 16)`. -/
theorem act_num_twelve_mu4 (z : Self ho) :
    (Alg).act (num (Alg) z 12) (mu4 z) = mu (num (Alg) z 16) := by
  change (Alg).act (num (Alg) z 12) (mu (num (Alg) z 4)) = mu (num (Alg) z 16)
  rw [act_mu_eq_mu_app]
  exact mu_app_eq_mu_num16_of_a7_80 z (a := 12) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

private theorem k1_num3 (z : Self ho) :
    (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) = γ z 2 := by
  have hc3 : (Alg).crit (num (Alg) z 3) = γ z 0 :=
    crit_num_eq_gamma z (k := 0) (m := 3) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hc1 : (Alg).crit (num (Alg) z 1) = γ z 0 := rfl
  have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
    crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [hc3, ← hc1, ← hc4]
  exact act_crit_eq_crit_of_a7 z (a := 3) (b := 1) (c := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

private theorem act_num3_gamma2 (z : Self ho) :
    (Alg).act (num (Alg) z 3) (γ z 2) = γ z 4 := by
  have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
    crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hc80 : (Alg).crit (num (Alg) z 80) = γ z 4 :=
    crit_num_eq_gamma z (k := 4) (m := 80) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [← hc4, ← hc80]
  exact act_crit_eq_crit_of_a7 z (a := 3) (b := 4) (c := 80)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

theorem mu3_lt_gamma_four (z : Self ho) : mu3 z < γ z 4 := by
  have hk2 : (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3))) = γ z 4 := by
    rw [k1_num3 z, act_num3_gamma2 z]
  have hlt : mu (num (Alg) z 3) < (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3))) :=
    mu_lt_k2 (num (Alg) z 3)
  rw [hk2] at hlt
  exact hlt

private theorem act_num12_lt_gamma6_of_lt_mu3 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 12) x < γ z 6 := by
  obtain ⟨w, hw, hxw⟩ := lt_mu_exists (num (Alg) z 3) hx
  have hw2 : w < γ z 2 := by
    have h : w < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) := hw
    rwa [k1_num3 z] at h
  have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
    crit_num_eq_gamma z (k := 2) (m := 12) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hfix12 : (Alg).act (num (Alg) z 12) w = w :=
    (Alg).crit_fix (num (Alg) z 12) w (by rw [hc12]; exact hw2)
  have h15lt : (Alg).act (num (Alg) z 15) w < γ z 6 := by
    have h15g2 : (Alg).act (num (Alg) z 15) (γ z 2) = γ z 6 := by
      have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
        crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      rw [← hc4, ← crit_num64 z]
      exact act_crit_eq_crit_of_a7 z (a := 15) (b := 4) (c := 64)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
    rw [← h15g2]
    exact (Alg).act_strictMono (num (Alg) z 15) hw2
  have h15lt7 : (Alg).act (num (Alg) z 15) w < γ z 7 :=
    h15lt.trans (strict (Alg) z (by omega : 6 < 7))
  have happlt := (act_app_lt_gamma_seven_iff_of_a7 z (a := 12) (b := 3) (c := 15)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) w).1.mpr h15lt7
  have happeq := (act_app_lt_gamma_seven_iff_of_a7 z (a := 12) (b := 3) (c := 15)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) w).2 happlt
  have h12_3w : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) w) = (Alg).act (num (Alg) z 15) w := by
    rw [← (Alg).act_app, hfix12, happeq]
  exact ((Alg).act_strictMono (num (Alg) z 12) hxw).trans (by rw [h12_3w]; exact h15lt)

private theorem act_num3_lt_gamma6_of_lt_mu3 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 3) x < γ z 6 := by
  obtain ⟨w, hw, hxw⟩ := lt_mu_exists (num (Alg) z 3) hx
  have h3w_lt : (Alg).act (num (Alg) z 3) w < mu3 z := act_z_lt_mu (num (Alg) z 3) hw
  have h12lt : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) w) < γ z 6 :=
    act_num12_lt_gamma6_of_lt_mu3 z h3w_lt
  have h12lt7 : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) w) < γ z 7 :=
    h12lt.trans (strict (Alg) z (by omega : 6 < 7))
  have happlt := (act_app_lt_gamma_seven_iff_of_a7 z (a := 3) (b := 3) (c := 12)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) _).1.mpr h12lt7
  have happeq := (act_app_lt_gamma_seven_iff_of_a7 z (a := 3) (b := 3) (c := 12)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) _).2 happlt
  have h3_3w : (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 3) w) =
      (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) w) := by
    rw [← (Alg).act_app, happeq]
  exact ((Alg).act_strictMono (num (Alg) z 3) hxw).trans (by rw [h3_3w]; exact h12lt)

/-- Exact stage-7 threshold for `num 12`: `12(x) < γ 7 ↔ x < μ₃`. -/
theorem act_num_twelve_lt_gamma_seven_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 12) x < γ z 7 ↔ x < mu3 z := by
  constructor
  · intro hlt
    by_contra! hge
    have h12mu3 : γ z 7 ≤ (Alg).act (num (Alg) z 12) (mu3 z) := by
      change γ z 7 ≤ (Alg).act (num (Alg) z 12) (mu (num (Alg) z 3))
      rw [act_mu_eq_mu_app]
      have hk1 : (Alg).act ((Alg).app (num (Alg) z 12) (num (Alg) z 3))
          ((Alg).crit ((Alg).app (num (Alg) z 12) (num (Alg) z 3))) = γ z 4 := by
        rw [(Alg).crit_app, (Alg).act_app, k1_num3 z]
        have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
          crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        have hc80 : (Alg).crit (num (Alg) z 80) = γ z 4 :=
          crit_num_eq_gamma z (k := 4) (m := 80) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        rw [← hc4, ← hc80]
        exact act_crit_eq_crit_of_a7 z (a := 12) (b := 4) (c := 80)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      have h15g3 : γ z 7 ≤ (Alg).act (num (Alg) z 15) (γ z 3) := by
        have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
          crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        rw [← hc8]
        exact act_ge_gamma_seven_of_a7_eq_top z (a := 15) (b := 8)
          (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      have happg3 : γ z 7 ≤ (Alg).act ((Alg).app (num (Alg) z 12) (num (Alg) z 3)) (γ z 3) := by
        by_contra! hlt'
        exact h15g3.not_gt ((act_app_lt_gamma_seven_iff_of_a7 z (a := 12) (b := 3) (c := 15)
          (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) (γ z 3)).1.mp hlt')
      exact happg3.trans (act_z_le_mu ((Alg).app (num (Alg) z 12) (num (Alg) z 3))
        (show γ z 3 < (Alg).act ((Alg).app (num (Alg) z 12) (num (Alg) z 3))
          ((Alg).crit ((Alg).app (num (Alg) z 12) (num (Alg) z 3))) by
          rw [hk1]; exact strict (Alg) z (by omega : 3 < 4)))
    exact hlt.not_ge (h12mu3.trans (((Alg).act_strictMono _).monotone hge))
  · intro hx
    exact (act_num12_lt_gamma6_of_lt_mu3 z hx).trans (strict (Alg) z (by omega : 6 < 7))

/-- Exact stage-7 threshold for `num 3`: `3(x) < γ 7 ↔ x < μ₃`. -/
theorem act_num_three_lt_gamma_seven_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 3) x < γ z 7 ↔ x < mu3 z := by
  constructor
  · intro hlt
    by_contra! hge
    have h3mu3 : γ z 7 ≤ (Alg).act (num (Alg) z 3) (mu3 z) := by
      change γ z 7 ≤ (Alg).act (num (Alg) z 3) (mu (num (Alg) z 3))
      rw [act_mu_eq_mu_app]
      have hk1 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3))
          ((Alg).crit ((Alg).app (num (Alg) z 3) (num (Alg) z 3))) = γ z 4 := by
        rw [(Alg).crit_app, (Alg).act_app, k1_num3 z, act_num3_gamma2 z]
      have h12mu3 : γ z 7 ≤ (Alg).act (num (Alg) z 12) (mu3 z) := by
        by_contra! hlt'
        exact (lt_irrefl (mu3 z)) ((act_num_twelve_lt_gamma_seven_iff z (mu3 z)).mp hlt')
      have happmu3 : γ z 7 ≤ (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) (mu3 z) := by
        by_contra! hlt'
        exact h12mu3.not_gt ((act_app_lt_gamma_seven_iff_of_a7 z (a := 3) (b := 3) (c := 12)
          (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) (mu3 z)).1.mp hlt')
      exact happmu3.trans (act_z_le_mu ((Alg).app (num (Alg) z 3) (num (Alg) z 3))
        (show mu3 z < (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3))
          ((Alg).crit ((Alg).app (num (Alg) z 3) (num (Alg) z 3))) by
          rw [hk1]; exact mu3_lt_gamma_four z))
    exact hlt.not_ge (h3mu3.trans (((Alg).act_strictMono _).monotone hge))
  · intro hx
    exact (act_num3_lt_gamma6_of_lt_mu3 z hx).trans (strict (Alg) z (by omega : 6 < 7))

/-- Exact stage-7 threshold for `num 8`: `8(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_eight_lt_gamma_seven_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 8) x < γ z 7 ↔ x < mu4 z := by
  constructor
  · intro hlt
    by_contra! hge
    have h8mu4 : γ z 7 ≤ (Alg).act (num (Alg) z 8) (mu4 z) := by
      change γ z 7 ≤ (Alg).act (num (Alg) z 8) (mu (num (Alg) z 4))
      rw [act_mu_eq_mu_app]
      have hk1_4 : (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) = γ z 3 := by
        have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
          crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
          crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        rw [hc4, ← hc8]
        exact act_crit_eq_crit_of_a7 z (a := 4) (b := 4) (c := 8)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      have hk1 : (Alg).act ((Alg).app (num (Alg) z 8) (num (Alg) z 4))
          ((Alg).crit ((Alg).app (num (Alg) z 8) (num (Alg) z 4))) = γ z 4 := by
        rw [(Alg).crit_app, (Alg).act_app, hk1_4]
        have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
          crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        have hc112 : (Alg).crit (num (Alg) z 112) = γ z 4 :=
          crit_num_eq_gamma z (k := 4) (m := 112) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        rw [← hc8, ← hc112]
        exact act_crit_eq_crit_of_a7 z (a := 8) (b := 8) (c := 112)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      have h12mu3 : γ z 7 ≤ (Alg).act (num (Alg) z 12) (mu3 z) := by
        by_contra! hlt'
        exact (lt_irrefl (mu3 z)) ((act_num_twelve_lt_gamma_seven_iff z (mu3 z)).mp hlt')
      have happmu3 : γ z 7 ≤ (Alg).act ((Alg).app (num (Alg) z 8) (num (Alg) z 4)) (mu3 z) := by
        by_contra! hlt'
        exact h12mu3.not_gt ((act_app_lt_gamma_seven_iff_of_a7 z (a := 8) (b := 4) (c := 12)
          (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) (mu3 z)).1.mp hlt')
      exact happmu3.trans (act_z_le_mu ((Alg).app (num (Alg) z 8) (num (Alg) z 4))
        (show mu3 z < (Alg).act ((Alg).app (num (Alg) z 8) (num (Alg) z 4))
          ((Alg).crit ((Alg).app (num (Alg) z 8) (num (Alg) z 4))) by
          rw [hk1]; exact mu3_lt_gamma_four z))
    exact hlt.not_ge (h8mu4.trans (((Alg).act_strictMono _).monotone hge))
  · intro hx
    exact ((act_num_eight_lt_gamma_five_iff z x).mpr hx).trans (strict (Alg) z (by omega : 5 < 7))

/-- Exact stage-7 threshold for `num 4`: `4(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_four_lt_gamma_seven_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 4) x < γ z 7 ↔ x < mu4 z := by
  constructor
  · intro hlt
    by_contra! hge
    have h4mu4 : γ z 7 ≤ (Alg).act (num (Alg) z 4) (mu4 z) := by
      change γ z 7 ≤ (Alg).act (num (Alg) z 4) (mu (num (Alg) z 4))
      rw [act_mu_eq_mu_app]
      have hk1_4 : (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) = γ z 3 := by
        have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
          crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
          crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        rw [hc4, ← hc8]
        exact act_crit_eq_crit_of_a7 z (a := 4) (b := 4) (c := 8)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      have hk1 : (Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4))
          ((Alg).crit ((Alg).app (num (Alg) z 4) (num (Alg) z 4))) = γ z 4 := by
        rw [(Alg).crit_app, (Alg).act_app, hk1_4]
        have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
          crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        have hc112 : (Alg).crit (num (Alg) z 112) = γ z 4 :=
          crit_num_eq_gamma z (k := 4) (m := 112) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
        rw [← hc8, ← hc112]
        exact act_crit_eq_crit_of_a7 z (a := 4) (b := 8) (c := 112)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
      have h8mu4 : γ z 7 ≤ (Alg).act (num (Alg) z 8) (mu4 z) := by
        by_contra! hlt'
        exact (lt_irrefl (mu4 z)) ((act_num_eight_lt_gamma_seven_iff z (mu4 z)).mp hlt')
      have happmu4 : γ z 7 ≤ (Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4)) (mu4 z) := by
        by_contra! hlt'
        exact h8mu4.not_gt ((act_app_lt_gamma_seven_iff_of_a7 z (a := 4) (b := 4) (c := 8)
          (by omega) (by omega) (by omega) (by omega)
          (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) (mu4 z)).1.mp hlt')
      exact happmu4.trans (act_z_le_mu ((Alg).app (num (Alg) z 4) (num (Alg) z 4))
        (show mu4 z < (Alg).act ((Alg).app (num (Alg) z 4) (num (Alg) z 4))
          ((Alg).crit ((Alg).app (num (Alg) z 4) (num (Alg) z 4))) by
          rw [hk1]; exact mu4_lt_gamma_four z))
    exact hlt.not_ge (h4mu4.trans (((Alg).act_strictMono _).monotone hge))
  · intro hx
    exact ((act_num_four_lt_gamma_five_iff z x).mpr hx).trans (strict (Alg) z (by omega : 5 < 7))

private theorem act_mul16_add_lt_gamma7_iff (z : Self ho) {q r : ℕ}
    (hq0 : 0 < q) (hq : 16 * q ≤ 128) (hr0 : 0 < r) (hr : r ≤ 128)
    (hval : value 128 (16 * q) r = 16 * q + r)
    {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z (16 * q + r)) x < γ z 7 ↔
      (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x) < γ z 7 := by
  have hcrit : γ z 4 ≤ (Alg).crit (num (Alg) z (16 * q)) := by
    have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [crit_num_eq_gamma z (k := 4) (m := 16) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 5) (m := 32) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 5)).le
    · rw [crit_num_eq_gamma z (k := 4) (m := 48) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 6) (m := 64) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 6)).le
    · rw [crit_num_eq_gamma z (k := 4) (m := 80) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 5) (m := 96) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 5)).le
    · rw [crit_num_eq_gamma z (k := 4) (m := 112) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 7) (m := 128) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 7)).le
  have hfix : (Alg).act (num (Alg) z (16 * q)) x = x :=
    (Alg).crit_fix (num (Alg) z (16 * q)) x (hx.trans_le hcrit)
  rw [← (Alg).act_app, hfix]
  exact ((act_app_lt_gamma_seven_iff_of_a7 z (a := 16 * q) (b := r) (c := 16 * q + r)
    (by omega) hq hr0 hr hval x).1).symm

/-- Exact stage-7 threshold for `num 19` on `[0, γ 4)`: `19(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_nineteen_lt_gamma_seven_iff (z : Self ho) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z 19) x < γ z 7 ↔ x < mu4 z := by
  rw [act_mul16_add_lt_gamma7_iff z (q := 1) (r := 3) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hx,
    act_num16_lt_gamma7_iff z, ← act_num_three_mu4 z]
  exact ((Alg).act_strictMono (num (Alg) z 3)).lt_iff_lt

/-- Exact stage-7 threshold for `num 28` on `[0, γ 4)`: `28(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_twentyeight_lt_gamma_seven_iff (z : Self ho) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z 28) x < γ z 7 ↔ x < mu4 z := by
  rw [act_mul16_add_lt_gamma7_iff z (q := 1) (r := 12) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hx,
    act_num16_lt_gamma7_iff z, ← act_num_twelve_mu4 z]
  exact ((Alg).act_strictMono (num (Alg) z 12)).lt_iff_lt

/-- Exact stage-7 threshold for `num 35` on `[0, γ 4)`: `35(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_thirtyfive_lt_gamma_seven_iff (z : Self ho) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z 35) x < γ z 7 ↔ x < mu4 z := by
  rw [act_mul16_add_lt_gamma7_iff z (q := 2) (r := 3) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hx,
    act_num32_lt_gamma7_iff z, ← act_num_three_mu4 z]
  exact ((Alg).act_strictMono (num (Alg) z 3)).lt_iff_lt

/-- Exact stage-7 threshold for `num 44` on `[0, γ 4)`: `44(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_fortyfour_lt_gamma_seven_iff (z : Self ho) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z 44) x < γ z 7 ↔ x < mu4 z := by
  rw [act_mul16_add_lt_gamma7_iff z (q := 2) (r := 12) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hx,
    act_num32_lt_gamma7_iff z, ← act_num_twelve_mu4 z]
  exact ((Alg).act_strictMono (num (Alg) z 12)).lt_iff_lt

/-- Exact stage-7 threshold for `num 52` on `[0, γ 4)`: `52(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_fiftytwo_lt_gamma_seven_iff (z : Self ho) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z 52) x < γ z 7 ↔ x < mu4 z := by
  rw [act_mul16_add_lt_gamma7_iff z (q := 3) (r := 4) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hx,
    act_num48_lt_gamma7_iff z, act_num_four_lt_gamma_five_iff z]

/-- Exact stage-7 threshold for `num 56` on `[0, γ 4)`: `56(x) < γ 7 ↔ x < μ₄`. -/
theorem act_num_fiftysix_lt_gamma_seven_iff (z : Self ho) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z 56) x < γ z 7 ↔ x < mu4 z := by
  rw [act_mul16_add_lt_gamma7_iff z (q := 3) (r := 8) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hx,
    act_num48_lt_gamma7_iff z, act_num_eight_lt_gamma_five_iff z]

private theorem k2_eq_gamma_two (z : Self ho) :
    (Alg).act z ((Alg).act z ((Alg).crit z)) = γ z 2 := by
  have hc1 : (Alg).crit (num (Alg) z 1) = γ z 0 := rfl
  have hc2 : (Alg).crit (num (Alg) z 2) = γ z 1 :=
    crit_num_eq_gamma z (k := 1) (m := 2) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
    crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have h1 : (Alg).act z ((Alg).crit z) = γ z 1 := by
    change (Alg).act (num (Alg) z 1) ((Alg).crit (num (Alg) z 1)) = γ z 1
    rw [← hc2]
    exact act_crit_eq_crit_of_a7 z (a := 1) (b := 1) (c := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
  rw [h1]
  change (Alg).act (num (Alg) z 1) (γ z 1) = γ z 2
  rw [← hc2, ← hc4]
  have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
    crit_num_eq_gamma z (k := 2) (m := 12) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [hc4, ← hc12]
  exact act_crit_eq_crit_of_a7 z (a := 1) (b := 2) (c := 12)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))

/-- Ordering `γ 3 < 4(σ) < μ₄`. -/
theorem gamma_three_lt_act_num_four_sigma (z : Self ho) :
    γ z 3 < (Alg).act (num (Alg) z 4) (sigma z) := by
  have h4g2 : (Alg).act (num (Alg) z 4) (γ z 2) = γ z 3 := by
    have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
      crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
      crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [← hc4, ← hc8]
    exact act_crit_eq_crit_of_a7 z (a := 4) (b := 4) (c := 8)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
  rw [← h4g2]
  have hg2_sig : γ z 2 < sigma z := by
    have h : (Alg).act z ((Alg).act z ((Alg).crit z)) < sigma z := k2_lt_sigma z
    rwa [k2_eq_gamma_two z] at h
  exact (Alg).act_strictMono (num (Alg) z 4) hg2_sig

theorem act_num_four_sigma_lt_mu4 (z : Self ho) :
    (Alg).act (num (Alg) z 4) (sigma z) < mu4 z := by
  have hk1_4 : (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) = γ z 3 := by
    have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
      crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
      crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [hc4, ← hc8]
    exact act_crit_eq_crit_of_a7 z (a := 4) (b := 4) (c := 8)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
  exact act_z_lt_mu (num (Alg) z 4) (show sigma z < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) by
    rw [hk1_4]; exact sigma_lt_gamma_three z)

/-- Exact stage-7 threshold for `num 2`: `2(x) < γ 7 ↔ x < 4(σ)`. -/
theorem act_num_two_lt_gamma_seven_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < γ z 7 ↔ x < (Alg).act (num (Alg) z 4) (sigma z) := by
  have hmu_lt_g2 : mu z < γ z 2 := by
    have h : mu z < (Alg).act z ((Alg).act z ((Alg).crit z)) := mu_lt_k2 z
    rwa [k2_eq_gamma_two z] at h
  have h4mu : (Alg).act (num (Alg) z 4) (mu z) = mu z := by
    have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
      crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    exact (Alg).crit_fix (num (Alg) z 4) (mu z) (by rw [hc4]; exact hmu_lt_g2)
  constructor
  · intro hlt
    by_contra! hge
    have h2sig : γ z 5 ≤ (Alg).act (num (Alg) z 2) (sigma z) := by
      by_contra! hlt'
      exact (lt_irrefl (sigma z)) ((act_num_two_lt_gamma_five_iff z (sigma z)).mp hlt')
    have h48sig : γ z 7 ≤ (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z 2) (sigma z)) := by
      by_contra! hlt'
      exact h2sig.not_gt ((act_num48_lt_gamma7_iff z _).mp hlt')
    have h2_4sig : γ z 7 ≤ (Alg).act (num (Alg) z 2) ((Alg).act (num (Alg) z 4) (sigma z)) := by
      rw [← (Alg).act_app]
      by_contra! hlt'
      exact h48sig.not_gt ((act_app_lt_gamma_seven_iff_of_a7 z (a := 2) (b := 4) (c := 48)
        (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) _).1.mp hlt')
    exact hlt.not_ge (h2_4sig.trans (((Alg).act_strictMono _).monotone hge))
  · intro hx
    obtain ⟨_, hcof⟩ := act_sup_of_strict_sup (num (Alg) z 4) z (b := mu z) (s := sigma z)
      (fun u hu => act_z_lt_sigma z hu)
      (fun u hu => lt_sigma_exists z hu)
    obtain ⟨u, hu, hxu⟩ := hcof x hx
    rw [h4mu] at hu
    have hfix4u : (Alg).act (num (Alg) z 4) u = u := by
      have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
        crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      exact (Alg).crit_fix (num (Alg) z 4) u (by rw [hc4]; exact hu.trans hmu_lt_g2)
    have h4zu : (Alg).act ((Alg).app (num (Alg) z 4) z) u = (Alg).act (num (Alg) z 4) ((Alg).act z u) := by
      conv_lhs => rw [← hfix4u]
      rw [(Alg).act_app]
    rw [h4zu] at hxu
    have h2zu : (Alg).act (num (Alg) z 2) ((Alg).act z u) < γ z 5 :=
      (act_num_two_lt_gamma_five_iff z ((Alg).act z u)).mpr (act_z_lt_sigma z hu)
    have h48zu : (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z 2) ((Alg).act z u)) < γ z 7 :=
      (act_num48_lt_gamma7_iff z _).mpr h2zu
    have h2_4zu : (Alg).act (num (Alg) z 2) ((Alg).act (num (Alg) z 4) ((Alg).act z u)) < γ z 7 := by
      rw [← (Alg).act_app]
      exact (act_app_lt_gamma_seven_iff_of_a7 z (a := 2) (b := 4) (c := 48)
        (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) _).1.mpr h48zu
    exact ((Alg).act_strictMono (num (Alg) z 2) hxu).trans h2_4zu

end StageSevenThresholds

/-! ## Section 5. Unconditional Stage-7 `[μ₄, γ 4)` Atlas Rigidity -/

section UpperBandThreeAtlasSeven

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "γ" => RealizeAbstractTables.gamma Alg

private def sigOfRank7 (rk : Letters 7 → Option ℕ) : Signature 7 :=
  (fun a => (rk a).isSome,
   fun a b => match rk a, rk b with
     | some ra, some rb => decide (ra < rb)
     | _, _ => false)

private def rkR8a (a : Letters 7) : Option ℕ :=
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 3 ∨ m = 12 ∨ m = 67 ∨ m = 76 then some 1
  else none

private def rkR8b (a : Letters 7) : Option ℕ :=
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else if m = 12 ∨ m = 76 then some 1
  else if m = 3 ∨ m = 67 then some 2
  else none

private def rkR9 (a : Letters 7) : Option ℕ :=
  let m := a.val + 1
  if m % 16 = 0 then some 0
  else none

/-- The three canonical stage-7 signatures on `[μ₄, γ 4)`: `R8a`, `R8b`, `R9`. -/
def canonicalUpperBand3Atlas7 : Finset (Signature 7) :=
  {sigOfRank7 rkR8a, sigOfRank7 rkR8b, sigOfRank7 rkR9}

theorem canonicalUpperBand3Atlas7_card : canonicalUpperBand3Atlas7.card = 3 := by
  have h1 : sigOfRank7 rkR8a ≠ sigOfRank7 rkR8b := by
    intro h
    have h2 := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨2, by decide⟩
    exact Bool.false_ne_true h2
  have h2 : sigOfRank7 rkR8a ≠ sigOfRank7 rkR9 := by
    intro h
    have h3 := congrFun (congrArg Prod.fst h) ⟨2, by decide⟩
    exact Bool.false_ne_true h3.symm
  have h3 : sigOfRank7 rkR8b ≠ sigOfRank7 rkR9 := by
    intro h
    have h4 := congrFun (congrArg Prod.fst h) ⟨2, by decide⟩
    exact Bool.false_ne_true h4.symm
  simp [canonicalUpperBand3Atlas7, h1, h2, h3]

/-- The stage-7 atlas restricted to the upper third band `[μ₄, γ 4)`. -/
def UpperBand3Atlas (z : Self ho) : Set (Signature 7) :=
  {s | ∃ x : Set.Iio o, mu4 z ≤ x ∧ x < γ z 4 ∧ sig z 7 x = s}

private theorem sig_eq_of_rank7 (z : Self ho) (x : Set.Iio o)
    (rk : Letters 7 → Option ℕ) (vals : ℕ → Set.Iio o) (bound : ℕ)
    (hmono : ∀ r1 r2, r1 < bound → r2 < bound → (vals r1 < vals r2 ↔ r1 < r2))
    (hcap : ∀ r, r < bound → vals r < γ z 7)
    (hspec : ∀ a : Letters 7, match rk a with
      | some r => r < bound ∧ output z 7 a x = vals r
      | none => γ z 7 ≤ output z 7 a x) :
    sig z 7 x = sigOfRank7 rk := by
  refine Prod.ext ?_ ?_
  · funext a
    have ha := hspec a
    cases h : rk a with
    | none =>
      rw [h] at ha
      simp [sig, sigOfRank7, h, not_lt.mpr ha]
    | some r =>
      rw [h] at ha
      simp [sig, sigOfRank7, h, ha.2, hcap r ha.1]
  · funext a b
    have ha := hspec a
    have hb := hspec b
    cases ha' : rk a with
    | none =>
      rw [ha'] at ha
      simp [sig, sigOfRank7, ha', not_lt.mpr ha]
    | some ra =>
      rw [ha'] at ha
      cases hb' : rk b with
      | none =>
        rw [hb'] at hb
        simp [sig, sigOfRank7, ha', hb', not_lt.mpr hb]
      | some rb =>
        rw [hb'] at hb
        simp [sig, sigOfRank7, ha', hb', ha.2, hb.2, hcap ra ha.1, hcap rb hb.1,
          hmono ra rb ha.1 hb.1]

private def checkA7DeadOrKnown : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let m := k + 1
    let ok :=
      (a7 m 8 == 128) ||
      (m % 16 == 0) ||
      (m % 16 == 4 && (m == 4 || a7 (m - 4) 4 == m)) ||
      (m % 16 == 8 && (m == 8 || a7 (m - 8) 8 == m)) ||
      (m == 2) || (m == 3) || (m == 12) || (m == 19) || (m == 28) ||
      (m == 35) || (m == 44) || (m == 67) || (m == 76)
    ok && checkA7DeadOrKnown k

private theorem checkA7DeadOrKnown_ok : checkA7DeadOrKnown 128 = true := by decide

private theorem a7_dead_or_known {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 128) :
    a7 m 8 = 128 ∨ m % 16 = 0 ∨
    (m % 16 = 4 ∧ (m = 4 ∨ a7 (m - 4) 4 = m)) ∨
    (m % 16 = 8 ∧ (m = 8 ∨ a7 (m - 8) 8 = m)) ∨
    m = 2 ∨ m = 3 ∨ m = 12 ∨ m = 19 ∨ m = 28 ∨ m = 35 ∨ m = 44 ∨ m = 67 ∨ m = 76 := by
  have hgen : ∀ n, checkA7DeadOrKnown n = true → ∀ j, 0 < j → j ≤ n →
      a7 j 8 = 128 ∨ j % 16 = 0 ∨
      (j % 16 = 4 ∧ (j = 4 ∨ a7 (j - 4) 4 = j)) ∨
      (j % 16 = 8 ∧ (j = 8 ∨ a7 (j - 8) 8 = j)) ∨
      j = 2 ∨ j = 3 ∨ j = 12 ∨ j = 19 ∨ j = 28 ∨ j = 35 ∨ j = 44 ∨ j = 67 ∨ j = 76 := by
    intro n
    induction n with
    | zero => intro _ j hj0 hj; omega
    | succ n ih =>
      intro h j hj0 hj
      simp only [checkA7DeadOrKnown, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ih h.2 j hj0 (Nat.lt_succ_iff.mp hlt)
      · rcases h.1 with (((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h13)))))))))))
  exact hgen 128 checkA7DeadOrKnown_ok m hm0 hm

private theorem act_mul16_fix (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 128)
    (hdiv : m % 16 = 0) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z m) x = x := by
  have hcases : m = 16 ∨ m = 32 ∨ m = 48 ∨ m = 64 ∨ m = 80 ∨ m = 96 ∨ m = 112 ∨ m = 128 := by omega
  have hcrit : γ z 4 ≤ (Alg).crit (num (Alg) z m) := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [crit_num_eq_gamma z (k := 4) (m := 16) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 5) (m := 32) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 5)).le
    · rw [crit_num_eq_gamma z (k := 4) (m := 48) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 6) (m := 64) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 6)).le
    · rw [crit_num_eq_gamma z (k := 4) (m := 80) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 5) (m := 96) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 5)).le
    · rw [crit_num_eq_gamma z (k := 4) (m := 112) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
    · rw [crit_num_eq_gamma z (k := 7) (m := 128) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)]
      exact (strict (Alg) z (by omega : 4 < 7)).le
  exact (Alg).crit_fix (num (Alg) z m) x (hx.trans_le hcrit)

private theorem act_dead_on_mu4_gamma4 (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 128)
    (hndiv : m % 16 ≠ 0) (hne3 : m ≠ 3) (hne12 : m ≠ 12) (hne67 : m ≠ 67) (hne76 : m ≠ 76)
    {x : Set.Iio o} (hlo : mu4 z ≤ x) (hhi : x < γ z 4) :
    γ z 7 ≤ (Alg).act (num (Alg) z m) x := by
  have hg3x : γ z 3 ≤ x := (gamma_three_lt_mu4 z).le.trans hlo
  rcases a7_dead_or_known hm0 hm with
    hdead | h16 | ⟨h4mod, h4case⟩ | ⟨h8mod, h8case⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have htop : value 128 m 8 = 128 := value_128_eq hm0 hm (by omega) (by omega) hdead
    have hc8 : (Alg).crit (num (Alg) z 8) = γ z 3 :=
      crit_num_eq_gamma z (k := 3) (m := 8) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hge := act_ge_gamma_seven_of_a7_eq_top z hm0 hm (by omega) (by omega) htop
    rw [hc8] at hge
    exact hge.trans (((Alg).act_strictMono _).monotone hg3x)
  · exact absurd h16 hndiv
  · rcases h4case with rfl | h4a7
    · by_contra! hlt
      exact hlo.not_gt ((act_num_four_lt_gamma_seven_iff z x).mp hlt)
    · by_cases hm4 : m = 4
      · subst hm4
        by_contra! hlt
        exact hlo.not_gt ((act_num_four_lt_gamma_seven_iff z x).mp hlt)
      · set q := m / 16
        have hq0 : 0 < q := by omega
        have hmeq : m = 16 * q + 4 := by omega
        have hsub : m - 4 = 16 * q := by omega
        rw [hsub] at h4a7
        have hval := value_128_eq (by omega) (by omega) (by omega) (by omega) h4a7
        rw [hmeq] at hval ⊢
        by_contra! hlt
        have hlt' := (act_mul16_add_lt_gamma7_iff z hq0 (by omega) (by omega) (by omega) hval hhi).mp hlt
        have h4lt : (Alg).act (num (Alg) z 4) x < γ z 7 :=
          (((Alg).act_strictMono _).le_apply).trans_lt hlt'
        exact hlo.not_gt ((act_num_four_lt_gamma_seven_iff z x).mp h4lt)
  · rcases h8case with rfl | h8a7
    · by_contra! hlt
      exact hlo.not_gt ((act_num_eight_lt_gamma_seven_iff z x).mp hlt)
    · by_cases hm8 : m = 8
      · subst hm8
        by_contra! hlt
        exact hlo.not_gt ((act_num_eight_lt_gamma_seven_iff z x).mp hlt)
      · set q := m / 16
        have hq0 : 0 < q := by omega
        have hmeq : m = 16 * q + 8 := by omega
        have hsub : m - 8 = 16 * q := by omega
        rw [hsub] at h8a7
        have hval := value_128_eq (by omega) (by omega) (by omega) (by omega) h8a7
        rw [hmeq] at hval ⊢
        by_contra! hlt
        have hlt' := (act_mul16_add_lt_gamma7_iff z hq0 (by omega) (by omega) (by omega) hval hhi).mp hlt
        have h8lt : (Alg).act (num (Alg) z 8) x < γ z 7 :=
          (((Alg).act_strictMono _).le_apply).trans_lt hlt'
        exact hlo.not_gt ((act_num_eight_lt_gamma_seven_iff z x).mp h8lt)
  · by_contra! hlt
    exact (act_num_four_sigma_lt_mu4 z).not_ge (((act_num_two_lt_gamma_seven_iff z x).mp hlt).le.trans' hlo)
  · exact absurd rfl hne3
  · exact absurd rfl hne12
  · by_contra! hlt
    exact hlo.not_gt ((act_num_nineteen_lt_gamma_seven_iff z hhi).mp hlt)
  · by_contra! hlt
    exact hlo.not_gt ((act_num_twentyeight_lt_gamma_seven_iff z hhi).mp hlt)
  · by_contra! hlt
    exact hlo.not_gt ((act_num_thirtyfive_lt_gamma_seven_iff z hhi).mp hlt)
  · by_contra! hlt
    exact hlo.not_gt ((act_num_fortyfour_lt_gamma_seven_iff z hhi).mp hlt)
  · exact absurd rfl hne67
  · exact absurd rfl hne76

private theorem act_num67_eq_num3 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 67) x = (Alg).act (num (Alg) z 3) x := by
  have hx4 : x < γ z 4 := hx.trans (mu3_lt_gamma_four z)
  have h3lt6 : (Alg).act (num (Alg) z 3) x < γ z 6 := act_num3_lt_gamma6_of_lt_mu3 z hx
  have hfix64_x : (Alg).act (num (Alg) z 64) x = x :=
    (Alg).crit_fix (num (Alg) z 64) x (by rw [crit_num64 z]; exact hx4.trans (strict (Alg) z (by omega : 4 < 6)))
  have hfix64_3x : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 3) x) = (Alg).act (num (Alg) z 3) x :=
    (Alg).crit_fix (num (Alg) z 64) _ (by rw [crit_num64 z]; exact h3lt6)
  have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 3)) x = (Alg).act (num (Alg) z 3) x := by
    conv_lhs => rw [← hfix64_x]
    rw [(Alg).act_app, hfix64_3x]
  have happlt7 : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 3)) x < γ z 7 := by
    rw [happ]; exact h3lt6.trans (strict (Alg) z (by omega : 6 < 7))
  have heq := (act_app_lt_gamma_seven_iff_of_a7 z (a := 64) (b := 3) (c := 67)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) x).2 happlt7
  rw [← heq, happ]

private theorem act_num76_eq_num12 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 76) x = (Alg).act (num (Alg) z 12) x := by
  have hx4 : x < γ z 4 := hx.trans (mu3_lt_gamma_four z)
  have h12lt6 : (Alg).act (num (Alg) z 12) x < γ z 6 := act_num12_lt_gamma6_of_lt_mu3 z hx
  have hfix64_x : (Alg).act (num (Alg) z 64) x = x :=
    (Alg).crit_fix (num (Alg) z 64) x (by rw [crit_num64 z]; exact hx4.trans (strict (Alg) z (by omega : 4 < 6)))
  have hfix64_12x : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 12) x) = (Alg).act (num (Alg) z 12) x :=
    (Alg).crit_fix (num (Alg) z 64) _ (by rw [crit_num64 z]; exact h12lt6)
  have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 12)) x = (Alg).act (num (Alg) z 12) x := by
    conv_lhs => rw [← hfix64_x]
    rw [(Alg).act_app, hfix64_12x]
  have happlt7 : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 12)) x < γ z 7 := by
    rw [happ]; exact h12lt6.trans (strict (Alg) z (by omega : 6 < 7))
  have heq := (act_app_lt_gamma_seven_iff_of_a7 z (a := 64) (b := 12) (c := 76)
    (by omega) (by omega) (by omega) (by omega)
    (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) x).2 happlt7
  rw [← heq, happ]

private theorem sig_eq_R8a (z : Self ho) {x : Set.Iio o}
    (hlo : mu4 z ≤ x) (hhi : x < mu3 z) (hmem : ∃ u : Set.Iio o, (Alg).act (num (Alg) z 3) u = x) :
    sig z 7 x = sigOfRank7 rkR8a := by
  have hx4 : x < γ z 4 := hhi.trans (mu3_lt_gamma_four z)
  have h12lt7 : (Alg).act (num (Alg) z 12) x < γ z 7 := (act_num_twelve_lt_gamma_seven_iff z x).mpr hhi
  have h33_eq_12 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x = (Alg).act (num (Alg) z 12) x :=
    (act_app_lt_gamma_seven_iff_of_a7 z (a := 3) (b := 3) (c := 12)
      (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) x).2
      ((act_app_lt_gamma_seven_iff_of_a7 z (a := 3) (b := 3) (c := 12)
        (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) x).1.mpr h12lt7)
  have h12_eq_3 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x := by
    rw [← h33_eq_12]
    exact (self_app_eq_iff_mem_range (num (Alg) z 3) x).mpr hmem
  have hx_lt_3 : x < (Alg).act (num (Alg) z 3) x := by
    have hg2x : γ z 2 ≤ x :=
      (strict (Alg) z (by omega : 2 < 3)).le.trans ((gamma_three_lt_mu4 z).le.trans hlo)
    exact hx4.trans_le (by rw [← act_num3_gamma2 z]; exact ((Alg).act_strictMono _).monotone hg2x)
  let vals : ℕ → Set.Iio o := fun r => if r = 0 then x else (Alg).act (num (Alg) z 3) x
  refine sig_eq_of_rank7 z x rkR8a vals 2 ?_ ?_ ?_
  · intro r1 r2 h1 h2
    have : (r1 = 0 ∨ r1 = 1) ∧ (r2 = 0 ∨ r2 = 1) := by omega
    rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [vals, hx_lt_3, hx_lt_3.not_gt]
  · intro r hr
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact hx4.trans (strict (Alg) z (by omega : 4 < 7))
    · exact (act_num_three_lt_gamma_seven_iff z x).mpr hhi
  · intro a
    change match rkR8a a with
      | some r => r < 2 ∧ (Alg).act (num (Alg) z (a.val + 1)) x = vals r
      | none => γ z 7 ≤ (Alg).act (num (Alg) z (a.val + 1)) x
    unfold rkR8a
    by_cases h16 : (a.val + 1) % 16 = 0
    · simp only [h16, ↓reduceIte]
      exact ⟨by omega, act_mul16_fix z (by omega) (by omega) h16 hx4⟩
    · simp only [h16, ↓reduceIte]
      by_cases hlive : a.val + 1 = 3 ∨ a.val + 1 = 12 ∨ a.val + 1 = 67 ∨ a.val + 1 = 76
      · simp only [hlive, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        rcases hlive with h3 | h12 | h67 | h76
        · rw [h3]; rfl
        · rw [h12]; exact h12_eq_3
        · rw [h67]; exact act_num67_eq_num3 z hhi
        · rw [h76, act_num76_eq_num12 z hhi, h12_eq_3]; rfl
      · simp only [hlive, ↓reduceIte]
        push Not at hlive
        exact act_dead_on_mu4_gamma4 z (by omega) (by omega) h16 hlive.1 hlive.2.1 hlive.2.2.1 hlive.2.2.2 hlo hx4

private theorem sig_eq_R8b (z : Self ho) {x : Set.Iio o}
    (hlo : mu4 z ≤ x) (hhi : x < mu3 z) (hnmem : ¬ ∃ u : Set.Iio o, (Alg).act (num (Alg) z 3) u = x) :
    sig z 7 x = sigOfRank7 rkR8b := by
  have hx4 : x < γ z 4 := hhi.trans (mu3_lt_gamma_four z)
  have h12lt7 : (Alg).act (num (Alg) z 12) x < γ z 7 := (act_num_twelve_lt_gamma_seven_iff z x).mpr hhi
  have h33_eq_12 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x = (Alg).act (num (Alg) z 12) x :=
    (act_app_lt_gamma_seven_iff_of_a7 z (a := 3) (b := 3) (c := 12)
      (by omega) (by omega) (by omega) (by omega)
      (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) x).2
      ((act_app_lt_gamma_seven_iff_of_a7 z (a := 3) (b := 3) (c := 12)
        (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) x).1.mpr h12lt7)
  have h12_lt_3 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x := by
    rw [← h33_eq_12]
    exact (self_app_lt_iff_not_mem_range (num (Alg) z 3) x).mpr hnmem
  have hx_lt_12 : x < (Alg).act (num (Alg) z 12) x := by
    have h12g2 : (Alg).act (num (Alg) z 12) (γ z 2) = γ z 4 := by
      have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
        crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      have hc80 : (Alg).crit (num (Alg) z 80) = γ z 4 :=
        crit_num_eq_gamma z (k := 4) (m := 80) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      rw [← hc4, ← hc80]
      exact act_crit_eq_crit_of_a7 z (a := 12) (b := 4) (c := 80)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide))
    have hg2x : γ z 2 ≤ x :=
      (strict (Alg) z (by omega : 2 < 3)).le.trans ((gamma_three_lt_mu4 z).le.trans hlo)
    exact hx4.trans_le (by rw [← h12g2]; exact ((Alg).act_strictMono _).monotone hg2x)
  let vals : ℕ → Set.Iio o := fun r =>
    if r = 0 then x else if r = 1 then (Alg).act (num (Alg) z 12) x else (Alg).act (num (Alg) z 3) x
  refine sig_eq_of_rank7 z x rkR8b vals 3 ?_ ?_ ?_
  · intro r1 r2 h1 h2
    have : (r1 = 0 ∨ r1 = 1 ∨ r1 = 2) ∧ (r2 = 0 ∨ r2 = 1 ∨ r2 = 2) := by omega
    rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
      simp [vals, hx_lt_12, h12_lt_3, hx_lt_12.trans h12_lt_3, hx_lt_12.not_gt, h12_lt_3.not_gt,
        (hx_lt_12.trans h12_lt_3).not_gt]
  · intro r hr
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hx4.trans (strict (Alg) z (by omega : 4 < 7))
    · exact h12lt7
    · exact (act_num_three_lt_gamma_seven_iff z x).mpr hhi
  · intro a
    change match rkR8b a with
      | some r => r < 3 ∧ (Alg).act (num (Alg) z (a.val + 1)) x = vals r
      | none => γ z 7 ≤ (Alg).act (num (Alg) z (a.val + 1)) x
    unfold rkR8b
    by_cases h16 : (a.val + 1) % 16 = 0
    · simp only [h16, ↓reduceIte]
      exact ⟨by omega, act_mul16_fix z (by omega) (by omega) h16 hx4⟩
    · simp only [h16, ↓reduceIte]
      by_cases h12 : a.val + 1 = 12 ∨ a.val + 1 = 76
      · simp only [h12, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        rcases h12 with h12' | h76'
        · rw [h12']; rfl
        · rw [h76']; exact act_num76_eq_num12 z hhi
      · simp only [h12, ↓reduceIte]
        by_cases h3 : a.val + 1 = 3 ∨ a.val + 1 = 67
        · simp only [h3, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          rcases h3 with h3' | h67'
          · rw [h3']; rfl
          · rw [h67']; exact act_num67_eq_num3 z hhi
        · simp only [h3, ↓reduceIte]
          push Not at h12 h3
          exact act_dead_on_mu4_gamma4 z (by omega) (by omega) h16 h3.1 h12.1 h3.2 h12.2 hlo hx4

private theorem sig_eq_R9 (z : Self ho) {x : Set.Iio o} (hlo : mu3 z ≤ x) (hhi : x < γ z 4) :
    sig z 7 x = sigOfRank7 rkR9 := by
  have hmu4x : mu4 z ≤ x := (mu4_lt_mu3 z).le.trans hlo
  let vals : ℕ → Set.Iio o := fun _ => x
  refine sig_eq_of_rank7 z x rkR9 vals 1 ?_ ?_ ?_
  · intro r1 r2 h1 h2
    have : r1 = 0 ∧ r2 = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; simp [vals]
  · intro r hr
    exact hhi.trans (strict (Alg) z (by omega : 4 < 7))
  · intro a
    change match rkR9 a with
      | some r => r < 1 ∧ (Alg).act (num (Alg) z (a.val + 1)) x = vals r
      | none => γ z 7 ≤ (Alg).act (num (Alg) z (a.val + 1)) x
    unfold rkR9
    by_cases h16 : (a.val + 1) % 16 = 0
    · simp only [h16, ↓reduceIte]
      exact ⟨by omega, act_mul16_fix z (by omega) (by omega) h16 hhi⟩
    · simp only [h16, ↓reduceIte]
      by_cases h3 : a.val + 1 = 3
      · rw [h3]; by_contra! hlt; exact hlo.not_gt ((act_num_three_lt_gamma_seven_iff z x).mp hlt)
      · by_cases h12 : a.val + 1 = 12
        · rw [h12]; by_contra! hlt; exact hlo.not_gt ((act_num_twelve_lt_gamma_seven_iff z x).mp hlt)
        · by_cases h67 : a.val + 1 = 67
          · rw [h67]; by_contra! hlt
            have hlt' := (act_mul16_add_lt_gamma7_iff z (q := 4) (r := 3) (by omega) (by omega) (by omega) (by omega)
              (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hhi).mp hlt
            have h3lt : (Alg).act (num (Alg) z 3) x < γ z 7 := (((Alg).act_strictMono _).le_apply).trans_lt hlt'
            exact hlo.not_gt ((act_num_three_lt_gamma_seven_iff z x).mp h3lt)
          · by_cases h76 : a.val + 1 = 76
            · rw [h76]; by_contra! hlt
              have hlt' := (act_mul16_add_lt_gamma7_iff z (q := 4) (r := 12) (by omega) (by omega) (by omega) (by omega)
                (value_128_eq (by omega) (by omega) (by omega) (by omega) (by decide)) hhi).mp hlt
              have h12lt : (Alg).act (num (Alg) z 12) x < γ z 7 := (((Alg).act_strictMono _).le_apply).trans_lt hlt'
              exact hlo.not_gt ((act_num_twelve_lt_gamma_seven_iff z x).mp h12lt)
            · exact act_dead_on_mu4_gamma4 z (by omega) (by omega) h16 h3 h12 h67 h76 hmu4x hhi

private theorem witness_R8b (z : Self ho) :
    ∃ x : Set.Iio o, mu4 z ≤ x ∧ x < mu3 z ∧ ¬ ∃ u : Set.Iio o, (Alg).act (num (Alg) z 3) u = x := by
  have hc3 : (Alg).crit (num (Alg) z 3) = γ z 0 :=
    crit_num_eq_gamma z (k := 0) (m := 3) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
    crit_num_eq_gamma z (k := 2) (m := 4) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  have hmu_lt_g2 : mu z < γ z 2 := by
    have h : mu z < (Alg).act z ((Alg).act z ((Alg).crit z)) := mu_lt_k2 z
    rwa [k2_eq_gamma_two z] at h
  have hsum_lt_g2 : (mu z).val + (γ z 0).val < (γ z 2).val := by
    have h := add_lt_crit (num (Alg) z 4)
      (by rw [hc4]; exact hmu_lt_g2) (by rw [hc4]; exact strict (Alg) z (by omega : 0 < 2))
    rw [hc4] at h
    exact h
  let w : Set.Iio o := ⟨(mu z).val + (γ z 0).val, hsum_lt_g2.trans (γ z 2).prop⟩
  have hw_lt_g2 : w < γ z 2 := hsum_lt_g2
  have h3w_lt_mu3 : (Alg).act (num (Alg) z 3) w < mu3 z :=
    act_z_lt_mu (num (Alg) z 3)
      (show w < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) by
        rw [k1_num3 z]; exact hw_lt_g2)
  have h3w_eq : ((Alg).act (num (Alg) z 3) w).val = (mu4 z).val + (γ z 2).val := by
    have hadd := act_add (num (Alg) z 3) (mu z) (γ z 0) (hsum_lt_g2.trans (γ z 2).prop)
    have h3g0 : (Alg).act (num (Alg) z 3) (γ z 0) = γ z 2 := by
      rw [← hc3]; exact k1_num3 z
    rw [act_num_three_mu z, h3g0] at hadd
    exact hadd
  have hx_lt_o : (mu4 z).val + (γ z 0).val < o := by
    have hlt : (mu4 z).val + (γ z 0).val < (mu4 z).val + (γ z 2).val :=
      (add_lt_add_iff_left (mu4 z).val).2 (strict (Alg) z (by omega : 0 < 2))
    rw [← h3w_eq] at hlt
    exact hlt.trans ((Alg).act (num (Alg) z 3) w).prop
  let x : Set.Iio o := ⟨(mu4 z).val + (γ z 0).val, hx_lt_o⟩
  refine ⟨x, ?_, ?_, ?_⟩
  · change (mu4 z).val ≤ (mu4 z).val + (γ z 0).val
    exact le_self_add
  · have hlt : x < (Alg).act (num (Alg) z 3) w := by
      change (mu4 z).val + (γ z 0).val < ((Alg).act (num (Alg) z 3) w).val
      rw [h3w_eq]
      exact (add_lt_add_iff_left (mu4 z).val).2 (strict (Alg) z (by omega : 0 < 2))
    exact hlt.trans h3w_lt_mu3
  · rintro ⟨u, hu⟩
    have hmu_lt_u : mu z < u := by
      have hgt : (Alg).act (num (Alg) z 3) (mu z) < (Alg).act (num (Alg) z 3) u := by
        rw [act_num_three_mu z, hu]
        change (mu4 z).val < (mu4 z).val + (γ z 0).val
        have hpos : (0 : Ordinal.{u}) < (γ z 0).val := Strong.positive z.prop
        simpa using (add_lt_add_iff_left (mu4 z).val).2 hpos
      exact ((Alg).act_strictMono (num (Alg) z 3)).lt_iff_lt.mp hgt
    let δval : Ordinal.{u} := u.val - (mu z).val
    have hδ : (mu z).val + δval = u.val := Ordinal.add_sub_cancel_of_le hmu_lt_u.le
    have hδ_lt_o : δval < o := (le_add_self : δval ≤ (mu z).val + δval).trans_lt (hδ.symm ▸ u.prop)
    let δ : Set.Iio o := ⟨δval, hδ_lt_o⟩
    have hadd := act_add (num (Alg) z 3) (mu z) δ (hδ.symm ▸ u.prop)
    have hu_eq : (⟨(mu z).val + δ.val, hδ.symm ▸ u.prop⟩ : Set.Iio o) = u := Subtype.ext hδ
    rw [hu_eq, hu, act_num_three_mu z] at hadd
    have h3δ : ((Alg).act (num (Alg) z 3) δ).val = (γ z 0).val :=
      le_antisymm ((add_le_add_iff_left (mu4 z).val).1 hadd.symm.le)
        ((add_le_add_iff_left (mu4 z).val).1 hadd.symm.ge)
    rcases lt_or_ge δ (γ z 0) with hlt | hge
    · have hfix : (Alg).act (num (Alg) z 3) δ = δ :=
        (Alg).crit_fix (num (Alg) z 3) δ (by rw [hc3]; exact hlt)
      rw [hfix] at h3δ
      exact hlt.ne (Subtype.ext h3δ)
    · have h3g0 : (Alg).act (num (Alg) z 3) (γ z 0) = γ z 2 := by
        rw [← hc3]; exact k1_num3 z
      have hge2 : γ z 2 ≤ (Alg).act (num (Alg) z 3) δ := by
        rw [← h3g0]; exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
      have hlt2 : (γ z 0).val < (γ z 2).val := strict (Alg) z (by omega : 0 < 2)
      exact (hlt2.trans_le hge2).ne h3δ.symm

/-- **Unconditional stage-7 `[μ₄, γ 4)` atlas rigidity**:
    for every limit rank `o` and every strong mover `z : Self ho`, the stage-7 atlas
    restricted to `[μ₄, γ 4)` equals the 3-element canonical set `{R8a, R8b, R9}`. -/
theorem upperBand3Atlas_seven_eq_canonical (z : Self ho) :
    UpperBand3Atlas z = (canonicalUpperBand3Atlas7 : Set (Signature 7)) := by
  ext s
  simp only [UpperBand3Atlas, Set.mem_setOf_eq, canonicalUpperBand3Atlas7,
    Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    rcases lt_or_ge x (mu3 z) with hlt | hge
    · by_cases hmem : ∃ u : Set.Iio o, (Alg).act (num (Alg) z 3) u = x
      · exact Or.inl (sig_eq_R8a z hlo hlt hmem)
      · exact Or.inr (Or.inl (sig_eq_R8b z hlo hlt hmem))
    · exact Or.inr (Or.inr (sig_eq_R9 z hge hhi))
  · rintro (rfl | rfl | rfl)
    · exact ⟨mu4 z, le_rfl, mu4_lt_gamma_four z,
        sig_eq_R8a z le_rfl (mu4_lt_mu3 z) ⟨mu z, act_num_three_mu z⟩⟩
    · obtain ⟨x, hlo, hlt, hnmem⟩ := witness_R8b z
      exact ⟨x, hlo, hlt.trans (mu3_lt_gamma_four z), sig_eq_R8b z hlo hlt hnmem⟩
    · exact ⟨mu3 z, (mu4_lt_mu3 z).le, mu3_lt_gamma_four z,
        sig_eq_R9 z le_rfl (mu3_lt_gamma_four z)⟩

/-- Unconditional mover- and rank-independence of `UpperBand3Atlas` at stage 7. -/
theorem upperBand3Atlas_seven_eq (z : Self ho) (z' : Self ho') :
    UpperBand3Atlas z = UpperBand3Atlas z' := by
  rw [upperBand3Atlas_seven_eq_canonical z, upperBand3Atlas_seven_eq_canonical z']

/-- No source point `x ∈ [μ₄, γ 4)` can separate `Atlas z 7` from `Atlas z' 7`. -/
theorem separating_not_in_mu4_gamma4_stage_seven (z : Self ho) (z' : Self ho')
    {x : Set.Iio o} (hlo : mu4 z ≤ x) (hhi : x < γ z 4) :
    sig z 7 x ∈ Atlas z' 7 := by
  have hmem : sig z 7 x ∈ UpperBand3Atlas z' := by
    rw [← upperBand3Atlas_seven_eq z z']
    exact ⟨x, hlo, hhi, rfl⟩
  obtain ⟨y, _, _, hy⟩ := hmem
  exact ⟨y, hy⟩

end UpperBandThreeAtlasSeven

end LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven

#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.gamma_num16_three
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_three_mu4
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_twelve_mu4
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_four_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_eight_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_three_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_twelve_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_nineteen_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_twentyeight_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_thirtyfive_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_fortyfour_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_fiftytwo_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_fiftysix_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_two_lt_gamma_seven_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.canonicalUpperBand3Atlas7_card
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.upperBand3Atlas_seven_eq_canonical
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.upperBand3Atlas_seven_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.separating_not_in_mu4_gamma4_stage_seven
