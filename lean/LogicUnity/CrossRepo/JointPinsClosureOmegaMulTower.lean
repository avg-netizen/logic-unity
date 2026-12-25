import LogicUnity.CrossRepo.JointPinsClosureTransfiniteEngine
import LogicUnity.CrossRepo.JointPinsClosureWallLimit

/-!
# Uniform `ε₀ · ω^(ω · (m + 1) + k)` Double Wall Tower for CLOSURE on E

Proves unconditionally in ZFC the complete `(m, k)` double wall tower for all `m, k : ℕ`:

- `LOmMK m k = ε₀ · ω^(ω · (m + 1) + k)` and `LOmM m = ε₀ · ω^(ω · (m + 1))`;
- `WOmMK m k = LOmMK m k + (ε₀ · ω + ω · (m + 1)) + 1 + k`;
- Uniform `PumpTower m k a` structure using ONLY `E 1` and `Reach` (`E 0`), eliminating higher-arity
  row boilerplate across all limit tiers;
- `ClosedUnderD (LOmMK m k)`, `Reach (LOmMK m k) (WOmMK m k)`, `Wall (WOmMK m k)`, full periodicity
  `Wall (DOmMK m k * n + r) ↔ Wall r`, and `¬ Guard α α` / `¬ Wall α` on `[LOmMK m k, WOmMK m k)`.

This supplies the exact foundation for the guard-compression resolution at `ε₀ · ω^(ω²)` in
`JointPinsClosureOmegaSqCompression`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureOmegaMulTower

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (HardWallE reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0 omega_opow_eps0)
open LogicUnity.CrossRepo.JointPinsEps0MulOmega (eps0_pos eps0_ne_zero)
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls
open LogicUnity.CrossRepo.GeminiClosureEWallTower
open LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower
  (LOm TOm WOm DOm E_lower_roof E_pin_prefix_TOm_WOm reach_LOm_WOm wall_WOm
   PumpTuple)
open LogicUnity.CrossRepo.JointPinsClosureTransfiniteEngine
open LogicUnity.CrossRepo.JointPinsClosureWallLimit
open scoped Ordinal

set_option linter.unusedSectionVars false

abbrev O := Ordinal.{0}

/-! ### Section 1: Ordinal definitions and Cantor normal forms -/

noncomputable def deltaLim (m k : ℕ) : O :=
  (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 + (k : O)

lemma deltaLim_zero (m : ℕ) : deltaLim m 0 = (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 := by
  simp [deltaLim]

lemma deltaLim_succ (m k : ℕ) : deltaLim m (k + 1) = deltaLim m k + 1 := by
  simp only [deltaLim, Nat.cast_add, Nat.cast_one, add_assoc]

lemma deltaLim_pos (m k : ℕ) : 0 < deltaLim m k := by
  unfold deltaLim
  have h0 : (0 : O) ≤ eps0 * ω + ω * ((m + 1 : ℕ) : O) := zero_le
  exact (h0.trans_lt (lt_add_one _)).trans_le le_self_add

lemma D_le_deltaLim (m k : ℕ) : D ≤ deltaLim m k := by
  rw [D_eq]
  unfold deltaLim
  have h2 : (2 : O) + 1 ≤ ω * ((m + 1 : ℕ) : O) := by
    have h1 : (3 : O) < ω := by simpa using Ordinal.natCast_lt_omega0 3
    have h3 : (2 : O) + 1 = (3 : O) := by norm_num
    rw [h3]
    calc (3 : O) ≤ ω := h1.le
      _ = ω * 1 := (mul_one ω).symm
      _ ≤ ω * ((m + 1 : ℕ) : O) :=
          mul_le_mul_right (by norm_cast; omega) ω
  have hle : eps0 * ω + (2 + 1) ≤ eps0 * ω + ω * ((m + 1 : ℕ) : O) := add_le_add_right h2 _
  rw [add_assoc (eps0 * ω) 2 1]
  exact hle.trans ((lt_add_one _).le.trans le_self_add)

lemma omega_mul_nat_lt_eps0 (n : ℕ) : ω * (n : O) < eps0 := by
  have hlt : (n : O) < ω := Ordinal.natCast_lt_omega0 n
  have h1 : ω * (n : O) < ω * ω := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono hlt
  have h2 : ω * ω = ω ^ (2 : O) := by
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
  have h3 : ω ^ (2 : O) < ω ^ eps0 := by
    refine (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ?_
    have h2om : (2 : O) < ω := by simpa using Ordinal.natCast_lt_omega0 2
    have hom_lt : ω < eps0 := by
      simpa [JointPinsZfcEps0Calibration.omegaTower] using
        JointPinsZfcEps0Calibration.omegaTower_lt_eps0 1
    exact h2om.trans hom_lt
  rw [omega_opow_eps0] at h3
  exact (h2 ▸ h1).trans h3

lemma eps0_mul_omega_add_lt_eps0_mul_opow {α : O} (hα : (2 : O) ≤ α) {r : O} (hr : r < eps0) :
    eps0 * ω + r < eps0 * (ω ^ α) := by
  have h1 : eps0 * ω + r < eps0 * ω + eps0 := add_lt_add_right hr (eps0 * ω)
  have h2 : eps0 * ω + eps0 = eps0 * (ω + 1) := by rw [mul_add, mul_one]
  have h3 : ω + 1 < ω ^ (2 : O) := by
    have hsq : ω ^ (2 : O) = ω * ω := by
      rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
    rw [hsq]
    calc ω + 1 < ω + ω := add_lt_add_right Ordinal.one_lt_omega0 ω
      _ = ω * (2 : O) := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      _ < ω * ω := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
          (by simpa using Ordinal.natCast_lt_omega0 2)
  have h4 : ω ^ (2 : O) ≤ ω ^ α := Ordinal.opow_le_opow_right Ordinal.omega0_pos hα
  exact (h2 ▸ h1).trans ((Ordinal.isNormal_mul_right eps0_pos).strictMono (h3.trans_le h4))

lemma deltaLim_add_one_lt_eps0_mul_opow (m k : ℕ) :
    deltaLim m k + 1 < eps0 * (ω ^ (ω * ((m + 1 : ℕ) : O) + (k : O))) := by
  have htail : ω * ((m + 1 : ℕ) : O) + 1 + (k : O) + 1 < eps0 := by
    have hlt1 : ω * ((m + 1 : ℕ) : O) < eps0 := omega_mul_nat_lt_eps0 (m + 1)
    have hlt2 : (1 : O) + (k : O) + 1 < eps0 := by
      have hn : ((k + 2 : ℕ) : O) < ω := Ordinal.natCast_lt_omega0 (k + 2)
      have heq : (1 : O) + (k : O) + 1 = ((k + 2 : ℕ) : O) := by norm_cast; omega
      rw [heq]
      exact hn.trans (by
        have h1 : (1 : O) < ω := Ordinal.one_lt_omega0
        have := omega_mul_nat_lt_eps0 1
        simpa using this)
    rw [show ω * ((m + 1 : ℕ) : O) + 1 + (k : O) + 1 =
        ω * ((m + 1 : ℕ) : O) + ((1 : O) + (k : O) + 1) by simp [add_assoc]]
    rw [← omega_opow_eps0]
    exact Ordinal.isPrincipal_add_omega0_opow eps0 (by simpa [omega_opow_eps0] using hlt1)
      (by simpa [omega_opow_eps0] using hlt2)
  have hα : (2 : O) ≤ ω * ((m + 1 : ℕ) : O) + (k : O) := by
    have h2 : (2 : O) < ω := by simpa using Ordinal.natCast_lt_omega0 2
    calc (2 : O) ≤ ω := h2.le
      _ = ω * 1 := (mul_one ω).symm
      _ ≤ ω * ((m + 1 : ℕ) : O) := mul_le_mul_right (by norm_cast; omega) ω
      _ ≤ ω * ((m + 1 : ℕ) : O) + (k : O) := le_self_add
  have heq : deltaLim m k + 1 = eps0 * ω + (ω * ((m + 1 : ℕ) : O) + 1 + (k : O) + 1) := by
    unfold deltaLim; simp [add_assoc]
  rw [heq]
  exact eps0_mul_omega_add_lt_eps0_mul_opow hα htail

noncomputable def LOmMK_step (L : O) (m : ℕ) : ℕ → O
  | 0 => L
  | k + 1 => (LOmMK_step L m k + deltaLim m k + 1) * ω

noncomputable def LOmM : ℕ → O
  | 0 => LOm
  | m + 1 => ⨆ k : ℕ, LOmMK_step (LOmM m) m k

noncomputable def LOmMK (m k : ℕ) : O := LOmMK_step (LOmM m) m k
noncomputable def TOmM (m : ℕ) : O := LOmM m + (eps0 * ω + ω * ((m + 1 : ℕ) : O))
noncomputable def WOmMK (m k : ℕ) : O := LOmMK m k + deltaLim m k
noncomputable def DOmMK (m k : ℕ) : O := WOmMK m k + 1
noncomputable def WOmM (m : ℕ) : O := WOmMK m 0
noncomputable def DOmM (m : ℕ) : O := WOmM m + 1

lemma LOmMK_zero (m : ℕ) : LOmMK m 0 = LOmM m := rfl
lemma LOmMK_succ (m k : ℕ) : LOmMK m (k + 1) = DOmMK m k * ω := rfl
lemma LOmM_succ (m : ℕ) : LOmM (m + 1) = ⨆ k : ℕ, LOmMK m k := rfl
lemma WOmM_eq_TOmM_add_one (m : ℕ) : WOmM m = TOmM m + 1 := by
  simp [WOmM, WOmMK, LOmMK_zero, TOmM, deltaLim_zero, add_assoc]

lemma eps0_mul_opow_add_mul_omega {α δ : O} (hδ : δ ≤ eps0 * (ω ^ α)) :
    (eps0 * (ω ^ α) + δ) * ω = eps0 * (ω ^ (α + 1)) := by
  have h1 : eps0 * (ω ^ (α + 1)) = (eps0 * (ω ^ α)) * ω := by
    rw [Ordinal.opow_add, Ordinal.opow_one, mul_assoc]
  refine le_antisymm ?_ ?_
  · calc (eps0 * (ω ^ α) + δ) * ω
        ≤ (eps0 * (ω ^ α) + eps0 * (ω ^ α)) * ω := mul_le_mul_left (add_le_add_right hδ _) ω
      _ = ((eps0 * (ω ^ α)) * (2 : O)) * ω := by
          rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      _ = (eps0 * (ω ^ α)) * ((2 : O) * ω) := by rw [mul_assoc]
      _ = (eps0 * (ω ^ α)) * ω := by
          rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.natCast_mul_omega0 (by norm_num)]
      _ = eps0 * (ω ^ (α + 1)) := h1.symm
  · rw [h1]
    exact mul_le_mul_left le_self_add ω

lemma LOmM_eq_and_LOmMK_eq (m : ℕ) :
    LOmM m = eps0 * (ω ^ (ω * ((m + 1 : ℕ) : O))) ∧
    ∀ k : ℕ, LOmMK m k = eps0 * (ω ^ (ω * ((m + 1 : ℕ) : O) + (k : O))) := by
  induction m with
  | zero =>
    have h0 : LOmM 0 = eps0 * (ω ^ (ω * ((0 + 1 : ℕ) : O))) := by
      simp [LOmM, LOm, LOmTower]
    refine ⟨h0, fun k => ?_⟩
    induction k with
    | zero => simpa [LOmMK_zero] using h0
    | succ k ih =>
      rw [LOmMK_succ, DOmMK, WOmMK, ih, add_assoc]
      have hδ : deltaLim 0 k + 1 ≤ eps0 * (ω ^ (ω * ((0 + 1 : ℕ) : O) + (k : O))) :=
        (deltaLim_add_one_lt_eps0_mul_opow 0 k).le
      have h := eps0_mul_opow_add_mul_omega hδ
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  | succ m ihm =>
    have hstep_m := ihm.2
    have hm1 : LOmM (m + 1) = eps0 * (ω ^ (ω * ((m + 2 : ℕ) : O))) := by
      rw [LOmM_succ]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun k => ?_
        rw [hstep_m k]
        refine mul_le_mul_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos ?_) eps0
        have heq : ω * ((m + 2 : ℕ) : O) = ω * ((m + 1 : ℕ) : O) + ω := by
          rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        rw [heq]
        exact add_le_add_right (Ordinal.natCast_lt_omega0 k).le _
      · have hnorm : Order.IsNormal (fun x : O => eps0 * (ω ^ x)) :=
          (Ordinal.isNormal_mul_right eps0_pos).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
        have hsup_exp : ω * ((m + 2 : ℕ) : O) = ⨆ k : ℕ, (ω * ((m + 1 : ℕ) : O) + (k : O)) := by
          have heq : ω * ((m + 2 : ℕ) : O) = ω * ((m + 1 : ℕ) : O) + ω := by
            rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          rw [heq]
          conv_lhs => arg 2; rw [← Ordinal.iSup_natCast]
          exact (Ordinal.isNormal_add_right (ω * ((m + 1 : ℕ) : O))).map_iSup
            Ordinal.bddAbove_of_small
        rw [hsup_exp, hnorm.map_iSup Ordinal.bddAbove_of_small]
        exact Ordinal.iSup_le fun k => (hstep_m k) ▸ Ordinal.le_iSup (LOmMK m) k
    refine ⟨hm1, fun k => ?_⟩
    induction k with
    | zero =>
      rw [LOmMK_zero, Nat.cast_zero, add_zero]
      exact hm1
    | succ k ih =>
      rw [LOmMK_succ, DOmMK, WOmMK, ih, add_assoc]
      have hδ : deltaLim (m + 1) k + 1 ≤ eps0 * (ω ^ (ω * ((m + 2 : ℕ) : O) + (k : O))) :=
        (deltaLim_add_one_lt_eps0_mul_opow (m + 1) k).le
      have h := eps0_mul_opow_add_mul_omega hδ
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h

theorem LOmM_eq (m : ℕ) : LOmM m = eps0 * (ω ^ (ω * ((m + 1 : ℕ) : O))) :=
  (LOmM_eq_and_LOmMK_eq m).1

theorem LOmMK_eq (m k : ℕ) : LOmMK m k = eps0 * (ω ^ (ω * ((m + 1 : ℕ) : O) + (k : O))) :=
  (LOmM_eq_and_LOmMK_eq m).2 k

lemma LOmMK_strictMono (m : ℕ) : StrictMono (LOmMK m) := by
  intro j k hjk
  rw [LOmMK_eq, LOmMK_eq]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
      (add_lt_add_right (Nat.cast_lt.mpr hjk) _))

lemma LOmM_strictMono : StrictMono LOmM := by
  intro m₁ m₂ hm
  rw [LOmM_eq, LOmM_eq]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
      ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Nat.cast_lt.mpr (by omega))))

lemma DOmMK_lt_LOmMK_succ (m k : ℕ) : DOmMK m k < LOmMK m (k + 1) := by
  rw [LOmMK_succ]
  have hpos : 0 < DOmMK m k := (deltaLim_pos m k).trans_le (le_add_self.trans (lt_add_one _).le)
  have h1 := (Ordinal.isNormal_mul_right hpos).strictMono (Ordinal.natCast_lt_omega0 1)
  simpa using h1

lemma LOmMK_lt_LOmM_succ (m k : ℕ) : LOmMK m k < LOmM (m + 1) :=
  (LOmMK_strictMono m (Nat.lt_succ_self k)).trans_le (by
    rw [LOmM_succ]; exact Ordinal.le_iSup (LOmMK m) (k + 1))

lemma TOmM_succ_eq_iSup (m : ℕ) (L : O) :
    L + (eps0 * ω + ω * ((m + 2 : ℕ) : O)) = ⨆ k : ℕ, (L + deltaLim m k) := by
  have heq : ω * ((m + 2 : ℕ) : O) = ω * ((m + 1 : ℕ) : O) + ω := by
    rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  refine le_antisymm ?_ ?_
  · rw [heq, ← add_assoc (eps0 * ω), ← add_assoc L]
    have hsup : L + (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + ω =
        ⨆ k : ℕ, (L + (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + (k : O)) := by
      conv_lhs => arg 2; rw [← Ordinal.iSup_natCast]
      exact (Ordinal.isNormal_add_right _).map_iSup Ordinal.bddAbove_of_small
    rw [hsup]
    refine Ordinal.iSup_le fun k => ?_
    have hle : L + (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + (k : O) ≤ L + deltaLim m k := by
      unfold deltaLim
      simp only [add_assoc]
      exact add_le_add_right (add_le_add_right (add_le_add_right le_add_self _) _) L
    exact hle.trans (Ordinal.le_iSup (fun t : ℕ => L + deltaLim m t) k)
  · refine Ordinal.iSup_le fun k => ?_
    rw [heq]
    unfold deltaLim
    rw [← add_assoc (eps0 * ω), add_assoc (eps0 * ω + ω * ((m + 1 : ℕ) : O)) 1 (k : O)]
    refine add_le_add_right (add_le_add_right ?_ _) L
    have hlt : (1 : O) + (k : O) < ω := by
      have : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by norm_cast; omega
      rw [this]; exact Ordinal.natCast_lt_omega0 (k + 1)
    exact hlt.le

/-! ### Section 2: Uniform `PumpTower m k` and `add_omega_le_of_reach` -/

/-- Any `x < b < c` with `Reach b c` forces `x + ω ≤ b`. -/
theorem add_omega_le_of_reach {x b c : O} (hxb : x < b) (hR : Reach b c) (hbc : b < c) :
    x + ω ≤ b := by
  classical
  have hstep : ∀ r : ℕ, x + (r : O) < b := by
    intro r
    induction r with
    | zero => simpa using hxb
    | succ r ih =>
      let F : Finset O := {x + (r : O), b}
      have hlowF : ∀ z ∈ F, z < c := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ih.trans hbc
        · obtain rfl := Finset.mem_singleton.mp hz; exact hbc
      obtain ⟨f, rf⟩ := hR.respond F hlowF
      have hfx : f (x + (r : O)) = x + (r : O) := rf.fix _ (Finset.mem_insert_self _ _) ih
      have hlt : x + (r : O) < f b :=
        hfx ▸ rf.mono _ (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ih
      have hfb : f b < b := rf.bound b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hle : (x + (r : O)) + 1 ≤ f b := Order.add_one_le_of_lt hlt
      have heq : x + ((r + 1 : ℕ) : O) = (x + (r : O)) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact heq ▸ hle.trans_lt hfb
  rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun r => (hstep r).le

/-- Uniform pumping chain for tier `(m, k)` using only `E 1` and `Reach` (`E 0`). -/
structure PumpTower (m k : ℕ) (a : ℕ → O) : Prop where
  strict : ∀ i j, i < j → j ≤ 5 + 2 * m + k → a i < a j
  shift : E 1 (fun s => if s = 0 then a 1 else a 2) (fun s => if s = 0 then a 2 else a 3)
  reach : Reach (a 0) (a (5 + 2 * m + k))
  jump : ∀ j ≤ m, Reach (a (4 + 2 * j)) (a (5 + 2 * j))

lemma PumpTower.sub_wall {m k : ℕ} {a : ℕ → O} (hp : PumpTower m k a)
    {w : O} (hW : Wall w) (hge : w + 1 ≤ a 0) :
    PumpTower m k (fun i => a i - (w + 1)) := by
  have hge_all : ∀ i ≤ 5 + 2 * m + k, w + 1 ≤ a i := fun i hi => by
    rcases (Nat.zero_le i).eq_or_lt with h0 | hpos
    · simpa [← h0] using hge
    · exact hge.trans (hp.strict 0 i hpos hi).le
  have hshW := wall_shift hW
  have hcancel : ∀ i ≤ 5 + 2 * m + k, (w + 1) + (a i - (w + 1)) = a i := fun i hi =>
    Ordinal.add_sub_cancel_of_le (hge_all i hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    rw [← add_lt_add_iff_left (w + 1), hcancel i (hij.le.trans hj), hcancel j hj]
    exact hp.strict i j hij hj
  · exact (hshW 1
      (fun s => if s = 0 then a 1 - (w + 1) else a 2 - (w + 1))
      (fun s => if s = 0 then a 2 - (w + 1) else a 3 - (w + 1))).mp
      (hp.shift.congr
        (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
          simp [hcancel 1 (by omega), hcancel 2 (by omega)])
        (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
          simp [hcancel 2 (by omega), hcancel 3 (by omega)]))
  · exact (hshW 0 (fun _ => a 0 - (w + 1)) (fun _ => a (5 + 2 * m + k) - (w + 1))).mp
      (hp.reach.congr
        (fun _ _ => (hcancel 0 (by omega)).symm)
        (fun _ _ => (hcancel (5 + 2 * m + k) le_rfl).symm))
  · intro j hj
    exact (hshW 0 (fun _ => a (4 + 2 * j) - (w + 1)) (fun _ => a (5 + 2 * j) - (w + 1))).mp
      ((hp.jump j hj).congr
        (fun _ _ => (hcancel (4 + 2 * j) (by omega)).symm)
        (fun _ _ => (hcancel (5 + 2 * j) (by omega)).symm))

lemma PumpTower.above_L {m k : ℕ} {a : ℕ → O} (hp : PumpTower m k a)
    {L : O} (hL : ClosedUnderD L) (hLa : L ≤ a 0) :
    (∀ j ≤ m,
      L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) ≤ a (4 + 2 * j) ∧
      L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 ≤ a (5 + 2 * j)) ∧
    ∀ t ≤ k, L + deltaLim m t ≤ a (5 + 2 * m + t) := by
  have ha3 : L + (eps0 * ω + 2) ≤ a 3 := by
    have hLa1 : L ≤ a 1 := hLa.trans (hp.strict 0 1 (by omega) (by omega)).le
    exact shiftRow_ge_above_L hL hp.shift (by simpa using hLa1) (by simp)
  have hlayers : ∀ j ≤ m,
      L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) ≤ a (4 + 2 * j) ∧
      L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 ≤ a (5 + 2 * j) := by
    intro j hj
    induction j with
    | zero =>
      have h34 : L + (eps0 * ω + 2) < a 4 :=
        ha3.trans_lt (hp.strict 3 4 (by omega) (by omega))
      have h45 := hp.strict 4 5 (by omega) (by omega)
      have hle4 : (L + (eps0 * ω + 2)) + ω ≤ a 4 :=
        add_omega_le_of_reach h34 (hp.jump 0 (Nat.zero_le m)) h45
      have h2om : (2 : O) + ω = ω := by
        simpa using Ordinal.natCast_add_omega0 2
      have hge4 : L + (eps0 * ω + ω * ((0 + 1 : ℕ) : O)) ≤ a 4 := by
        simpa [add_assoc, h2om] using hle4
      exact ⟨hge4, Order.add_one_le_of_lt (hge4.trans_lt h45)⟩
    | succ j ih =>
      have hprev := (ih (by omega)).2
      have hlt_next : L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 < a (4 + 2 * (j + 1)) :=
        hprev.trans_lt (hp.strict (5 + 2 * j) (4 + 2 * (j + 1)) (by omega) (by omega))
      have hstep_lt := hp.strict (4 + 2 * (j + 1)) (5 + 2 * (j + 1)) (by omega) (by omega)
      have hle_j : (L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) + ω ≤ a (4 + 2 * (j + 1)) :=
        add_omega_le_of_reach hlt_next (hp.jump (j + 1) hj) hstep_lt
      have h1om : (1 : O) + ω = ω := by
        have := Ordinal.natCast_add_omega0.{0} 1
        simpa only [Nat.cast_one] using this
      have hmul_s : ω * ((j + 2 : ℕ) : O) = ω * ((j + 1 : ℕ) : O) + ω := by
        rw [show (j + 2 : ℕ) = (j + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have hge_j : L + (eps0 * ω + ω * ((j + 2 : ℕ) : O)) ≤ a (4 + 2 * (j + 1)) := by
        rw [hmul_s]
        simpa [add_assoc, h1om] using hle_j
      exact ⟨hge_j, Order.add_one_le_of_lt (hge_j.trans_lt hstep_lt)⟩
  refine ⟨hlayers, fun t ht => ?_⟩
  induction t with
  | zero =>
    simpa [deltaLim_zero, add_assoc] using (hlayers m le_rfl).2
  | succ t iht =>
    have hprev := iht (by omega)
    have hlt := hp.strict (5 + 2 * m + t) (5 + 2 * m + (t + 1)) (by omega) (by omega)
    have h1 := Order.add_one_le_of_lt (hprev.trans_lt hlt)
    simpa [deltaLim_succ, add_assoc] using h1

lemma PumpTower.prefix_k {m k : ℕ} {a : ℕ → O} (hp : PumpTower m (k + 1) a) :
    PumpTower m k a where
  strict i j hij hj := hp.strict i j hij (by omega)
  shift := hp.shift
  reach := Reach.lower hp.reach (hp.strict 0 (5 + 2 * m + k) (by omega) (by omega)).le
    (hp.strict (5 + 2 * m + k) (5 + 2 * m + (k + 1)) (by omega) le_rfl).le
  jump := hp.jump

/-- Canonical point sequence for `PumpTower m k` anchored at `L`. -/
noncomputable def ptsTower (L : O) (m : ℕ) (i : ℕ) : O :=
  if i = 0 then L
  else if i = 1 then L + eps0 * ω
  else if i = 2 then L + (eps0 * ω + 1)
  else if i = 3 then L + (eps0 * ω + 2)
  else if i < 5 + 2 * m then
    L + (eps0 * ω + ω * (((i - 4) / 2 + 1 : ℕ) : O)) + (((i - 4) % 2 : ℕ) : O)
  else
    L + deltaLim m (i - (5 + 2 * m))

lemma ptsTower_zero (L : O) (m : ℕ) : ptsTower L m 0 = L := by simp [ptsTower]
lemma ptsTower_one (L : O) (m : ℕ) : ptsTower L m 1 = L + eps0 * ω := by simp [ptsTower]
lemma ptsTower_two (L : O) (m : ℕ) : ptsTower L m 2 = L + (eps0 * ω + 1) := by simp [ptsTower]
lemma ptsTower_three (L : O) (m : ℕ) : ptsTower L m 3 = L + (eps0 * ω + 2) := by simp [ptsTower]

lemma ptsTower_even (L : O) (m j : ℕ) (hj : j ≤ m) :
    ptsTower L m (4 + 2 * j) = L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) := by
  have h1 : 4 + 2 * j ≠ 0 := by omega
  have h2 : 4 + 2 * j ≠ 1 := by omega
  have h3 : 4 + 2 * j ≠ 2 := by omega
  have h4 : 4 + 2 * j ≠ 3 := by omega
  have h5 : 4 + 2 * j < 5 + 2 * m := by omega
  simp only [ptsTower, h1, h2, h3, h4, h5, ↓reduceIte]
  have hd : (4 + 2 * j - 4) / 2 = j := by omega
  have hm : (4 + 2 * j - 4) % 2 = 0 := by omega
  rw [hd, hm]; simp

lemma ptsTower_odd (L : O) (m j : ℕ) (hj : j ≤ m) :
    ptsTower L m (5 + 2 * j) = L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 := by
  by_cases hjm : j < m
  · have h1 : 5 + 2 * j ≠ 0 := by omega
    have h2 : 5 + 2 * j ≠ 1 := by omega
    have h3 : 5 + 2 * j ≠ 2 := by omega
    have h4 : 5 + 2 * j ≠ 3 := by omega
    have h5 : 5 + 2 * j < 5 + 2 * m := by omega
    simp only [ptsTower, h1, h2, h3, h4, h5, ↓reduceIte]
    have hd : (5 + 2 * j - 4) / 2 = j := by omega
    have hm : (5 + 2 * j - 4) % 2 = 1 := by omega
    simp [hd, hm]
  · have hjeq : j = m := by omega
    rw [hjeq]
    have h1 : 5 + 2 * m ≠ 0 := by omega
    have h2 : 5 + 2 * m ≠ 1 := by omega
    have h3 : 5 + 2 * m ≠ 2 := by omega
    have h4 : 5 + 2 * m ≠ 3 := by omega
    have h5 : ¬ (5 + 2 * m < 5 + 2 * m) := by omega
    simp only [ptsTower, h1, h2, h3, h4, h5, ↓reduceIte, Nat.sub_self, deltaLim_zero, add_assoc]

lemma ptsTower_tail (L : O) (m t : ℕ) :
    ptsTower L m (5 + 2 * m + t) = L + deltaLim m t := by
  have h1 : 5 + 2 * m + t ≠ 0 := by omega
  have h2 : 5 + 2 * m + t ≠ 1 := by omega
  have h3 : 5 + 2 * m + t ≠ 2 := by omega
  have h4 : 5 + 2 * m + t ≠ 3 := by omega
  have h5 : ¬ (5 + 2 * m + t < 5 + 2 * m) := by omega
  simp only [ptsTower, h1, h2, h3, h4, h5, ↓reduceIte, show 5 + 2 * m + t - (5 + 2 * m) = t by omega]

lemma ptsTower_strictMono (L : O) (m : ℕ) : StrictMono (ptsTower L m) := by
  have hstep : ∀ i : ℕ, ptsTower L m i < ptsTower L m (i + 1) := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [ptsTower_zero, ptsTower_one]
      have hpos : (0 : O) < eps0 * ω := mul_pos eps0_pos Ordinal.omega0_pos
      simpa using add_lt_add_right hpos L
    · by_cases h1 : i = 1
      · subst h1; rw [ptsTower_one, ptsTower_two]; exact add_lt_add_right (lt_add_one _) L
      · by_cases h2 : i = 2
        · subst h2; rw [ptsTower_two, ptsTower_three]
          exact add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) L
        · by_cases h3 : i = 3
          · subst h3; rw [ptsTower_three, show (3 + 1 : ℕ) = 4 + 2 * 0 by omega,
              ptsTower_even L m 0 (Nat.zero_le m)]
            apply add_lt_add_right
            have h2om : (2 : O) < ω * ((0 + 1 : ℕ) : O) := by
              simpa using Ordinal.natCast_lt_omega0 2
            exact add_lt_add_right h2om (eps0 * ω)
          · by_cases hmid : i < 5 + 2 * m
            · set t := i - 4
              set j := t / 2
              have hj : j ≤ m := by omega
              rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
              · have hi_eq : i = 4 + 2 * j := by omega
                have his_eq : i + 1 = 5 + 2 * j := by omega
                rw [his_eq, hi_eq, ptsTower_even L m j hj, ptsTower_odd L m j hj]
                exact lt_add_one _
              · have hjm : j < m := by omega
                have hi_eq : i = 5 + 2 * j := by omega
                have his_eq : i + 1 = 4 + 2 * (j + 1) := by omega
                rw [his_eq, hi_eq, ptsTower_odd L m j hj, ptsTower_even L m (j + 1) (by omega)]
                have heq : ω * ((j + 2 : ℕ) : O) = ω * ((j + 1 : ℕ) : O) + ω := by
                  rw [show (j + 2 : ℕ) = (j + 1) + 1 by omega, Nat.cast_add, Nat.cast_one,
                    mul_add, mul_one]
                rw [heq]; simp only [add_assoc]
                exact add_lt_add_right (add_lt_add_right (add_lt_add_right Ordinal.one_lt_omega0 _) _) L
            · set s := i - (5 + 2 * m)
              have hi_eq : i = 5 + 2 * m + s := by omega
              have his_eq : i + 1 = 5 + 2 * m + (s + 1) := by omega
              rw [his_eq, hi_eq, ptsTower_tail, ptsTower_tail, deltaLim_succ, ← add_assoc]
              exact lt_add_one _
  exact strictMono_nat_of_lt_succ hstep

/-- A `PosMap` on the finite initial segment of `ptsTower L m` transports `PumpTower m k`. -/
lemma pumpTower_of_posMap {L : O} (hL : ClosedUnderD L) {m k : ℕ}
    (hR : Reach L (L + deltaLim m k))
    (hJ : ∀ j ≤ m, Reach (L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                         (L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1))
    {F : Finset O} (hsub : ∀ t ≤ 5 + 2 * m + k, ptsTower L m t ∈ F)
    {g : O → O} (hg : PosMap F g) :
    PumpTower m k (fun t => g (ptsTower L m t)) where
  strict i j hij hj :=
    hg.mono _ (hsub i (hij.le.trans hj)) _ (hsub j hj) (ptsTower_strictMono L m hij)
  shift :=
    (hg.keep 1 (fun s => if s = 0 then L + eps0 * ω else L + (eps0 * ω + 1))
      (fun s => if s = 0 then L + (eps0 * ω + 1) else L + (eps0 * ω + 2))
      (shiftRow_L hL) (fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact ⟨ptsTower_one L m ▸ hsub 1 (by omega), ptsTower_two L m ▸ hsub 2 (by omega)⟩
        · exact ⟨ptsTower_two L m ▸ hsub 2 (by omega), ptsTower_three L m ▸ hsub 3 (by omega)⟩)).congr
      (fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
        simp [ptsTower_one, ptsTower_two])
      (fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
        simp [ptsTower_two, ptsTower_three])
  reach :=
    (hg.keep 0 (fun _ => L) (fun _ => L + deltaLim m k) hR
      (fun _ _ => ⟨ptsTower_zero L m ▸ hsub 0 (by omega),
        ptsTower_tail L m k ▸ hsub (5 + 2 * m + k) le_rfl⟩)).congr
      (fun _ _ => by simp [ptsTower_zero])
      (fun _ _ => by simp [ptsTower_tail])
  jump j hj :=
    (hg.keep 0 (fun _ => L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
      (fun _ => L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) (hJ j hj)
      (fun _ _ => ⟨ptsTower_even L m j hj ▸ hsub (4 + 2 * j) (by omega),
        ptsTower_odd L m j hj ▸ hsub (5 + 2 * j) (by omega)⟩)).congr
      (fun _ _ => by simp [ptsTower_even L m j hj])
      (fun _ _ => by simp [ptsTower_odd L m j hj])

/-! ### Section 3: Unified Rigidity Below `L + deltaLim m k` -/

/-- Unified parameterized rigidity: at any `ClosedUnderD L` carrying `Reach` jumps for all `j ≤ m`,
any row `E n u v` with roof `v n > L + deltaLim m k` (or `v n ≥ ...`) whose responses keep
`L ≤ f L` fixes every coordinate `v i ≤ L + deltaLim m k` (provided `v i + 1 < v n` when `v i` is
a limit `L + ε₀·ω + ω·(j+1)`). -/
theorem E_eq_of_le_deltaLim_of_resp {L : O} (hL : ClosedUnderD L) {m k : ℕ}
    (hR : Reach L (L + deltaLim m k))
    (hJ : ∀ j ≤ m, Reach (L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                         (L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1))
    {n : ℕ} {u v : ℕ → O} (hE : E n u v)
    (htop : L + deltaLim m k < v n)
    (hresp : ∀ F : Finset O, (∀ z ∈ F, z < v n) → L ∈ F →
      ∃ f, Response n u v E E F f ∧ L ≤ f L)
    {i : ℕ} (hi : i < n) (hvi : v i ≤ L + deltaLim m k) :
    u i = v i := by
  classical
  have hlt_om_top : L + (eps0 * ω + ω) ≤ v n := by
    have h1 : eps0 * ω + ω ≤ deltaLim m k := by
      unfold deltaLim
      have hw : ω ≤ ω * ((m + 1 : ℕ) : O) := by
        have hle : (1 : O) ≤ ((m + 1 : ℕ) : O) := Nat.one_le_cast.mpr (by omega)
        have hmul := mul_le_mul_right hle ω
        simpa only [mul_one] using hmul
      exact (add_le_add_right hw (eps0 * ω)).trans ((lt_add_one _).le.trans le_self_add)
    exact (add_le_add_right h1 L).trans htop.le
  by_cases hlt_om : v i < L + (eps0 * ω + ω)
  · exact E_eq_of_lt_L_add_omega_of_resp hL hE hlt_om_top hresp hi hlt_om
  · push Not at hlt_om
    -- Decompose `v i` as `L + (eps0 * ω + ω * (j + 1)) + r` with `j ≤ m` and `r : ℕ`.
    have hge_base : L + eps0 * ω ≤ v i :=
      (add_le_add_right le_self_add L).trans hlt_om
    set d := v i - (L + eps0 * ω)
    have hd_eq : L + eps0 * ω + d = v i := Ordinal.add_sub_cancel_of_le hge_base
    have hd_ge_om : ω ≤ d := by
      rw [← add_le_add_iff_left (L + eps0 * ω), hd_eq, add_assoc]; exact hlt_om
    have hd_le : d ≤ ω * ((m + 1 : ℕ) : O) + 1 + (k : O) := by
      rw [← add_le_add_iff_left (L + eps0 * ω), hd_eq]
      simpa [deltaLim, add_assoc] using hvi
    have hdiv_lt : d / ω < ((m + 2 : ℕ) : O) := by
      have hd_lt : d < ω * ((m + 2 : ℕ) : O) := by
        have h1 : (1 : O) + (k : O) < ω := by
          have : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by norm_cast; omega
          rw [this]; exact Ordinal.natCast_lt_omega0 (k + 1)
        have heq : ω * ((m + 2 : ℕ) : O) = ω * ((m + 1 : ℕ) : O) + ω := by
          rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        rw [heq]
        exact hd_le.trans_lt (by rw [add_assoc]; exact add_lt_add_right h1 _)
      exact (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_pos.ne').mp hd_lt
    obtain ⟨q, hq⟩ := Ordinal.lt_omega0.mp (hdiv_lt.trans (Ordinal.natCast_lt_omega0 (m + 2)))
    have hq_ge1 : 1 ≤ q := by
      by_contra! hq0
      have hq' : q = 0 := by omega
      have hdiv0 : d / ω = 0 := by simpa [hq'] using hq
      have hd_lt_om : d < ω := by
        have h := Ordinal.div_add_mod d ω
        rw [hdiv0, mul_zero, zero_add] at h
        rw [← h]; exact Ordinal.mod_lt d Ordinal.omega0_pos.ne'
      exact hd_lt_om.not_ge hd_ge_om
    have hq_le : q ≤ m + 1 := by
      have : (q : O) < ((m + 2 : ℕ) : O) := hq ▸ hdiv_lt
      have : q < m + 2 := Nat.cast_lt.mp this
      omega
    obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt d Ordinal.omega0_pos.ne')
    set j := q - 1
    have hj_le : j ≤ m := by omega
    have hvi_decomp : v i = L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + (r : O) := by
      have hdm := Ordinal.div_add_mod d ω
      rw [hq, hr] at hdm
      have hjq : j + 1 = q := by omega
      rw [← hd_eq, ← hdm, hjq]; simp [add_assoc]
    -- Choose the finite `PumpTower` set witnessing `v i ≤ f (v i)`.
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · -- `v i = L + (eps0 * ω + ω * (j + 1))`
      let Vr : Finset O := (Finset.range (6 + 2 * j)).image (ptsTower L j)
      have hsub : ∀ t ≤ 5 + 2 * j, ptsTower L j t ∈ Vr := fun t ht =>
        Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
      have htop_j : ptsTower L j (5 + 2 * j) < v n := by
        rw [ptsTower_odd L j j le_rfl]
        have hle : L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 ≤ L + deltaLim m k := by
          unfold deltaLim
          have hm : ω * ((j + 1 : ℕ) : O) ≤ ω * ((m + 1 : ℕ) : O) :=
            mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
          have h1 : L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 ≤
              L + (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 :=
            add_le_add_left (add_le_add_right (add_le_add_right hm _) L) 1
          exact h1.trans (by
            have : L + ((eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 + (k : O)) =
                (L + (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1) + (k : O) := by simp [add_assoc]
            rw [this]; exact le_self_add)
        exact hle.trans_lt htop
      have hlowVr : ∀ z ∈ Vr, z < v n := fun z hz => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_range] at ht
        exact ((ptsTower_strictMono L j).monotone (by omega : t ≤ 5 + 2 * j)).trans_lt htop_j
      obtain ⟨f, rf, hfl⟩ := hresp Vr hlowVr (ptsTower_zero L j ▸ hsub 0 (by omega))
      have hRj : Reach L (L + deltaLim j 0) :=
        Reach.lower hR le_self_add (by
          unfold deltaLim
          have hm : ω * ((j + 1 : ℕ) : O) ≤ ω * ((m + 1 : ℕ) : O) :=
            mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
          have h1 : (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 ≤
              (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 :=
            add_le_add_left (add_le_add_right hm _) 1
          exact add_le_add_right (by simpa using h1.trans le_self_add) L)
      have hpt := pumpTower_of_posMap hL hRj (fun j' hj' => hJ j' (hj'.trans hj_le))
        (by simpa using hsub) (posMap_of_response rf)
      have habove := (hpt.above_L hL (by simpa [ptsTower_zero] using hfl)).1 j le_rfl
      have hvi_eq : v i = ptsTower L j (4 + 2 * j) := by
        simpa [ptsTower_even L j j le_rfl] using hvi_decomp
      have hpin : f (ptsTower L j (4 + 2 * j)) = u i :=
        hvi_eq ▸ rf.pin i hi.le (hvi_eq ▸ hsub (4 + 2 * j) (by omega))
      exact le_antisymm (hE.shape.le i hi.le)
        (by
          have h1 := habove.1
          rw [hpin] at h1
          rwa [hvi_eq, ptsTower_even L j j le_rfl])
    · -- `v i = L + deltaLim j (r - 1)`
      set s := r - 1
      have hvi_eq_tail : v i = ptsTower L j (5 + 2 * j + s) := by
        rw [ptsTower_tail, hvi_decomp]
        unfold deltaLim
        have hcast : (r : O) = 1 + (s : O) := by norm_cast; omega
        rw [hcast]; simp [add_assoc]
      let Vr : Finset O := (Finset.range (6 + 2 * j + s)).image (ptsTower L j)
      have hsub : ∀ t ≤ 5 + 2 * j + s, ptsTower L j t ∈ Vr := fun t ht =>
        Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
      have hvi_lt_vn : v i < v n := hE.shape.right i n hi le_rfl
      have hlowVr : ∀ z ∈ Vr, z < v n := fun z hz => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_range] at ht
        exact ((ptsTower_strictMono L j).monotone (by omega : t ≤ 5 + 2 * j + s)).trans_lt
          (hvi_eq_tail ▸ hvi_lt_vn)
      obtain ⟨f, rf, hfl⟩ := hresp Vr hlowVr (ptsTower_zero L j ▸ hsub 0 (by omega))
      have hRj : Reach L (L + deltaLim j s) :=
        Reach.lower hR le_self_add (by
          rw [← ptsTower_tail L j s, ← hvi_eq_tail]; exact hvi)
      have hpt := pumpTower_of_posMap hL hRj (fun j' hj' => hJ j' (hj'.trans hj_le))
        hsub (posMap_of_response rf)
      have habove := (hpt.above_L hL (by simpa [ptsTower_zero] using hfl)).2 s le_rfl
      have hpin : f (ptsTower L j (5 + 2 * j + s)) = u i :=
        hvi_eq_tail ▸ rf.pin i hi.le (hvi_eq_tail ▸ hsub (5 + 2 * j + s) le_rfl)
      rw [ptsTower_tail] at hvi_eq_tail
      exact le_antisymm (hE.shape.le i hi.le)
        (by rw [← hpin, hvi_eq_tail]; exact habove)

/-- Rigidity at a limit roof `T = L + (ε₀ · ω + ω · (m + 2))` when `Reach L T` holds and
all earlier jumps `j ≤ m` hold. -/
theorem E_eq_at_limit_tier {L : O} (hL : ClosedUnderD L) {m : ℕ}
    (hRT : Reach L (L + (eps0 * ω + ω * ((m + 2 : ℕ) : O))))
    (hJ : ∀ j ≤ m, Reach (L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                         (L + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1))
    {n : ℕ} {u v : ℕ → O} (hE : E n u v)
    (htop : v n = L + (eps0 * ω + ω * ((m + 2 : ℕ) : O)))
    {i : ℕ} (hi : i < n) : u i = v i := by
  classical
  have hvi_lt_T : v i < L + (eps0 * ω + ω * ((m + 2 : ℕ) : O)) :=
    htop ▸ hE.shape.right i n hi le_rfl
  rcases le_or_gt (u i) L with hui_le | hui_gt
  · exact no_move_across_L_of_reach hL hRT hE
      (htop ▸ lt_add_of_pos_right L (by
        have hpos : (0 : O) < eps0 * ω := mul_pos eps0_pos Ordinal.omega0_pos
        exact hpos.trans_le le_self_add)) hi hui_le hvi_lt_T.le
  · rw [TOmM_succ_eq_iSup m L, Ordinal.lt_iSup_iff] at hvi_lt_T
    obtain ⟨k, hk⟩ := hvi_lt_T
    have hRk : Reach L (L + deltaLim m k) :=
      Reach.lower hRT le_self_add (by
        rw [TOmM_succ_eq_iSup m L]; exact Ordinal.le_iSup (fun t : ℕ => L + deltaLim m t) k)
    have hresp : ∀ F : Finset O, (∀ z ∈ F, z < v n) → L ∈ F →
        ∃ f, Response n u v E E F f ∧ L ≤ f L := by
      intro F hlowF hLF
      let F' := insert (v i) F
      have hlowF' : ∀ z ∈ F', z < v n := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hE.shape.right i n hi le_rfl
        · exact hlowF z hz
      obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
      have hfL : L ≤ f L := by
        by_contra hlt
        push Not at hlt
        obtain ⟨w, hfw, hwL, W⟩ := hL.walls_cofinal (f L) hlt
        have hRvi : Reach L (v i) :=
          Reach.lower hRk (hui_gt.le.trans (hE.shape.le i hi.le)) hk.le
        have hRf : Reach (f L) (u i) := by
          have h := rf'.keep 0 (fun _ => L) (fun _ => v i) hRvi
            (fun _ _ => ⟨Finset.mem_insert_of_mem hLF, Finset.mem_insert_self _ _⟩)
          exact h.congr (fun _ _ => rfl)
            (fun _ _ => rf'.pin i hi.le (Finset.mem_insert_self _ _))
        exact (W.split hRf (hwL.trans hui_gt)).1.not_ge hfw
      have rf : Response n u v E E F f :=
        ⟨fun a ha b hb => rf'.mono a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb),
         fun z hz => rf'.fix z (Finset.mem_insert_of_mem hz),
         fun j hj hmem => rf'.pin j hj (Finset.mem_insert_of_mem hmem),
         fun z hz => rf'.bound z (Finset.mem_insert_of_mem hz),
         fun k' a b hEab inF => rf'.keep k' a b hEab fun s hs =>
           ⟨Finset.mem_insert_of_mem (inF s hs).1, Finset.mem_insert_of_mem (inF s hs).2⟩⟩
      exact ⟨f, rf, hfL⟩
    have htop_k : L + deltaLim m k < v n := by
      rw [htop, TOmM_succ_eq_iSup m L]
      have hlt : L + deltaLim m k < L + deltaLim m (k + 1) := by
        rw [deltaLim_succ, ← add_assoc]; exact lt_add_one _
      exact hlt.trans_le (Ordinal.le_iSup (fun t : ℕ => L + deltaLim m t) (k + 1))
    exact E_eq_of_le_deltaLim_of_resp hL hRk hJ hE htop_k hresp hi hk.le

/-! ### Section 4: Full inductive proof of the `(m, k)` double wall tower -/

structure TowerStepInv (m k : ℕ) : Prop where
  closed : ClosedUnderD (LOmMK m k)
  reach : Reach (LOmMK m k) (WOmMK m k)
  jumps : ∀ j ≤ m, Reach (LOmMK m k + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                         (LOmMK m k + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1)
  wall : Wall (WOmMK m k)
  pump_lower : ∀ a : ℕ → O, PumpTower m k a → LOmMK m k ≤ a 0 ∧ WOmMK m k ≤ a (5 + 2 * m + k)

/-- Helper: given `TowerStepInv m k` except `wall`, build `Wall (WOmMK m k)` directly from
`pump_lower` and `E_eq_of_le_deltaLim_of_resp`. -/
private lemma wall_of_pump_lower {m k : ℕ}
    (hclosed : ClosedUnderD (LOmMK m k))
    (hreach : Reach (LOmMK m k) (WOmMK m k))
    (hjumps : ∀ j ≤ m, Reach (LOmMK m k + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                             (LOmMK m k + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1))
    (hpump : ∀ a : ℕ → O, PumpTower m k a → LOmMK m k ≤ a 0 ∧ WOmMK m k ≤ a (5 + 2 * m + k)) :
    Wall (WOmMK m k) := by
  classical
  let V : Finset O := (Finset.range (6 + 2 * m + k)).image (ptsTower (LOmMK m k) m)
  have hsub : ∀ t ≤ 5 + 2 * m + k, ptsTower (LOmMK m k) m t ∈ V := fun t ht =>
    Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hV_le : ∀ z ∈ V, z ≤ WOmMK m k := fun z hz => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at ht
    have := (ptsTower_strictMono (LOmMK m k) m).monotone (by omega : t ≤ 5 + 2 * m + k)
    simpa [ptsTower_tail, WOmMK] using this
  have hguard_both : ∀ g, PosMap V g → LOmMK m k ≤ g (LOmMK m k) ∧ WOmMK m k ≤ g (WOmMK m k) := by
    intro g hg
    have hpt := pumpTower_of_posMap hclosed hreach hjumps hsub hg
    have hlow := hpump _ hpt
    simpa [ptsTower_zero, ptsTower_tail, WOmMK] using hlow
  refine ⟨⟨V, by simpa [ptsTower_tail, WOmMK] using hsub (5 + 2 * m + k) le_rfl, hV_le,
    fun g hg => (hguard_both g hg).2⟩, ?_⟩
  intro n x y hE htop i hi hyi
  have hresp : ∀ F : Finset O, (∀ z ∈ F, z < y n) → LOmMK m k ∈ F →
      ∃ f, Response n x y E E F f ∧ LOmMK m k ≤ f (LOmMK m k) := by
    intro F hlowF _
    let F' := F ∪ V
    have hlowF' : ∀ z ∈ F', z < y n := fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hlowF z hz
      · exact (hV_le z hz).trans_lt htop
    obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
    have hpm : PosMap V f := (posMap_of_response rf').sub Finset.subset_union_right
    have hfl := (hguard_both f hpm).1
    have rf : Response n x y E E F f :=
      ⟨fun a ha b hb => rf'.mono a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb),
       fun z hz => rf'.fix z (Finset.mem_union_left _ hz),
       fun j hj hmem => rf'.pin j hj (Finset.mem_union_left _ hmem),
       fun z hz => rf'.bound z (Finset.mem_union_left _ hz),
       fun k' a b hEab inF => rf'.keep k' a b hEab fun s hs =>
         ⟨Finset.mem_union_left _ (inF s hs).1, Finset.mem_union_left _ (inF s hs).2⟩⟩
    exact ⟨f, rf, hfl⟩
  exact E_eq_of_le_deltaLim_of_resp hclosed hreach hjumps hE htop hresp hi hyi

/-- Inner induction step: from `TowerStepInv m 0` to `TowerStepInv m k` for all `k : ℕ`. -/
private lemma towerStep_of_zero {m : ℕ} (h0 : TowerStepInv m 0) : ∀ k : ℕ, TowerStepInv m k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hclosed : ClosedUnderD (LOmMK m (k + 1)) := by
      rw [LOmMK_succ, DOmMK]
      exact closedUnderD_mul_omega ih.wall
        ((D_le_deltaLim m k).trans (le_add_self.trans (lt_add_one _).le))
    have hblocks : ∀ z < LOmMK m (k + 1), ∃ w : O, z < w + 1 ∧ Wall w ∧
        (w + 1) + (LOmMK m k + deltaLim m k) < LOmMK m (k + 1) := by
      intro z hz
      rw [LOmMK_succ] at hz ⊢
      have hpos : 0 < DOmMK m k := (deltaLim_pos m k).trans_le (le_add_self.trans (lt_add_one _).le)
      have hdiv : z / DOmMK m k < ω := (Ordinal.lt_mul_iff_div_lt hpos.ne').mp hz
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
      have hz_lt : z < DOmMK m k * ((n + 1 : ℕ) : O) := by
        have hlt : z < DOmMK m k * (z / DOmMK m k + 1) := by
          rw [mul_add, mul_one]
          exact (Ordinal.div_add_mod z (DOmMK m k)).symm.trans_lt
            (add_lt_add_right (Ordinal.mod_lt z hpos.ne') _)
        rw [hn] at hlt
        simpa [Nat.cast_add, Nat.cast_one] using hlt
      let w := DOmMK m k * (n : O) + WOmMK m k
      have hw1 : w + 1 = DOmMK m k * ((n + 1 : ℕ) : O) := by
        dsimp only [w, DOmMK]; push_cast; rw [mul_add, mul_one, add_assoc]
      refine ⟨w, hw1 ▸ hz_lt, (wall_mul_add_iff ih.wall n (WOmMK m k)).mpr ih.wall, ?_⟩
      rw [hw1]
      calc DOmMK m k * ((n + 1 : ℕ) : O) + WOmMK m k
          < DOmMK m k * ((n + 1 : ℕ) : O) + DOmMK m k := add_lt_add_right (lt_add_one _) _
        _ = DOmMK m k * ((n + 2 : ℕ) : O) := by
            have hcast : ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 := by norm_cast
            rw [hcast, mul_add, mul_one]
        _ < DOmMK m k * ω :=
            (Ordinal.isNormal_mul_right hpos).strictMono (Ordinal.natCast_lt_omega0 (n + 2))
    have hreach : Reach (LOmMK m (k + 1)) (WOmMK m (k + 1)) := by
      have h := reach_of_blocks_transfinite ih.closed hclosed (deltaLim_pos m k) ih.reach hblocks
      simpa [WOmMK, deltaLim_succ, add_assoc] using h
    have hreach_prev : Reach (LOmMK m (k + 1)) (LOmMK m (k + 1) + deltaLim m k) :=
      Reach.lower hreach le_self_add (by
        rw [WOmMK, deltaLim_succ, ← add_assoc]; exact (lt_add_one _).le)
    have hAg : AgreeBelow (LOmMK m k) (LOmMK m (k + 1)) (deltaLim m k + 1) :=
      agreeBelow_succ ih.closed hclosed ih.reach hreach_prev (deltaLim_pos m k)
        (agreeBelow_of_reach ih.closed hclosed (deltaLim m k) ih.reach hreach_prev)
    have hjumps : ∀ j ≤ m, Reach (LOmMK m (k + 1) + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                                 (LOmMK m (k + 1) + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) := by
      intro j hj
      have hsh : Shape 0 (fun _ => eps0 * ω + ω * ((j + 1 : ℕ) : O))
          (fun _ => (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => (lt_add_one _).le⟩
      have hpos : 0 < (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 :=
        (zero_le : (0 : O) ≤ _).trans_lt (lt_add_one _)
      have hlt : (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 < deltaLim m k + 1 := by
        unfold deltaLim
        have hm : ω * ((j + 1 : ℕ) : O) ≤ ω * ((m + 1 : ℕ) : O) :=
          mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
        have hle : (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 ≤
            (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 + (k : O) :=
          (add_le_add_left (add_le_add_right hm _) 1).trans le_self_add
        exact hle.trans_lt (lt_add_one _)
      have htr := (hAg.iff_E hsh hpos hlt).mp
        ((ih.jumps j hj).congr (fun _ _ => rfl) (fun _ _ => by simp [add_assoc]))
      exact htr.congr (fun _ _ => rfl) (fun _ _ => by simp [add_assoc])
    have hpump : ∀ a : ℕ → O, PumpTower m (k + 1) a →
        LOmMK m (k + 1) ≤ a 0 ∧ WOmMK m (k + 1) ≤ a (5 + 2 * m + (k + 1)) := by
      intro a hp
      have ha0 : LOmMK m (k + 1) ≤ a 0 := by
        by_contra hlt
        push Not at hlt
        rw [LOmMK_succ] at hlt
        have hpos : 0 < DOmMK m k := (deltaLim_pos m k).trans_le (le_add_self.trans (lt_add_one _).le)
        have hdiv : a 0 / DOmMK m k < ω := (Ordinal.lt_mul_iff_div_lt hpos.ne').mp hlt
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
        have ha0_ge : DOmMK m k * (n : O) ≤ a 0 := by
          rw [← hn]; exact Ordinal.mul_div_le (a 0) (DOmMK m k)
        have ha0_lt : a 0 < DOmMK m k * ((n + 1 : ℕ) : O) := by
          have h1 : a 0 < DOmMK m k * (a 0 / DOmMK m k + 1) := by
            rw [mul_add, mul_one]
            exact (Ordinal.div_add_mod (a 0) (DOmMK m k)).symm.trans_lt
              (add_lt_add_right (Ordinal.mod_lt (a 0) hpos.ne') _)
          rw [hn] at h1
          simpa [Nat.cast_add, Nat.cast_one] using h1
        -- Shift down by `DOmMK m k * n`.
        have hshift_pt : PumpTower m (k + 1) (fun i => a i - DOmMK m k * (n : O)) := by
          cases n with
          | zero => simpa using hp
          | succ n' =>
            let w := DOmMK m k * (n' : O) + WOmMK m k
            have hw1 : w + 1 = DOmMK m k * ((n' + 1 : ℕ) : O) := by
              dsimp only [w, DOmMK]; push_cast; rw [mul_add, mul_one, add_assoc]
            rw [← hw1] at ha0_ge ⊢
            exact hp.sub_wall ((wall_mul_add_iff ih.wall n' (WOmMK m k)).mpr ih.wall) ha0_ge
        set b : ℕ → O := fun i => a i - DOmMK m k * (n : O)
        have hb0_le : b 0 ≤ WOmMK m k := by
          have hb0_lt : b 0 < DOmMK m k := by
            rw [← add_lt_add_iff_left (DOmMK m k * (n : O)), Ordinal.add_sub_cancel_of_le ha0_ge]
            have hmul : DOmMK m k * (n : O) + DOmMK m k = DOmMK m k * ((n + 1 : ℕ) : O) := by
              push_cast; rw [mul_add, mul_one]
            rwa [hmul]
          exact Order.le_of_lt_add_one hb0_lt
        have hb_top_le : b (5 + 2 * m + (k + 1)) ≤ WOmMK m k := by
          by_contra hgt
          push Not at hgt
          exact hardWall_of_wall ih.wall (b 0) hb0_le (b (5 + 2 * m + (k + 1))) hgt hshift_pt.reach
        have hb_prev_lt : b (5 + 2 * m + k) < WOmMK m k :=
          (hshift_pt.strict (5 + 2 * m + k) (5 + 2 * m + (k + 1)) (by omega) le_rfl).trans_le hb_top_le
        exact hb_prev_lt.not_ge (ih.pump_lower b hshift_pt.prefix_k).2
      exact ⟨ha0, (hp.above_L hclosed ha0).2 (k + 1) le_rfl⟩
    exact ⟨hclosed, hreach, hjumps, wall_of_pump_lower hclosed hreach hjumps hpump, hpump⟩

/-- Outer induction: `TowerStepInv m 0` holds for every `m : ℕ`. -/
theorem towerLim_inv (m : ℕ) : TowerStepInv m 0 := by
  induction m with
  | zero =>
    have hclosed : ClosedUnderD (LOmMK 0 0) := closedUnderD_LOmTower
    have hreach : Reach (LOmMK 0 0) (WOmMK 0 0) := by
      simpa [LOmMK_zero, LOmM, WOmMK, deltaLim_zero, WOm, TOm, add_assoc] using reach_LOm_WOm
    have hjumps : ∀ j ≤ 0, Reach (LOmMK 0 0 + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                                 (LOmMK 0 0 + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) := by
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      have h0 := E_pin_prefix_TOm_WOm (r := 0) (z := fun _ => 0)
        (fun _ _ _ h => by omega) (fun _ h => by omega)
      have hR : Reach TOm WOm := h0.congr (fun _ _ => by simp) (fun _ _ => by simp)
      simpa [LOmMK_zero, LOmM, TOm, WOm] using hR
    have hwall : Wall (WOmMK 0 0) := by
      simpa [LOmMK_zero, LOmM, WOmMK, deltaLim_zero, WOm, TOm, add_assoc] using wall_WOm
    have hpump : ∀ a : ℕ → O, PumpTower 0 0 a →
        LOmMK 0 0 ≤ a 0 ∧ WOmMK 0 0 ≤ a (5 + 2 * 0 + 0) := by
      intro a hp
      -- Convert `Reach (a 4) (a 5)` into `E 4 (a 0, a 1, a 2, a 3, a 4) (..., a 5)` for `PumpTuple`.
      have hpin4 : E 4
          (fun i => if i = 0 then a 0 else if i = 1 then a 1 else if i = 2 then a 2
            else if i = 3 then a 3 else a 4)
          (fun i => if i = 0 then a 0 else if i = 1 then a 1 else if i = 2 then a 2
            else if i = 3 then a 3 else a 5) := by
        have hR45 : Reach (a 4) (a 5) := hp.jump 0 le_rfl
        have h3 := hR45.param (p := a 3) (hp.strict 3 4 (by omega) (by omega))
        have h2 := h3.param (p := a 2) (hp.strict 2 3 (by omega) (by omega))
        have h1 := h2.param (p := a 1) (hp.strict 1 2 (by omega) (by omega))
        have h0 := h1.param (p := a 0) (hp.strict 0 1 (by omega) (by omega))
        exact h0.congr
          (fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
            simp [cons])
          (fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
            simp [cons])
      have hpt : PumpTuple (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) :=
        ⟨hp.strict 0 1 (by omega) (by omega), hp.strict 1 2 (by omega) (by omega),
         hp.strict 2 3 (by omega) (by omega), hp.strict 3 4 (by omega) (by omega),
         hp.strict 4 5 (by omega) (by omega), hp.shift, hp.reach, hpin4⟩
      have ha0 : LOmMK 0 0 ≤ a 0 := by simpa [LOmMK_zero, LOmM] using hpt.LOm_le
      exact ⟨ha0, (hp.above_L hclosed ha0).2 0 le_rfl⟩
    exact ⟨hclosed, hreach, hjumps, hwall, hpump⟩
  | succ m ihm =>
    have hstep_m := towerStep_of_zero ihm
    have hclosed : ClosedUnderD (LOmMK (m + 1) 0) := by
      rw [LOmMK_zero, LOmM_succ]
      exact closedUnderD_iSup fun k => (hstep_m k).closed
    -- For every `k`, `LOmM (m + 1)` reaches `LOmM (m + 1) + deltaLim m k + 1`.
    have hreach_k : ∀ k : ℕ, Reach (LOmM (m + 1)) (LOmM (m + 1) + deltaLim m k + 1) := by
      intro k
      have hblocks : ∀ z < LOmM (m + 1), ∃ w : O, z < w + 1 ∧ Wall w ∧
          (w + 1) + (LOmMK m k + deltaLim m k) < LOmM (m + 1) := by
        intro z hz
        rw [LOmM_succ, Ordinal.lt_iSup_iff] at hz
        obtain ⟨r, hr⟩ := hz
        set s := max r (k + 1)
        have hz_s : z < LOmMK m s :=
          hr.trans_le ((LOmMK_strictMono m).monotone (le_max_left r (k + 1)))
        have hpos_s : 0 < DOmMK m s :=
          (deltaLim_pos m s).trans_le (le_add_self.trans (lt_add_one _).le)
        refine ⟨WOmMK m s, ?_, (hstep_m s).wall, ?_⟩
        · exact hz_s.trans (lt_add_of_pos_right _ (deltaLim_pos m s) |>.trans (lt_add_one _))
        · have hle1 : WOmMK m k < DOmMK m s := by
            have h1 : LOmMK m k + deltaLim m k < LOmMK m (k + 1) :=
              (lt_add_one _).trans (DOmMK_lt_LOmMK_succ m k)
            have h2 : LOmMK m (k + 1) ≤ LOmMK m s :=
              (LOmMK_strictMono m).monotone (le_max_right r (k + 1))
            exact (h1.trans_le h2).trans (lt_add_of_pos_right _ (deltaLim_pos m s) |>.trans (lt_add_one _))
          calc DOmMK m s + WOmMK m k
              < DOmMK m s + DOmMK m s := add_lt_add_right hle1 _
            _ = DOmMK m s * ((2 : ℕ) : O) := by
                rw [show ((2 : ℕ) : O) = 1 + 1 by norm_num, mul_add, mul_one]
            _ < DOmMK m s * ω :=
                (Ordinal.isNormal_mul_right hpos_s).strictMono (Ordinal.natCast_lt_omega0 2)
            _ = LOmMK m (s + 1) := (LOmMK_succ m s).symm
            _ < LOmM (m + 1) := LOmMK_lt_LOmM_succ m (s + 1)
      exact reach_of_blocks_transfinite (hstep_m k).closed hclosed (deltaLim_pos m k)
        (hstep_m k).reach hblocks
    -- Take supremum over `k` to get `Reach (LOmM (m + 1)) (TOmM (m + 1))`.
    have hreach_T : Reach (LOmM (m + 1)) (TOmM (m + 1)) := by
      classical
      have hsh : Shape 0 (fun _ => LOmM (m + 1)) (fun _ => TOmM (m + 1)) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => le_self_add⟩
      refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
      have hF_k : ∃ k : ℕ, ∀ z ∈ F, z < LOmM (m + 1) + deltaLim m k + 1 := by
        by_cases hne : F.Nonempty
        · have hmax : F.max' hne < LOmM (m + 1) + (eps0 * ω + ω * ((m + 2 : ℕ) : O)) :=
            hlow _ (F.max'_mem hne)
          rw [TOmM_succ_eq_iSup m (LOmM (m + 1)), Ordinal.lt_iSup_iff] at hmax
          obtain ⟨k, hk⟩ := hmax
          exact ⟨k, fun z hz => ((F.le_max' z hz).trans_lt hk).trans (lt_add_one _)⟩
        · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
      obtain ⟨k, hk⟩ := hF_k
      obtain ⟨f, rf⟩ := (hreach_k k).respond F hk
      exact ⟨f, rf.mono, rf.fix,
        fun i hi hy => by
          obtain rfl := Nat.le_zero.mp hi
          exact absurd (hlow _ hy) (lt_irrefl _),
        rf.bound, rf.keep⟩
    -- Transfer the earlier `j ≤ m` jumps from `LOmM m` via `AgreeBelow`.
    have hjumps_prev : ∀ j ≤ m,
        Reach (LOmM (m + 1) + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
              (LOmM (m + 1) + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) := by
      have hRB0 : Reach (LOmM (m + 1)) (LOmM (m + 1) + deltaLim m 0) :=
        Reach.lower (hreach_k 0) le_self_add (lt_add_one _).le
      have hAg := agreeBelow_succ ihm.closed hclosed ihm.reach hRB0 (deltaLim_pos m 0)
        (agreeBelow_of_reach ihm.closed hclosed (deltaLim m 0) ihm.reach hRB0)
      intro j hj
      have hsh : Shape 0 (fun _ => eps0 * ω + ω * ((j + 1 : ℕ) : O))
          (fun _ => (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => (lt_add_one _).le⟩
      have hpos : 0 < (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 :=
        (zero_le : (0 : O) ≤ _).trans_lt (lt_add_one _)
      have hlt : (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1 < deltaLim m 0 + 1 := by
        unfold deltaLim
        have hm : ω * ((j + 1 : ℕ) : O) ≤ ω * ((m + 1 : ℕ) : O) :=
          mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
        exact (add_le_add_left (add_le_add_right hm _) 1).trans_lt (by simp)
      have htr := (hAg.iff_E hsh hpos hlt).mp
        ((ihm.jumps j hj).congr (fun _ _ => rfl) (fun _ _ => by simp [add_assoc]))
      exact htr.congr (fun _ _ => by simp [LOmMK_zero]) (fun _ _ => by simp [LOmMK_zero, add_assoc])
    -- Rigidity at `TOmM (m + 1)` gives `Reach (TOmM (m + 1)) (WOmM (m + 1))`!
    have hT_lim : ∀ x < TOmM (m + 1), ∃ c < TOmM (m + 1), x < c := by
      intro x hx
      rw [TOmM, TOmM_succ_eq_iSup m (LOmM (m + 1)), Ordinal.lt_iSup_iff] at hx
      obtain ⟨k, hk⟩ := hx
      refine ⟨LOmM (m + 1) + deltaLim m k, ?_, hk⟩
      rw [TOmM, TOmM_succ_eq_iSup m (LOmM (m + 1))]
      have hlt : LOmM (m + 1) + deltaLim m k < LOmM (m + 1) + deltaLim m (k + 1) := by
        rw [deltaLim_succ, ← add_assoc]; exact lt_add_one _
      exact hlt.trans_le (Ordinal.le_iSup (fun t : ℕ => LOmM (m + 1) + deltaLim m t) (k + 1))
    have hT_pos : 0 < TOmM (m + 1) :=
      hclosed.pos.trans_le le_self_add
    have hreach_TW : Reach (TOmM (m + 1)) (WOmM (m + 1)) := by
      rw [WOmM_eq_TOmM_add_one]
      exact reach_succ_of_limit_eq hT_lim hT_pos fun hE _ hqk i hi =>
        E_eq_at_limit_tier hclosed hreach_T hjumps_prev hE hqk hi
    -- One-line transitivity: `Reach (LOmM (m + 1)) (WOmM (m + 1))`!
    have hreach : Reach (LOmMK (m + 1) 0) (WOmMK (m + 1) 0) :=
      reach_trans hreach_T hreach_TW
    have hjumps : ∀ j ≤ m + 1,
        Reach (LOmMK (m + 1) 0 + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
              (LOmMK (m + 1) 0 + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) := by
      intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · simpa [LOmMK_zero, WOmM_eq_TOmM_add_one, TOmM] using hreach_TW
      · exact hjumps_prev j (by omega)
    -- Pumping `PumpTower (m + 1) 0` forces `LOmMK m k ≤ a 0` for EVERY `k : ℕ`, hence `LOmM (m + 1) ≤ a 0`.
    have hpump : ∀ a : ℕ → O, PumpTower (m + 1) 0 a →
        LOmMK (m + 1) 0 ≤ a 0 ∧ WOmMK (m + 1) 0 ≤ a (5 + 2 * (m + 1) + 0) := by
      classical
      intro a hp
      have hchain : ∀ k : ℕ, ∃ seq : ℕ → O, seq 0 = a (5 + 2 * m) ∧
          (∀ i j, i < j → j ≤ k → seq i < seq j) ∧ seq k < a (4 + 2 * (m + 1)) := by
        intro k
        induction k with
        | zero =>
          exact ⟨fun _ => a (5 + 2 * m), rfl, fun _ _ hij hj => by omega,
            hp.strict (5 + 2 * m) (4 + 2 * (m + 1)) (by omega) (by omega)⟩
        | succ k ihk =>
          obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := ihk
          let F : Finset O := {seq k, a (4 + 2 * (m + 1))}
          have hlowF : ∀ z ∈ F, z < a (5 + 2 * (m + 1)) := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hseq_lt.trans (hp.strict (4 + 2 * (m + 1)) (5 + 2 * (m + 1)) (by omega) (by omega))
            · obtain rfl := Finset.mem_singleton.mp hz
              exact hp.strict (4 + 2 * (m + 1)) (5 + 2 * (m + 1)) (by omega) (by omega)
          obtain ⟨f, rf⟩ := (hp.jump (m + 1) le_rfl).respond F hlowF
          have hfix : f (seq k) = seq k := rf.fix _ (Finset.mem_insert_self _ _) hseq_lt
          have hlt_new : seq k < f (a (4 + 2 * (m + 1))) :=
            hfix ▸ rf.mono _ (Finset.mem_insert_self _ _) _
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hseq_lt
          have hbd_new : f (a (4 + 2 * (m + 1))) < a (4 + 2 * (m + 1)) :=
            rf.bound _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          let seq' : ℕ → O := fun t => if t ≤ k then seq t else f (a (4 + 2 * (m + 1)))
          refine ⟨seq', by simp [seq', hseq0], ?_, by simp [seq', hbd_new]⟩
          intro i j hij hj
          by_cases hjk : j ≤ k
          · simp only [seq', if_pos (hij.le.trans hjk), if_pos hjk]
            exact hseq_mono i j hij hjk
          · have hik : i ≤ k := by omega
            simp only [seq', if_pos hik, if_neg hjk]
            rcases hik.eq_or_lt with rfl | hlt
            · exact hlt_new
            · exact (hseq_mono i k hlt le_rfl).trans hlt_new
      have ha0 : LOmM (m + 1) ≤ a 0 := by
        rw [LOmM_succ]
        refine Ordinal.iSup_le fun k => ?_
        obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := hchain k
        let b : ℕ → O := fun i => if i < 5 + 2 * m then a i else seq (i - (5 + 2 * m))
        have hb_pt : PumpTower m k b := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i j hij hj
            by_cases hj_lo : j < 5 + 2 * m
            · simp only [b, if_pos (hij.trans hj_lo), if_pos hj_lo]
              exact hp.strict i j hij (by omega)
            · by_cases hi_lo : i < 5 + 2 * m
              · simp only [b, if_pos hi_lo, if_neg hj_lo]
                have hle : a (5 + 2 * m) ≤ seq (j - (5 + 2 * m)) := by
                  rw [← hseq0]
                  rcases (Nat.zero_le (j - (5 + 2 * m))).eq_or_lt with h0 | hpos
                  · rw [← h0]
                  · exact (hseq_mono 0 (j - (5 + 2 * m)) hpos (by omega)).le
                exact (hp.strict i (5 + 2 * m) hi_lo (by omega)).trans_le hle
              · simp only [b, if_neg hi_lo, if_neg hj_lo]
                exact hseq_mono (i - (5 + 2 * m)) (j - (5 + 2 * m)) (by omega) (by omega)
          · exact hp.shift.congr
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
                simp [b, show 1 < 5 + 2 * m by omega, show 2 < 5 + 2 * m by omega])
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
                simp [b, show 2 < 5 + 2 * m by omega, show 3 < 5 + 2 * m by omega])
          · have h0_le : a 0 ≤ seq k := by
              have h5_le : a (5 + 2 * m) ≤ seq k := by
                rw [← hseq0]
                rcases (Nat.zero_le k).eq_or_lt with h0 | hpos
                · rw [← h0]
                · exact (hseq_mono 0 k hpos le_rfl).le
              exact (hp.strict 0 (5 + 2 * m) (by omega) (by omega)).le.trans h5_le
            have hseq_le : seq k ≤ a (5 + 2 * (m + 1) + 0) :=
              (hseq_lt.trans (hp.strict (4 + 2 * (m + 1)) (5 + 2 * (m + 1)) (by omega) (by omega))).le
            have hR := Reach.lower hp.reach h0_le hseq_le
            exact hR.congr
              (fun _ _ => by simp [b, show 0 < 5 + 2 * m by omega])
              (fun _ _ => by simp [b, show ¬ (5 + 2 * m + k < 5 + 2 * m) by omega])
          · intro j hj
            rcases hj.eq_or_lt with hjeq | hlt
            · rw [hjeq]
              exact (hp.jump m (by omega)).congr
                (fun _ _ => by simp [b, show 4 + 2 * m < 5 + 2 * m by omega])
                (fun _ _ => by simp [b, hseq0])
            · exact (hp.jump j (by omega)).congr
                (fun _ _ => by simp [b, show 4 + 2 * j < 5 + 2 * m by omega])
                (fun _ _ => by simp [b, show 5 + 2 * j < 5 + 2 * m by omega])
        have hres := ((hstep_m k).pump_lower b hb_pt).1
        simpa [b, show 0 < 5 + 2 * m by omega] using hres
      exact ⟨ha0, (hp.above_L hclosed ha0).2 0 le_rfl⟩
    exact ⟨hclosed, hreach, hjumps, wall_of_pump_lower hclosed hreach hjumps hpump, hpump⟩

theorem towerStep_inv (m k : ℕ) : TowerStepInv m k :=
  towerStep_of_zero (towerLim_inv m) k

/-! ### Section 5: Public exports for all `m, k : ℕ` -/

theorem closedUnderD_LOmMK (m k : ℕ) : ClosedUnderD (LOmMK m k) := (towerStep_inv m k).closed
theorem closedUnderD_LOmM (m : ℕ) : ClosedUnderD (LOmM m) := (towerLim_inv m).closed
theorem reach_LOmMK_WOmMK (m k : ℕ) : Reach (LOmMK m k) (WOmMK m k) := (towerStep_inv m k).reach
theorem jumps_LOmMK (m k : ℕ) :
    ∀ j ≤ m, Reach (LOmMK m k + (eps0 * ω + ω * ((j + 1 : ℕ) : O)))
                   (LOmMK m k + (eps0 * ω + ω * ((j + 1 : ℕ) : O)) + 1) :=
  (towerStep_inv m k).jumps
theorem wall_WOmMK (m k : ℕ) : Wall (WOmMK m k) := (towerStep_inv m k).wall
theorem wall_WOmM (m : ℕ) : Wall (WOmM m) := (towerLim_inv m).wall
theorem wall_DOmMK_mul_add_iff (m k n : ℕ) (r : O) : Wall (DOmMK m k * (n : O) + r) ↔ Wall r :=
  wall_mul_add_iff (wall_WOmMK m k) n r
theorem not_guard_LOmMK_lt_WOmMK (m k : ℕ) {α : O} (hL : LOmMK m k ≤ α) (hW : α < WOmMK m k) :
    ¬ Guard α α :=
  not_guard_of_reach_lt (reach_LOmMK_WOmMK m k) hL hW
theorem pumpTower_lower (m k : ℕ) {a : ℕ → O} (hp : PumpTower m k a) :
    LOmMK m k ≤ a 0 ∧ WOmMK m k ≤ a (5 + 2 * m + k) :=
  (towerStep_inv m k).pump_lower a hp

#print axioms LOmM_eq
#print axioms LOmMK_eq
#print axioms closedUnderD_LOmMK
#print axioms reach_LOmMK_WOmMK
#print axioms wall_WOmMK
#print axioms wall_DOmMK_mul_add_iff
#print axioms not_guard_LOmMK_lt_WOmMK
#print axioms pumpTower_lower

end LogicUnity.CrossRepo.JointPinsClosureOmegaMulTower
