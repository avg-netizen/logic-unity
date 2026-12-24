import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench

/-! Three small theorems for `lanes/main/stage-3/EXPOSITION.md`. `place_om`, `least_om` are copied from `audit-33/scratch/Movers.lean`. -/

namespace Audit33
open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm)
open LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasBoth
open LogicUnity.CrossRepo.MainBench (Level Inf om)
open LogicUnity.CrossRepo.MainMeasCalc (Fit)
universe u

/-- **Along ω the least copy of a closed pattern is 0, 1, …, m-1.** -/
theorem place_om {D : Data} {e : List ℕ} (g : Gaps D e) {τ : Fin D.1 → Iio (ω : Ordinal.{u})} (hτ : StrictMono τ) (E : Ext (rel D) τ) :
    ∀ i < D.1, pl.{u} e i = i := by
  intro i
  induction i with
  | zero => intro _; simp [pl, plc_zero]
  | succ i ih =>
    intro hi
    have h1 : pl.{u} e (i+1) = pl e i + ω ^ ((e.getD i 0 : ℕ) : Ordinal.{u}) := plc_succ _ e (by have := g.1; omega)
    have h2 : pl.{u} e (i+1) < ω := (pl_le g hτ E ⟨i+1, hi⟩).trans_lt (τ ⟨i+1, hi⟩).2
    have z : e.getD i 0 = 0 := by
      by_contra n
      have : (ω : Ordinal.{u}) ≤ ω ^ ((e.getD i 0 : ℕ) : Ordinal.{u}) := by
        conv_lhs => rw [← opow_one ω]
        exact opow_le_opow_right omega0_pos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n)
      exact absurd ((this.trans le_add_self).trans_lt (h1 ▸ h2)) (lt_irrefl _)
    rw [h1, z, ih (by omega)]; simp

theorem least_om (D : closedMovers.{u}.Pat) {c} (h : closedMovers.LeastCopy D om c) (i : Fin D.1.1) : (c i).1 = (i.val : Ordinal.{u}) := by
  obtain ⟨c', h', e⟩ := least_copy D om ⟨c, h.1⟩
  rw [Level.least_unique h h', e]
  exact place_om (gapsOf_spec D.2) h.1.1 h.1.2 i.val i.2

/-! ### Conditions B and F for `fin` -/

end Audit33

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasFin LogicUnity.CrossRepo.MainMeasExp
universe u v

theorem fin_few : (fin.{u, v}).Few := fin_lang.few

/-- The set {0} is no copy: the first point of every pattern is 1. -/
theorem fin_not_types : ¬ (fin.{u, v}).Types := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, e, c, -⟩ := H w 1 (fun _ => o0 w.reg w.unc) one_pos (Subsingleton.strictMono _)
  have e : p.1.1 = 1 := e
  have h0 : 0 < p.1.1 := by omega
  have k := (c _ p.2.2.1 ⟨h0, h0, h0⟩).mpr rfl
  have k := (fa_one w.reg w.unc _ ⟨0, h0⟩ ⟨0, h0⟩ ⟨0, h0⟩).mp ⟨⟨h0, h0, h0⟩, k⟩
  exact (pt_pos w.reg w.unc (none, []) []).ne k
end LogicUnity.CrossRepo.MainBench
