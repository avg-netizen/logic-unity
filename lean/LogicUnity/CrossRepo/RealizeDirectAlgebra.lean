import LogicUnity.CrossRepo.RealizeDirectAction
import LogicUnity.CrossRepo.AppRibbonCopy

/-!
# A faithful embedding algebra on the direct limit of slots

Each motion fixes exactly the strict initial segment below the
first position of its critical level. The critical-point and action
identities hold even before assuming the order is well founded.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit LogicUnity.TrackA AppRibbonCopy
namespace Series
variable (C : Series)


theorem level_moves (p : C.Motion) (k : C.Levels) :
    k < C.onLevel p k ↔ C.critical p ≤ k := by
  obtain ⟨i,j,x,rfl,e⟩ := C.level_put k p.val
  obtain ⟨a,t⟩ := at_of_ne (C.regular_of_name e).2
  rw [C.critical_name e t,C.on_name e,atLevel,(leg_mono _ _).lt_iff_lt,leg_le,
      ←Nat.succ_le_iff,image_spec]
  constructor
  · intro h
    by_contra! s
    have v := (width_full x (j+1)).mpr ((t _).mpr s)
    exact Nat.not_succ_le_self _ (v.ge.trans h)
  · intro h
    exact Nat.le_of_lt_succ (width_lt _ (fun z => (Nat.lt_succ_of_le h).not_ge ((t _).mp z)))

theorem critical_app (p q : C.Motion) :
    C.critical (C.applyMotion p q) = C.onLevel p (C.critical q) := by
  obtain ⟨i,x,y,a,b⟩ := C.together p.val q.val
  obtain ⟨k,t⟩ := at_of_ne (C.regular_of_name b).2
  rw [C.critical_name b t,C.on_name a]
  have e : C.put i (app x y) = (C.applyMotion p q).val := by rw [←apply_put,a,b];rfl
  exact C.critical_name e (fun n => (t.app_top x n).trans (image_spec _ _ _).symm)

theorem critical_comp (p q : C.Motion) :
    C.critical (C.composeMotion p q) = min (C.critical p) (C.critical q) := by
  obtain ⟨i,x,y,a,b⟩ := C.together p.val q.val
  obtain ⟨k,t⟩ := at_of_ne (C.regular_of_name a).2
  obtain ⟨l,u⟩ := at_of_ne (C.regular_of_name b).2
  have e : C.put i (comp x y) = (C.composeMotion p q).val := by rw [←product_put,a,b];rfl
  rw [C.critical_name e (t.comp u),C.critical_name a t,C.critical_name b u]
  exact (leg_mono _ _).monotone.map_min

noncomputable def first (p : C.Motion) := C.place (C.critical p) C.unit

theorem first_le (p : C.Motion) (k : C.Levels) (x : C.Space) :
    C.first p ≤ C.place k x ↔ C.critical p ≤ k := by
  rw [←not_lt,←not_lt (a:=k),first,order_test]
  have d (j : C.Levels) : ¬Relation.TransGen (C.Right j) x C.unit := by
    intro t
    have n (u) (h : Relation.TransGen (C.Right j) x u) : C.Live j u := by
      induction h with
      | single e => exact e.1
      | tail _ e _ => exact e.1
    exact n _ t (C.cut_unit _)
  simp only [d,and_false,or_false]

theorem act_moves (p : C.Motion) (s : C.Slots) :
    s < C.actOn p s ↔ C.first p ≤ s := by
  obtain ⟨k,x,rfl⟩ := C.place_hits s
  rw [act_place,first_le]
  rcases lt_or_ge k (C.critical p) with h|h
  · have l := le_antisymm (le_of_not_gt (mt (C.level_moves p k).mp h.not_ge)) (C.level_up p k)
    have t : C.cut k (C.applyAt p.val x) = C.cut k x := by
      rw [cut_app,(C.critical_spec p _).mpr h.le,unit_left]
    rw [l,(C.place_same _ _ _).mpr t]
    exact iff_of_false (lt_irrefl _) h.not_ge
  · exact iff_of_true (C.place_before ((C.level_moves p k).mpr h) _ _) h

theorem act_fixed (p : C.Motion) {s : C.Slots} (h : s < C.first p) : C.actOn p s = s := by
  obtain ⟨k,x,rfl⟩ := C.place_hits s
  have v := lt_of_not_ge (mt (C.first_le p k x).mpr h.not_ge)
  have e := le_antisymm (le_of_not_gt (mt (C.level_moves p k).mp v.not_ge)) (C.level_up p k)
  rw [act_place,e,place_same,cut_app,(C.critical_spec p _).mpr v.le,unit_left]

theorem first_app (p q : C.Motion) :
    C.first (C.applyMotion p q) = C.actOn p (C.first q) := by
  rw [first,critical_app,first,act_place,unit_right]

theorem first_comp (p q : C.Motion) :
    C.first (C.composeMotion p q) = min (C.first p) (C.first q) := by
  have h : Monotone (fun k => C.place k C.unit) :=
    (show StrictMono (fun k => C.place k C.unit) from fun _ _ u => C.place_before u _ _).monotone
  rw [first,critical_comp]
  exact h.map_min

noncomputable def algebra [WellFoundedLT C.Slots] : EmbeddingAlgebra C.Slots where
  A := C.Motion
  app := C.applyMotion
  act := C.actOn
  crit := C.first
  ld := fun p q r => Subtype.ext (C.ld_law p.val q.val r.val)
  act_strictMono := C.act_mono
  crit_lt := fun p => (C.act_moves p _).mpr le_rfl
  crit_fix := fun p _ h => C.act_fixed p h
  crit_app := C.first_app
  act_app := C.act_app

noncomputable def compositions [WellFoundedLT C.Slots] : ComposeLaws C.algebra where
  comp := C.composeMotion
  act_comp := C.act_comp
  crit_comp := C.first_comp

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.level_moves
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.critical_app
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.act_moves
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.act_fixed
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.first_comp
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.algebra
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.compositions
