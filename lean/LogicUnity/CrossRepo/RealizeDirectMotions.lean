import LogicUnity.CrossRepo.RealizeSteelInitial

/-!
# Regular nonunits of the direct limit

Being a motion is intrinsic. It means having an injective left
translation and being different from the identity. The critical level
is the last level of agreement with the identity, and application of
the motion to a label determines the action on levels.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit
namespace Series
variable (C : Series)


theorem put_later (i j : ℕ) (l : i ≤ j) (x : Point) :
    C.put j (app (forward C.f i (j-i)) x) = C.put i x := by
  have t := C.consistent.advance i (j-i) x
  rwa [Nat.add_sub_of_le l] at t

theorem injective_at (i : ℕ) (x : Point) :
    Function.Injective (C.applyAt (C.put i x)) ↔ Regular x := by
  constructor
  · intro h
    apply regular_iff_app_inj.mpr
    intro y z e
    apply C.put_inj i
    apply h
    rw [apply_put,apply_put,e]
  · intro r p q e
    obtain ⟨j,y,z,rfl,rfl⟩ := C.together p q
    rw [←C.put_later i _ (le_max_left i j) x,←C.put_later j _ (le_max_right i j) y,
      ←C.put_later j _ (le_max_right i j) z,apply_put,apply_put] at e
    have b := (regular_app (prefix_regular i (max i j-i) C.reg)).mpr r
    rw [←C.put_later j _ (le_max_right i j) y,←C.put_later j _ (le_max_right i j) z]
    exact congrArg _ (b.app_inj (C.put_inj _ e))

abbrev Motion := {p : C.Space // Function.Injective (C.applyAt p) ∧ p ≠ C.unit}

def name (i : ℕ) (x : Point) (r : Regular x) (d : x ≠ top) : C.Motion :=
  ⟨C.put i x,(C.injective_at i x).mpr r,fun e => d ((C.put_unit _ _).mp e)⟩

theorem regular_of_name {i : ℕ} {x : Point} {p : C.Motion} (e : C.put i x = p.val) :
    Regular x ∧ x ≠ top :=
  ⟨(C.injective_at _ _).mp (e.symm ▸ p.prop.1),
    fun d => p.prop.2 (e.symm.trans ((C.put_unit _ _).mpr d))⟩

theorem closed_pair (p q : C.Motion) :
    (Function.Injective (C.applyAt (C.applyAt p.val q.val)) ∧ C.applyAt p.val q.val ≠ C.unit) ∧
    (Function.Injective (C.applyAt (C.product p.val q.val)) ∧ C.product p.val q.val ≠ C.unit) := by
  obtain ⟨i,x,y,a,b⟩ := C.together p.val q.val
  obtain ⟨r,d⟩ := C.regular_of_name a
  obtain ⟨s,t⟩ := C.regular_of_name b
  rw [←a,←b,apply_put,product_put,injective_at,injective_at,ne_eq,ne_eq,put_unit,put_unit]
  obtain ⟨_,f⟩ := at_of_ne d
  obtain ⟨_,g⟩ := at_of_ne t
  exact ⟨⟨(regular_app r).mpr s,r.preserve t⟩,r.comp s,(f.comp g).ne⟩

def applyMotion (p q : C.Motion) : C.Motion := ⟨_,(C.closed_pair p q).1⟩
def composeMotion (p q : C.Motion) : C.Motion := ⟨_,(C.closed_pair p q).2⟩

noncomputable def critical (p : C.Motion) : C.Levels := (last_level p.prop.2).choose

theorem critical_spec (p : C.Motion) (k : C.Levels) :
    C.cut k p.val = C.unit ↔ k ≤ C.critical p := by
  simpa only [cut_unit,critical] using (last_level p.prop.2).choose_spec.1 k

theorem critical_name {p : C.Motion} {i : ℕ} {x : Point} (e : C.put i x = p.val)
    {k : ℕ} (t : At x k) : C.critical p = C.atLevel i k := by
  have b := (C.critical_spec p (C.atLevel i k)).mp (by
    rw [←e,←C.cut_unit (C.atLevel i k),←C.put_top i,cut_test]
    exact (t k).mpr le_rfl)
  have u (l : C.Levels) : C.cut l p.val = C.cut l C.unit ↔ l ≤ C.atLevel i k := by
    rw [←e,←C.put_top i]
    exact interval i k x top ((t k).mpr le_rfl)
      (fun a => Nat.not_succ_le_self _ ((t _).mp a)) l
  exact le_antisymm ((u _).mp (((C.critical_spec p _).mpr le_rfl).trans (C.cut_unit _).symm)) b

theorem label_exists_for (p : C.Motion) (k : C.Levels) :
    ∃! l, C.label l = C.applyAt p.val (C.label k) := by
  apply (C.recover _).mp
  refine ⟨fun e => C.distinct k (p.prop.1 (e.trans (C.unit_right _).symm)),?_⟩
  rw [←ld_law,(C.compare_labels k k).mpr le_rfl,unit_right]

noncomputable def onLevel (p : C.Motion) (k : C.Levels) := (C.label_exists_for p k).choose

theorem on_label (p : C.Motion) (k : C.Levels) :
    C.label (C.onLevel p k) = C.applyAt p.val (C.label k) :=
  (C.label_exists_for p k).choose_spec.1

theorem on_name {p : C.Motion} {i : ℕ} {x : Point} (e : C.put i x = p.val) (k : ℕ) :
    C.onLevel p (C.atLevel i k) = C.atLevel i (image (C.regular_of_name e).1 k) := by
  apply C.label_inj
  rw [on_label,←e,label_at,label_at,apply_put,edge_image (C.regular_of_name e).1]

theorem on_cut (p : C.Motion) (k : C.Levels) (x : C.Space) :
    C.cut (C.onLevel p k) (C.applyAt p.val x) = C.applyAt p.val (C.cut k x) := by
  rw [cut,cut,on_label,←ld_law]

theorem level_mono (p : C.Motion) : StrictMono (C.onLevel p) := by
  have a (k l : C.Levels) : C.onLevel p k ≤ C.onLevel p l ↔ k ≤ l := by
    rw [←compare_labels,←C.compare_labels k l,on_label,on_label,←ld_law]
    exact ⟨fun e => p.prop.1 (e.trans (C.unit_right _).symm),fun e => by rw [e,unit_right]⟩
  exact fun k l e => lt_of_not_ge (fun v => e.not_ge ((a l k).mp v))

theorem level_up (p : C.Motion) (k : C.Levels) : k ≤ C.onLevel p k := by
  obtain ⟨i,j,x,rfl,e⟩ := C.level_put k p.val
  rw [C.on_name e,atLevel,leg_le]
  exact image_ge _ _

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.injective_at
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.closed_pair
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.critical_spec
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.critical_name
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.on_name
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.on_cut
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.level_mono
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.level_up
