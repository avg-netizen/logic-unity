import LogicUnity.CrossRepo.RealizeDirectMotions

/-!
# The action on slots reconstructed from application

A motion acts on a cut and on any name of a point in that cut.
This is well defined, strictly increasing and faithful, and the
action commutes with each stage's action on dyadic slots.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit
namespace Series
variable (C : Series)


theorem transport_place (p : C.Motion) {k l : C.Levels} {x y : C.Space}
    (e : C.place k x = C.place l y) :
    C.place (C.onLevel p k) (C.applyAt p.val x) =
    C.place (C.onLevel p l) (C.applyAt p.val y) := by
  obtain ⟨rfl,d⟩ := (C.place_eq _ _ _ _).mp e
  rw [place_same,on_cut,on_cut,d]

noncomputable def actOn (p : C.Motion) (s : C.Slots) :=
  C.place (C.onLevel p (C.place_hits s).choose)
    (C.applyAt p.val (C.place_hits s).choose_spec.choose)

theorem act_place (p : C.Motion) (k : C.Levels) (x : C.Space) :
    C.actOn p (C.place k x) = C.place (C.onLevel p k) (C.applyAt p.val x) :=
  C.transport_place p (C.place_hits _).choose_spec.choose_spec

theorem act_stage {p : C.Motion} {i : ℕ} {x : Point} (e : C.put i x = p.val) (u : ℕ) :
    C.actOn p (C.atSlot i u) = C.atSlot i (render (C.regular_of_name e).1 u) := by
  rw [←address_onto u,←place_at,act_place,C.on_name e,←e,apply_put,place_at,address_render]

theorem on_steps (p : C.Motion) {k : C.Levels} {x y : C.Space} (e : C.Right k y x) :
    C.Right (C.onLevel p k) (C.applyAt p.val y) (C.applyAt p.val x) := by
  obtain ⟨s,z,h⟩ := e
  refine ⟨?_,C.applyAt p.val z,?_⟩
  · rw [Live,on_cut]
    exact fun d => s (p.prop.1 (d.trans (C.unit_right _).symm))
  · rw [←ld_law,on_cut,on_cut,h]

theorem on_paths (p : C.Motion) {k : C.Levels} {x y : C.Space}
    (e : Relation.TransGen (C.Right k) y x) :
    Relation.TransGen (C.Right (C.onLevel p k)) (C.applyAt p.val y) (C.applyAt p.val x) := by
  induction e with
  | single h => exact .single (C.on_steps p h)
  | tail _ h ih => exact ih.tail (C.on_steps p h)

theorem act_mono (p : C.Motion) : StrictMono (C.actOn p) := by
  intro s t e
  obtain ⟨k,x,rfl⟩ := C.place_hits s
  obtain ⟨l,y,rfl⟩ := C.place_hits t
  rw [act_place,act_place,order_test]
  rcases (C.order_test _ _ _ _).mp e with h|⟨rfl,d⟩
  · exact .inl (C.level_mono p h)
  · exact .inr ⟨rfl,C.on_paths p d⟩

theorem left_ext {p q : C.Space} (e : ∀ x, C.applyAt p x = C.applyAt q x) : p = q := by
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
  have t := e (C.put i gen)
  rw [apply_put,apply_put,(C.put_inj _).eq_iff,gen_inj] at t
  rw [t]

theorem act_faithful : Function.Injective C.actOn := by
  intro p q e
  apply Subtype.ext
  apply C.left_ext
  intro x
  apply separated
  intro k
  have a := congrFun e (C.place k x)
  rw [act_place,act_place,place_eq] at a
  exact earlier_cut (C.level_up p k) a.2

theorem level_app (p q : C.Motion) (k : C.Levels) :
    C.onLevel (C.applyMotion p q) (C.onLevel p k) = C.onLevel p (C.onLevel q k) := by
  apply C.label_inj
  rw [on_label,on_label,on_label,on_label,ld_law C p.val q.val]
  rfl

theorem level_comp (p q : C.Motion) (k : C.Levels) :
    C.onLevel (C.composeMotion p q) k = C.onLevel p (C.onLevel q k) := by
  apply C.label_inj
  rw [on_label,on_label,on_label,←compose]
  rfl

theorem act_app (p q : C.Motion) (s : C.Slots) :
    C.actOn (C.applyMotion p q) (C.actOn p s) = C.actOn p (C.actOn q s) := by
  obtain ⟨k,x,rfl⟩ := C.place_hits s
  rw [act_place,act_place,act_place,act_place,level_app,ld_law C p.val q.val]
  rfl

theorem act_comp (p q : C.Motion) (s : C.Slots) :
    C.actOn (C.composeMotion p q) s = C.actOn p (C.actOn q s) := by
  obtain ⟨k,x,rfl⟩ := C.place_hits s
  rw [act_place,act_place,act_place,level_comp,←compose]
  rfl

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.act_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.act_mono
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.act_faithful
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.act_app
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.act_comp
