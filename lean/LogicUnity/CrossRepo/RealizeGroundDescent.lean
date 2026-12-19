import LogicUnity.CrossRepo.RealizeHullGround

/-!
# Recovering the entire application algebra on the index order

Every single ground-unary homomorphism with a critical point must move a
seed at that point. The algebra descends with the original application
and composition operations, preserving each measure label.
-/

namespace LogicUnity.CrossRepo.RealizeGround

open LogicUnity.TrackA AppRibbonCopy LaverFBridge RealizeAbstractTables
open RealizeLaverLists SubtleOmega MixedIter FactLogic LaverDoughertyJech

universe u v w t
variable {Ω : Type u} [LinearOrder Ω]
  {I : Type v} [LinearOrder I] {S : I → NormalMeasure Ω}
  {Y : Type t} [LinearOrder Y] [WellFoundedLT Y] (e : Y ≃o Ult S)
  (E : EmbeddingAlgebra.{t,w} Y)

noncomputable def mark (i : I) := e.symm (seed S i)

omit [WellFoundedLT Y] in
theorem increasing : StrictMono (mark e) := e.symm.strictMono.comp (seed_increasing S)

def Respects (f : Y → Y) := Commutes S S (e ∘ f ∘ e.symm)

def Compatible := ∀ a, Respects e (E.act a)

variable {E e}

omit [WellFoundedLT Y] in
theorem first_mark {f : Y → Y} {p : Y} (r : Respects e f)
    (low : ∀ y < p, f y = y) (high : p < f p) : p ∈ Set.range (mark e) := by
  by_contra n
  have u : (e ∘ f ∘ e.symm) (e p) = id (e p) := by
    apply Commutes.unique_at r (show Commutes S S id from fun _ _ => rfl)
    intro i hi
    have d : seed S i ≤ e p := le_of_not_gt fun l =>
      lt_irrefl _ ((lt_seed_iff S _ i).mp l i hi)
    have z : mark e i ≤ p := by
      unfold mark
      exact e.symm_apply_le.mpr d
    have l : mark e i < p := z.lt_of_ne fun t => n ⟨i,t⟩
    change e (f (mark e i)) = seed S i
    rw [low _ l,mark,OrderIso.apply_symm_apply]
  simp only [Function.comp_apply,OrderIso.symm_apply_apply,id_eq,e.injective.eq_iff] at u
  exact high.ne u.symm

namespace Compatible
variable (h : Compatible e E)

include h in
theorem crit_mark (a : E.A) : E.crit a ∈ Set.range (mark e) :=
  first_mark (h a) (E.crit_fix a) (E.crit_lt a)

noncomputable def slot (a : E.A) : I := (h.crit_mark a).choose

noncomputable def atIndex (a : E.A) : Labelled S S :=
  (unaryEquiv S S).symm ⟨_,h a⟩

noncomputable def run (a : E.A) (i : I) := (h.atIndex a).val i

theorem labels (a : E.A) (i : I) : S (h.run a i) = S i := (h.atIndex a).prop i

theorem maps (a : E.A) :
    (induced S S (h.atIndex a)).val = e ∘ E.act a ∘ e.symm :=
  congrArg Subtype.val ((unaryEquiv S S).apply_symm_apply ⟨_,h a⟩)

theorem move (a : E.A) (i : I) : mark e (h.run a i) = E.act a (mark e i) := by
  have q := induced_seed S S (h.atIndex a) i
  rw [h.maps] at q
  exact e.symm_apply_eq.mpr q.symm

theorem point (a : E.A) : mark e (h.slot a) = E.crit a := (h.crit_mark a).choose_spec

variable [WellFoundedLT I]

noncomputable def down : EmbeddingAlgebra.{v,w} I where
  A := E.A
  app := E.app
  act := h.run
  crit := h.slot
  ld := E.ld
  act_strictMono a := (h.atIndex a).val.strictMono
  crit_lt a := by
    apply (increasing e).lt_iff_lt.mp
    rw [h.move,h.point]
    exact E.crit_lt a
  crit_fix := by
    intro a i l
    apply (increasing e).injective
    rw [h.move,E.crit_fix]
    rw [←h.point]
    exact increasing e l
  crit_app := by
    intro a b
    apply (increasing e).injective
    rw [h.move,h.point,h.point,E.crit_app]
  act_app := by
    intro a b i
    apply (increasing e).injective
    rw [h.move,h.move,h.move,h.move,E.act_app]

noncomputable def composition (C : ComposeLaws E) : ComposeLaws h.down where
  comp := C.comp
  act_comp := by
    intro a b i
    apply (increasing e).injective
    change mark e (h.run (C.comp a b) i) = mark e (h.run a (h.run b i))
    rw [h.move,h.move,h.move,C.act_comp]
  crit_comp := by
    intro a b
    apply (increasing e).injective
    change mark e (h.slot (C.comp a b)) = mark e (min (h.slot a) (h.slot b))
    rw [(increasing e).monotone.map_min,h.point,h.point,h.point,C.crit_comp]

theorem laws (C : ComposeLaws E) : Laver h.down (h.composition C) ↔ Laver E C :=
  ⟨fun a => ⟨a.assoc,a.left,a.right,a.braid⟩,fun a => ⟨a.assoc,a.left,a.right,a.braid⟩⟩

theorem exact (a b : E.A) : E.act a = E.act b ↔ h.down.act a = h.down.act b := by
  refine ⟨fun q => funext fun i => (increasing e).injective ?_,fun q => ?_⟩
  · exact (h.move a i).trans ((congrFun q _).trans (h.move b i).symm)
  have m : h.atIndex a = h.atIndex b := Subtype.ext (DFunLike.ext _ _ (congrFun q))
  have r := (h.maps a).symm.trans ((congrArg (fun x => (induced S S x).val) m).trans (h.maps b))
  funext y
  have s := congrFun r (e y)
  simpa only [Function.comp_apply,OrderIso.symm_apply_apply,e.injective.eq_iff] using s

end Compatible

end LogicUnity.CrossRepo.RealizeGround

#print axioms LogicUnity.CrossRepo.RealizeGround.first_mark
#print axioms LogicUnity.CrossRepo.RealizeGround.Compatible.maps
#print axioms LogicUnity.CrossRepo.RealizeGround.Compatible.labels
#print axioms LogicUnity.CrossRepo.RealizeGround.Compatible.down
#print axioms LogicUnity.CrossRepo.RealizeGround.Compatible.composition
#print axioms LogicUnity.CrossRepo.RealizeGround.Compatible.laws
#print axioms LogicUnity.CrossRepo.RealizeGround.Compatible.exact
