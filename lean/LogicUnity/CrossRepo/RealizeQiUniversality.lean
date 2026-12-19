import LogicUnity.CrossRepo.RealizeQiFactors

/-!
# Model independence of names, actions and equations of the compiler

The extension of the canonical LD algebra is initial among pointed
well-ordered models satisfying Laver's four laws. On its critical points
the unique map is exactly the increasing dyadic ladder. There is no
hypothesis on the number of other points of the target order.
-/

namespace LogicUnity.CrossRepo.RealizeQiUniversality
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppRibbonCopy
open RealizeQiSource RealizeAbstractTables RealizeLaverLists RealizeQiFactors
open RealizeQiComparison RealizeQiTrace RealizeClosedShifts RealizeDyadicSlots

variable (H : Leveled)

private theorem coe_prod (a b : Active H) :
    ((system H).app a b).val = RealizeDyadicApplication.query a.val b.val := rfl

private theorem coe_comp (a b : Active H) :
    ((compositions H).comp a b).val = a.val ∘ b.val := rfl

theorem laws : Laver (system H) (compositions H) where
  assoc := by
    intro a b c
    apply Subtype.ext
    simp only [coe_comp,Function.comp_assoc]
  left := by
    intro a b c
    apply Subtype.ext
    simp only [coe_prod,coe_comp]
    exact a.prop.1.comp_left b.prop.1 c.prop.1
  right := by
    intro a b c
    apply Subtype.ext
    simp only [coe_prod,coe_comp]
    exact a.prop.1.comp_right b.prop.1 c.prop.1
  braid := by
    intro a b
    apply Subtype.ext
    simp only [coe_prod,coe_comp]
    exact (a.prop.1.square b.prop.1).symm

noncomputable def initial := envelope (canonicalAlgebra H)

noncomputable def ops : ComposeLaws (initial H) := composition (canonicalAlgebra H)

noncomputable def root : (initial H).A := single (canonicalAlgebra H) (Quotient.mk termSetoid .gen)

noncomputable def build := eval (ops H) (root H)

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C)

noncomputable def realize : (initial H).A → E.A :=
  extend (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H) (interpret_dot E j H)

theorem eval_realize (w : Code) : realize H j L (build H w) = eval C j w := by
  induction w with
  | gen =>
    exact extend_single (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H)
      (interpret_dot E j H) (Quotient.mk termSetoid .gen)
  | app a b ia ib =>
    exact (extend_dot (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H)
      (interpret_dot E j H) (build H a) (build H b)).trans (congrArg₂ E.app ia ib)
  | comp a b ia ib =>
    exact (extend_comp (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H)
      (interpret_dot E j H) (build H a) (build H b)).trans (congrArg₂ C.comp ia ib)

theorem crit_realize (a : (initial H).A) :
    E.crit (realize H j L a) = gamma E j ((initial H).crit a) :=
  extend_crit (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H) (interpret_dot E j H)
    (strict E j).monotone (interpret_crit E j H) a

theorem act_realize (a : (initial H).A) (n : ℕ) :
    E.act (realize H j L a) (gamma E j n) = gamma E j ((initial H).act a n) :=
  extend_act (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H) (interpret_dot E j H)
    (interpret_act E j H) a n

theorem gen_term (a : LTerm) : build H (pure a) =
    single (canonicalAlgebra H) (Quotient.mk termSetoid a) := by
  induction a with
  | gen => rfl
  | dot a b ia ib =>
    change (initial H).app (build H (pure a)) (build H (pure b)) = _
    rw [ia,ib]
    rfl

theorem generated : Function.Surjective (build H) := by
  intro x
  change Extension (canonicalAlgebra H) at x
  induction x using RealizeLaverLists.induction with
  | base a =>
    change Canonical at a
    exact Quotient.inductionOn a (fun a => ⟨_,gen_term H a⟩)
  | step a b ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨.comp a b,rfl⟩

theorem injective : Function.Injective (realize H j L) := by
  intro a b e
  obtain ⟨a,rfl⟩ := generated H a
  obtain ⟨b,rfl⟩ := generated H b
  rw [eval_realize,eval_realize] at e
  exact test_sound (canonicalAlgebra H) (Quotient.mk termSetoid .gen)
    ((RealizeQiFactors.complete j L H a b).mp e)

include L in
theorem initiality :
    ∃! f : (initial H).A → E.A, f (root H) = j ∧
      (∀ a b, f ((initial H).app a b) = E.app (f a) (f b)) ∧
      (∀ a b, f ((ops H).comp a b) = C.comp (f a) (f b)) := by
  refine ⟨realize H j L,⟨eval_realize H j L .gen,
    extend_dot (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H) (interpret_dot E j H),
    extend_comp (E:=canonicalAlgebra H) L (RealizeAbstractTables.interpret E j H)
      (interpret_dot E j H)⟩,?_⟩
  rintro f ⟨base,p,q⟩
  funext x
  obtain ⟨w,rfl⟩ := generated H x
  rw [eval_realize]
  induction w with
  | gen => exact base
  | app a b ia ib => exact (p _ _).trans (congrArg₂ E.app ia ib)
  | comp a b ia ib => exact (q _ _).trans (congrArg₂ C.comp ia ib)

theorem eval_pure (a : LTerm) : eval C j (pure a) = term E j a := by
  induction a with
  | gen => rfl
  | dot a b ia ib => rw [RealizeQiComparison.pure,eval,ia,ib]; rfl

theorem slot_gamma (n : ℕ) : gamma (system H) (gen H) n = start n := by
  have e := slot_eq H (numeral n)
  rw [index_numeral,numeral,slotOf,wordAt,eval_pure] at e
  exact e

theorem computes_initial (w : Code) : (initial H).crit (build H w) = index H w := by
  apply start_mono.injective
  rw [← slot_gamma H,← crit_realize H (gen H) (laws H),eval_realize]
  exact slot_eq H w

include L in
theorem critical (w : Code) : E.crit (eval C j w) = gamma E j (index H w) := by
  rw [← eval_realize H j L,crit_realize,computes_initial]

include L in
theorem action (w : Code) (n : ℕ) :
    E.act (eval C j w) (gamma E j n) = gamma E j (index H (.app w (numeral n))) := by
  rw [← critical H j L,eval,E.crit_app,numeral,eval_pure]
  rfl

include L in
theorem pin_order (a b : Code) : pin C j a < pin C j b ↔ index H a < index H b := by
  rw [pin,pin,critical H j L,critical H j L,(strict E j).lt_iff_lt]

include L in
theorem pin_equal (a b : Code) : pin C j a = pin C j b ↔ index H a = index H b := by
  rw [pin,pin,critical H j L,critical H j L,(strict E j).injective.eq_iff]

include L H in
theorem equality (a b : Code) :
    eval C j a = eval C j b ↔ ∀ n, residue n a = residue n b := by
  rw [RealizeQiFactors.complete j L H,← RealizeQiFactors.complete (gen H) (laws H) H]
  exact RealizeQiComparison.ext H a b

end LogicUnity.CrossRepo.RealizeQiUniversality

#print axioms LogicUnity.CrossRepo.RealizeQiUniversality.laws
#print axioms LogicUnity.CrossRepo.RealizeQiUniversality.injective
#print axioms LogicUnity.CrossRepo.RealizeQiUniversality.initiality
#print axioms LogicUnity.CrossRepo.RealizeQiUniversality.critical
#print axioms LogicUnity.CrossRepo.RealizeQiUniversality.action
#print axioms LogicUnity.CrossRepo.RealizeQiUniversality.pin_order
#print axioms LogicUnity.CrossRepo.RealizeQiUniversality.equality
