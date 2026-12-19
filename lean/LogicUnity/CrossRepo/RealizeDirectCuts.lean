import LogicUnity.CrossRepo.RealizeDirectLevels

/-!
# Intrinsic cuts and first differences

Every pair of distinct points agrees up to a unique last critical
level. Every congruence that identifies the pair must identify that
level's label with the unit, and conversely.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit
namespace Series
variable (C : Series)


noncomputable def cut (k : C.Levels) := C.applyAt (C.label k)

theorem cut_put (i k : ℕ) (x : Point) :
    C.cut (C.atLevel i k) (C.put i x) = C.put i (app (edge k) x) := by
  rw [cut,label_at,apply_put]

theorem cut_test (i k : ℕ) (x y : Point) :
    C.cut (C.atLevel i k) (C.put i x) = C.cut (C.atLevel i k) (C.put i y) ↔
      x.val k = y.val k := by
  rw [cut_put,cut_put,(C.put_inj _).eq_iff,edge_test]

theorem cut_unit (k : C.Levels) : C.cut k C.unit = C.unit := C.unit_right _

theorem cut_min (k l : C.Levels) (p : C.Space) :
    C.cut k (C.cut l p) = C.cut (min k l) p := by
  obtain ⟨i,a,b,rfl,rfl⟩ := C.levels_together k l
  have e : min (C.atLevel i a) (C.atLevel i b) = C.atLevel i (min a b) :=
    ((leg_mono C.steps i).monotone.map_min).symm
  rw [e,cut,cut,cut,←compose,label_at,label_at,label_at,product_put,edge_comp]

theorem cut_app (k : C.Levels) (p q : C.Space) :
    C.cut k (C.applyAt p q) = C.applyAt (C.cut k p) (C.cut k q) := C.ld_law _ _ _

theorem app_product (r p q : C.Space) :
    C.applyAt r (C.product p q) = C.product (C.applyAt r p) (C.applyAt r q) := by
  obtain ⟨i,x,y,z,rfl,rfl,rfl⟩ := C.three r p q
  simp only [apply_put,product_put,app_comp]

theorem cut_product (k : C.Levels) (p q : C.Space) :
    C.cut k (C.product p q) = C.product (C.cut k p) (C.cut k q) := C.app_product _ _ _

variable {C} {k l : C.Levels} {p q : C.Space} {Y : Type*}

theorem earlier_cut (h : k ≤ l) (e : C.cut l p = C.cut l q) :
    C.cut k p = C.cut k q := by
  simpa only [cut_min,min_eq_left h] using congrArg (C.cut k) e

def Lawful (f : C.Space → Y) :=
  ∀ ⦃a b c d⦄, f a = f b → f c = f d → f (C.applyAt a c) = f (C.applyAt b d)

theorem Lawful.restrict {f : C.Space → Y} (h : Lawful f) (i : ℕ) :
    Respects (fun x => f (C.put i x)) := by
  intro a b c d e r
  dsimp only
  rw [←apply_put,←apply_put]
  exact h e r

theorem Lawful.boundary {f : C.Space → Y} (h : Lawful f) (i n : ℕ) (x y : Point)
    (a : x.val n = y.val n) (b : x.val (n+1) ≠ y.val (n+1)) :
    f (C.put i x) = f (C.put i y) ↔ f (C.label (C.atLevel i n)) = f C.unit := by
  rw [label_at,←C.put_top i]
  have t := h.restrict i
  exact ⟨fun e => t.through_iff.mp (t.collapse e a b),fun e => (t.through_iff.mpr e) a⟩

theorem lawful_cut (k : C.Levels) : Lawful (C.cut k) := by
  intro a b c d e f
  rw [cut_app,cut_app,e,f]

theorem interval (i n : ℕ) (x y : Point)
    (a : x.val n = y.val n) (b : x.val (n+1) ≠ y.val (n+1)) (l : C.Levels) :
    C.cut l (C.put i x) = C.cut l (C.put i y) ↔ l ≤ C.atLevel i n := by
  rw [(lawful_cut l).boundary i n x y a b,cut_unit]
  exact C.compare_labels _ _

theorem last_level (d : p ≠ q) :
    ∃! k, ∀ l, C.cut l p = C.cut l q ↔ l ≤ k := by
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
  obtain ⟨n,a,b⟩ := first_difference (mt (congrArg (C.put i)) d)
  have t := interval (C:=C) i n x y a b
  refine ⟨_,t,fun k h => le_antisymm ?_ ?_⟩
  · exact (t k).mp ((h k).mpr le_rfl)
  · exact (h _).mp ((t _).mpr le_rfl)

theorem separated (e : ∀ k, C.cut k p = C.cut k q) : p = q := by
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
  exact congrArg _ (RealizeLaverLimit.ext _ _ (fun k => (C.cut_test _ _ _ _).mp (e (C.atLevel i k))))

theorem Lawful.fiber {f : C.Space → Y} (h : Lawful f) :
    f p = f q ↔ p = q ∨ ∃ k, f (C.label k) = f C.unit ∧ C.cut k p = C.cut k q := by
  constructor
  · intro e
    by_cases d : p = q
    · exact .inl d
    obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
    obtain ⟨n,a,b⟩ := first_difference (mt (congrArg (C.put i)) d)
    exact .inr ⟨_,(h.boundary i n x y a b).mp e,(C.cut_test _ _ _ _).mpr a⟩
  · rintro (rfl|⟨k,e,a⟩)
    · rfl
    have t (u : C.Space) : f (C.cut k u) = f u := by
      rw [cut,h e (rfl : f u = f u),unit_left]
    exact (t p).symm.trans ((congrArg f a).trans (t q))

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.cut_test
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.cut_min
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.cut_product
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.interval
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.last_level
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.separated
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Lawful.fiber
