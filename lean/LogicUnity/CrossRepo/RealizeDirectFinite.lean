import LogicUnity.CrossRepo.RealizeDirectCongruences

/-!
# All finite quotients and the residual kernel

The algebraic limit maps into the inverse limit of the finite tables.
Every finite-index congruence is exactly one of the finite readings of
this map. Separation is equivalent to bounded forward index orbits.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

namespace Series
variable (C : Series)


theorem cone_exists : ∃! F : C.Space → Point, Preserves C.applyAt app F ∧
    ∀ i x, F (C.put i x) = Legs C.f i x :=
  C.colimit app (Legs C.f) (legs_compatible _) fun _ => ld _

noncomputable def completion := C.cone_exists.choose

theorem completion_put (i : ℕ) (x : Point) :
    C.completion (C.put i x) = app (infinity C.f i) x := C.cone_exists.choose_spec.1.2 i x

theorem completion_preserves : Preserves C.applyAt app C.completion :=
  C.cone_exists.choose_spec.1.1

theorem completion_product : Preserves C.product comp C.completion := by
  intro p q
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
  rw [product_put,completion_put,completion_put,completion_put,app_comp]

theorem completion_unit : C.completion C.unit = top := by rw [unit,completion_put,app_top]

noncomputable def read (n : ℕ) (p : C.Space) := (C.completion p).val n

theorem read_lawful (n : ℕ) : Lawful (C.read n) := by
  intro a b c d h k
  unfold read at *
  rw [completion_preserves,completion_preserves,app_at,app_at,h,k]

theorem read_finite (n : ℕ) : (Set.range (C.read n)).Finite := by
  apply (Set.finite_Iic (2^n)).subset
  rintro _ ⟨p,rfl⟩
  exact (range _ _).2

variable {C} {Y : Type*} {g : C.Space → Y}

theorem Lawful.finite_classification (h : Lawful g) (b : (Set.range g).Finite) :
    ∃ n, ∀ p q, g p = g q ↔ C.read n p = C.read n q := by
  have c := C.consistent.compose g
  have e : (⋃ i, Set.range (g ∘ C.put i)).Finite :=
    b.subset (Set.iUnion_subset (fun i => Set.range_comp_subset_range ..))
  obtain ⟨u,a,v,l⟩ := c.stabilizes h.restrict e
  have t (p : C.Space) : u (C.completion p) = g p := by
    obtain ⟨i,x,rfl⟩ := C.covered p
    rw [completion_put]
    exact c.factor a v l i x
  rcases a.quotient with d|⟨n,z,_⟩
  · have w : Function.Injective (u ∘ edge) := d.comp (fun _ _ m => edge_inj.mp m)
    exact False.elim ((Set.infinite_range_of_injective w) (v.subset (Set.range_comp_subset_range ..)))
  exact ⟨n,fun p q => by rw [←t p,←t q];exact z _ _⟩

variable (C)

theorem finite_kernel (p q : C.Space) :
    C.completion p = C.completion q ↔
      ∀ g : C.Space → ℕ, Lawful g → (Set.range g).Finite → g p = g q := by
  constructor
  · intro e g h b
    obtain ⟨n,t⟩ := h.finite_classification b
    exact (t _ _).mpr (congrArg (fun x : Point => x.val n) e)
  · exact fun h => RealizeLaverLimit.ext _ _ fun n =>
      h _ (C.read_lawful n) (C.read_finite n)

theorem faithful_iff : Function.Injective C.completion ↔ Bounded C.f := by
  constructor
  · intro h
    rw [bounded_iff,regular_iff_app_inj]
    intro x y e
    apply C.put_inj 0
    apply h
    rwa [completion_put,completion_put]
  · intro h p q e
    obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
    rw [completion_put,completion_put] at e
    have r := (bounded_iff C.f).mp h
    rw [←(infinity_cone C.f).along 0 i,zero_add,regular_comp] at r
    exact congrArg _ (r.1.app_inj e)

def ResiduallyFinite :=
  ∀ p q : C.Space, p ≠ q → ∃ g : C.Space → ℕ, Lawful g ∧ (Set.range g).Finite ∧ g p ≠ g q

theorem residual_iff : C.ResiduallyFinite ↔ Bounded C.f := by
  rw [←C.faithful_iff]
  constructor
  · intro h p q e
    by_contra d
    obtain ⟨g,l,b,t⟩ := h p q d
    exact t ((C.finite_kernel p q).mp e g l b)
  · intro h p q d
    by_contra! w
    exact d (h ((C.finite_kernel p q).mpr w))

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.completion_product
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Lawful.finite_classification
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.finite_kernel
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.faithful_iff
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.residual_iff
