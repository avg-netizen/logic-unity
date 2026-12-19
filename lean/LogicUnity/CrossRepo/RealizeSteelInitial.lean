import LogicUnity.CrossRepo.RealizeDirectSteel
import LogicUnity.CrossRepo.RealizeDirectResidual

/-!
# An unconditional Laver–Steel segment for a diagonal of regular maps

The well-founded levels form an initial segment. The first level lost
by all finite quotients still has its whole block in that segment.
Its order of restrictions is exactly the natural-number order.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

namespace Series
variable (C : Series)


theorem right_lift {k l : C.Levels} (b : k ≤ l) {y x : C.Space} (e : C.Right k y x) :
    C.Right l (C.cut k y) (C.cut k x) := by
  obtain ⟨a,z,h⟩ := e
  unfold Live at a
  refine ⟨?_,C.cut k z,?_⟩
  · rwa [Live,cut_min,min_eq_right b]
  · rwa [←cut_app,cut_min,cut_min,min_eq_right b]

theorem downward {k l : C.Levels} (b : k ≤ l) (t : WellFounded (C.Steel l)) :
    WellFounded (C.Steel k) :=
  (C.right_iff_steel k).mp (Subrelation.wf (fun {_ _} h => C.right_lift b h)
    (InvImage.wf (C.cut k) ((C.right_iff_steel l).mpr t)))

theorem visible_steel {k : C.Levels} (h : (Set.Iio k).Finite) :
    WellFounded (C.Steel k) := by
  have d := (C.visible _).mpr h
  rw [ne_eq,finite_kernel] at d
  push Not at d
  obtain ⟨g,a,b,e⟩ := d
  obtain ⟨n,t⟩ := a.finite_classification b
  have s : C.read n (C.label k) ≠ C.read n C.unit := mt (t _ _).mpr e
  have p (x : C.Space) (u : C.Live k x) : C.read n x ≠ 2^n := by
    have v : C.read n x ≠ C.read n C.unit := by
      intro m
      rcases (C.read_lawful n).fiber.mp m with rfl|⟨l,f,r⟩
      · exact u (C.cut_unit k)
      rcases le_total k l with w|w
      · exact u ((earlier_cut w r).trans (C.cut_unit k))
      · exact s ((C.read_lawful n).above w f)
    rw [read,read,completion_unit] at v
    exact v
  apply (C.right_iff_steel k).mp
  let f (x : C.Space) := 2^n - C.read n (C.cut k x)
  refine Subrelation.wf ?_ (measure f).wf
  intro y x r
  obtain ⟨u,z,t⟩ := r
  have v := p (C.cut k x) (by simpa only [Live,cut_min,min_self] using u)
  unfold read at v
  change f y < f x
  dsimp only [f,read]
  rw [t,cut_app,completion_preserves,app_at]
  have A := range (C.completion (C.cut k x)) n
  have B := range (C.completion (C.cut k z)) n
  have d := Proofs.III25.value_range A.1 A.2 B.1 B.2
  have := d.2.2 (lt_of_le_of_ne A.2 v)
  omega

namespace Diagonal
variable {C} (D : C.Diagonal)

theorem block_lt (x y : C.Space) :
    C.place D.firstInfinite y < C.place D.firstInfinite x ↔ D.residue y < D.residue x := by
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together x y
  rw [←D.one_level i,place_lt,D.residue_put,D.residue_put]
  have := (range x (D.indices i)).2
  have := (range y (D.indices i)).2
  omega

theorem first_wf : WellFounded (C.Steel D.firstInfinite) := by
  refine (C.right_iff_steel _).mp (Subrelation.wf ?_ (measure D.residue).wf)
  exact fun e => (D.block_lt _ _).mp (C.right_less e)

theorem initial (k : C.Levels) (b : k ≤ D.firstInfinite) : WellFounded (C.Steel k) :=
  C.downward b D.first_wf

noncomputable def blockOrder : Set.range (C.place D.firstInfinite) ≃o ℕ := by
  let f (t : Set.range (C.place D.firstInfinite)) := D.residue t.prop.choose
  have h (x : C.Space) : f ⟨C.place D.firstInfinite x,Set.mem_range_self _⟩ = D.residue x := by
    exact (D.residue_equal _ _).mpr ((C.place_same _ _ _).mp
      (Set.mem_range_self (f:=C.place D.firstInfinite) x).choose_spec)
  have a : StrictMono f := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    rw [h,h]
    exact (D.block_lt _ _).mp e
  refine StrictMono.orderIsoOfSurjective f a ?_
  intro n
  obtain ⟨x,rfl⟩ := D.residue_onto n
  exact ⟨_,h x⟩

end Diagonal

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.downward
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.visible_steel
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.block_lt
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.initial
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.blockOrder
