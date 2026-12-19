import LogicUnity.CrossRepo.RealizeDirect

/-!
# Recovering the critical order from application in the algebraic limit

The nonunit points with self-application equal to the unit are exactly
the critical labels. Application alone reads their order.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit

theorem common {A B X Y : Type*} {d : ℕ → A → A} {e : ℕ → B → B}
    {l : ℕ → A → X} {r : ℕ → B → Y}
    (a : Compatible d l) (b : Compatible e r) (i j : ℕ) (x : A) (y : B) :
    ∃ m u v, l m u = l i x ∧ r m v = r j y := by
  obtain ⟨u,h,_⟩ := a.push a (le_max_left i j) x
  obtain ⟨v,k,_⟩ := b.push b (le_max_right i j) y
  exact ⟨_,u,v,h,k⟩

theorem edge_image {x : Point} (r : Regular x) (k : ℕ) :
    app x (edge k) = edge (image r k) := by
  have t : At (app x (edge k)) (image r k) :=
    fun n => ((edge_at k).app_top x n).trans (image_spec r k n).symm
  exact finite_unique t (edge_at _) (idem_app _ _ (idem_edge _)) (idem_edge _)

namespace Series
variable (C : Series)


noncomputable def steps (i : ℕ) : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono _ (image_mono (C.reg i))
abbrev Levels := Limit C.steps
noncomputable def atLevel := leg C.steps

theorem level_put (k : C.Levels) (p : C.Space) :
    ∃ i j x, C.atLevel i j = k ∧ C.put i x = p := by
  obtain ⟨i,j,rfl⟩ := full _ k
  obtain ⟨m,x,rfl⟩ := C.covered p
  exact common (compatible _) C.consistent i m j x

theorem level_two (k : C.Levels) (p q : C.Space) :
    ∃ i j x y, C.atLevel i j = k ∧ C.put i x = p ∧ C.put i y = q := by
  obtain ⟨i,j,rfl⟩ := full _ k
  obtain ⟨m,x,y,rfl,rfl⟩ := C.together p q
  obtain ⟨a,h,_⟩ := (compatible C.steps).push (compatible _) (le_max_left i m) j
  obtain ⟨u,s,_⟩ := C.consistent.push C.consistent (le_max_right i m) x
  obtain ⟨v,t,_⟩ := C.consistent.push C.consistent (le_max_right i m) y
  exact ⟨_,a,u,v,h,s,t⟩

theorem levels_together (k l : C.Levels) : ∃ i j m, C.atLevel i j = k ∧ C.atLevel i m = l := by
  obtain ⟨i,j,rfl⟩ := full _ k
  obtain ⟨a,b,rfl⟩ := full _ l
  exact common (compatible _) (compatible _) i a j b

theorem label_exists : ∃! E : C.Levels → C.Space, ∀ i k, E (C.atLevel i k) = C.put i (edge k) := by
  refine (compatible C.steps).colimit (fun i => (leg_mono _ i).injective) (full _)
    (fun i k => C.put i (edge k)) ?_
  intro i k
  change C.put (i+1) (edge (image (C.reg i) k)) = _
  rw [←edge_image]
  exact C.consistent i _

noncomputable def label := C.label_exists.choose

@[simp] theorem label_at (i k : ℕ) :
    C.label (C.atLevel i k) = C.put i (edge k) := C.label_exists.choose_spec.1 i k

theorem distinct (k : C.Levels) : C.label k ≠ C.unit := by
  obtain ⟨i,k,rfl⟩ := full _ k
  exact fun e => (edge_at k).ne ((C.put_unit i _).mp ((C.label_at i k).symm.trans e))

theorem label_inj : Function.Injective C.label := by
  intro k l e
  obtain ⟨i,x,y,rfl,rfl⟩ := C.levels_together k l
  rw [label_at,label_at] at e
  exact congrArg _ (edge_inj.mp (C.put_inj i e))

theorem ld_law (p q r : C.Space) :
    C.applyAt p (C.applyAt q r) = C.applyAt (C.applyAt p q) (C.applyAt p r) := by
  obtain ⟨i,x,y,z,rfl,rfl,rfl⟩ := C.three p q r
  simp only [apply_put]
  rw [ld]

theorem compose (p q r : C.Space) :
    C.applyAt (C.product p q) r = C.applyAt p (C.applyAt q r) := by
  obtain ⟨i,x,y,z,rfl,rfl,rfl⟩ := C.three p q r
  simp only [apply_put,product_put,comp_app]

theorem unit_left (p : C.Space) : C.applyAt C.unit p = p := by
  obtain ⟨i,x,rfl⟩ := C.covered p
  rw [←C.put_top i,apply_put,top_app]

theorem unit_right (p : C.Space) : C.applyAt p C.unit = C.unit := by
  obtain ⟨i,x,rfl⟩ := C.covered p
  rw [←C.put_top i,apply_put,app_top]

theorem unit_unique (e : C.Space) : (∀ p, C.applyAt e p = p) ↔ e = C.unit := by
  refine ⟨fun h => ?_,fun t => t.symm ▸ C.unit_left⟩
  obtain ⟨i,x,rfl⟩ := C.covered e
  have a := h (C.put i gen)
  rw [apply_put] at a
  exact (C.put_unit _ _).mpr ((gen_inj _ _).mp ((C.put_inj i a).trans (top_app _).symm))

theorem idempotent (p : C.Space) : C.product p p = p ↔ C.applyAt p p = C.unit := by
  obtain ⟨i,x,rfl⟩ := C.covered p
  rw [product_put,apply_put,put_unit,(C.put_inj i).eq_iff]
  exact idem_iff x

theorem recover (p : C.Space) :
    p ≠ C.unit ∧ C.applyAt p p = C.unit ↔ ∃! k, C.label k = p := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨i,x,rfl⟩ := C.covered p
    rw [apply_put,put_unit,←idem_iff,idempotents] at h
    obtain ⟨k,rfl⟩ := h.resolve_left (mt (C.put_unit _ _).mpr n)
    exact ⟨_,C.label_at i k,fun m t => C.label_inj (t.trans (C.label_at i k).symm)⟩
  · rintro ⟨k,rfl,_⟩
    refine ⟨C.distinct k,(C.idempotent _).mp ?_⟩
    obtain ⟨i,k,rfl⟩ := full _ k
    change C.product (C.label (C.atLevel i k)) (C.label (C.atLevel i k)) = C.label (C.atLevel i k)
    rw [label_at,product_put,(C.put_inj _).eq_iff]
    exact idem_edge k

theorem compare_labels (k l : C.Levels) :
    C.applyAt (C.label k) (C.label l) = C.unit ↔ k ≤ l := by
  obtain ⟨i,a,b,rfl,rfl⟩ := C.levels_together k l
  rw [label_at,label_at,apply_put,put_unit,edge_app,atLevel,leg_le]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (edge_at _).ne (by assumption)

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.label_inj
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.ld_law
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.unit_unique
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.idempotent
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.recover
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.compare_labels
