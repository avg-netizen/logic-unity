import LogicUnity.CrossRepo.RealizeLimitCocones

/-!
# Finite readings of arbitrary application diagrams

A compatible family of maps to a finite target eventually stops
changing, even if we assume only that each kernel is an application
congruence. This is stronger than stabilization of each fixed input.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Proofs.III25 Filter Topology

abbrev Bonds (f : ℕ → Point) := fun i => app (f i)
noncomputable abbrev Legs (f : ℕ → Point) := fun i => app (infinity f i)

variable {f : ℕ → Point} {Y : Type*} {g : ℕ → Point → Y}

theorem Compatible.compose {Z : Type*} (c : Compatible (Bonds f) g) (h : Y → Z) :
    Compatible (Bonds f) (fun i => h ∘ g i) :=
  fun i x => congrArg h (c i x)

theorem Compatible.nested (c : Compatible (Bonds f) g) :
    Monotone fun i => Set.range (g i) := by
  intro i j l y e
  obtain ⟨x,rfl⟩ := e
  obtain ⟨z,h,_⟩ := c.push c l x
  exact ⟨z,h⟩

theorem Compatible.advance (c : Compatible (Bonds f) g) (s i : ℕ) (x : Point) :
    g (s+i) (app (forward f s i) x) = g s x := by
  induction i with
  | zero => rw [forward,top_app,add_zero]
  | succ i ih =>
    rw [forward,comp_app,←add_assoc]
    exact (c _ _).trans ih

theorem app_level_of_gen {x y : Point} {n : ℕ}
    (e : (app x y).val n = gen.val n) : x.val n = 2^n := by
  obtain ⟨a,b⟩ := range x n
  by_contra p
  have v := (value_range a b (range y n).1 (range y n).2).2.2 (lt_of_le_of_ne b p)
  exact (lt_irrefl (1 : ℕ)) ((show 1 ≤ x.val n from a).trans_lt (v.trans_eq e))

theorem Respects.constant_of_gen {q : Point → Y} (r : Respects q) {x y : Point}
    (e : q (app x y) = q gen) : ∀ z, q (app x z) = q z := by
  rcases r.quotient with inj|⟨n,h,_⟩
  · have t : x = top := ext _ _ (fun _ => app_level_of_gen (by rw [inj e]))
    simp [t]
  · have a := app_level_of_gen ((h _ _).mp e)
    intro z
    apply (h _ _).mpr
    rw [app_at,a,(value_source _).top (range z n).1 (range z n).2]

theorem Compatible.stabilizes (c : Compatible (Bonds f) g)
    (r : ∀ i, Respects (g i)) (b : (⋃ i, Set.range (g i)).Finite) :
    ∃ q : Point → Y, Respects q ∧ (Set.range q).Finite ∧ ∀ᶠ i in atTop, g i = q := by
  have a : ∀ᶠ i in atTop, ∀ y ∈ (⋃ t, Set.range (g t)), y ∈ Set.range (g i) := by
    apply (eventually_all_finite b).mpr
    intro y m
    obtain ⟨j,h⟩ := Set.mem_iUnion.mp m
    exact (eventually_ge_atTop j).mono fun i l => c.nested l h
  obtain ⟨i,h⟩ := a.exists
  refine ⟨g i,r i,b.subset (Set.subset_iUnion (fun j => Set.range (g j)) i),?_⟩
  filter_upwards [eventually_ge_atTop i] with j l
  have v : g j gen ∈ Set.range (g i) := h _ (Set.mem_iUnion.mpr ⟨j,_,rfl⟩)
  obtain ⟨y,e⟩ := v
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  have p := (r _).constant_of_gen ((c.advance i t y).trans e)
  exact funext fun z => (p z).symm.trans (c.advance i t z)

theorem Compatible.factor (c : Compatible (Bonds f) g)
    {q : Point → Y} (r : Respects q) (b : (Set.range q).Finite)
    (t : ∀ᶠ i in atTop, g i = q) (s : ℕ) (x : Point) : q (Legs f s x) = g s x := by
  obtain ⟨k,w⟩ := r.finite_iff.mp b
  obtain ⟨i,p,l,z⟩ := (t.and ((eventually_ge_atTop s).and
    (tends_iff_reads.mp (infinity_tends f s) k))).exists
  have e := c.advance s (i-s) x
  rw [Nat.add_sub_of_le l,p] at e
  refine (w ?_).trans e
  dsimp only [Legs]
  rw [app_at,app_at,z]

theorem legs_compatible (f : ℕ → Point) : Compatible (Bonds f) (Legs f) := by
  intro i x
  dsimp only [Legs,Bonds]
  rw [←comp_app,infinity_cone f i]

theorem cutoff_leg (f : ℕ → Point) (i : ℕ) :
    comp (cutoff f) (infinity f i) = infinity f i :=
  (infinity_cone f).factor le_rfl (infinity_tends f) i

theorem through_cutoff (f : ℕ → Point) (i : ℕ) (x : Point) :
    app (cutoff f) (Legs f i x) = Legs f i x := by
  dsimp only [Legs]
  rw [←comp_app,cutoff_leg]

theorem legs_tend (f : ℕ → Point) (x : Point) :
    Tendsto (fun i => Legs f i x) atTop (𝓝 (app (cutoff f) x)) :=
  cont_app.continuousAt.tendsto.comp ((infinity_cone f).tends.prodMk_nhds tendsto_const_nhds)

theorem Compatible.boundary (c : Compatible (Bonds f) g)
    {q : Point → Y} (r : Respects q) (b : (Set.range q).Finite)
    (t : ∀ᶠ i in atTop, g i = q) (x : Point) : q (app (cutoff f) x) = q x := by
  obtain ⟨k,w⟩ := r.finite_iff.mp b
  obtain ⟨i,h,e⟩ := (t.and (tends_iff_reads.mp (legs_tend f x) k)).exists
  exact (w e.symm).trans ((c.factor r b t i x).trans (congrFun h x))

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Compatible.stabilizes
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Compatible.factor
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.cutoff_leg
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Compatible.boundary
