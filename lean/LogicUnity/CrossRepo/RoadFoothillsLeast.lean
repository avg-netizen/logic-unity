import LogicUnity.CrossRepo.RoadFoothillsFewMinimal

/-!
# Least endomorphisms and least copies

`X` is a well-order with relations `R a`, each with finitely many places; an endomorphism is a
strictly increasing map that keeps all `R a`.

* `least_iff_inf`: there is a least endomorphism above each map that has one above it, if and only if
  minima of two endomorphisms are endomorphisms. Lower bounds at finitely many places are enough
  (`finite_bounds`).
* `inf_of_up`: this holds if each `R a` contains `y ⊓ z` whenever it contains `x ≤ y`, `x ≤ z`, `y`
  and `z`. Closure under medians implies this condition (`up_of_median`), because the identity is
  the least endomorphism.
* `copies_iff`: for *finite* tuples in place of whole maps there is an exact condition, which looks at
  one tuple of one relation at a time. `copiesUp_iff`: the same for copies above the tuple.

General facts about well-ordered structures; nothing here is about tapes.
-/

namespace LogicUnity.CrossRepo.RoadFoothills

open Set

section whole
variable {X A : Type*} [LinearOrder X] [WellFoundedLT X] {ι : A → Type*} [∀ a, Finite (ι a)]
  {R : ∀ a, Set (ι a → X)}

omit [WellFoundedLT X] in
/-- A map all of whose finite parts are parts of endomorphisms is one. -/
theorem endo_of_local {g : X → X} (h : ∀ s : Finset X, ∃ f ∈ Endo R, ∀ x ∈ s, f x = g x) :
    g ∈ Endo R := by
  classical
  refine ⟨fun x y l => ?_, fun a x hx => ?_⟩
  · obtain ⟨f, hf, e⟩ := h {x, y}
    rw [← e x (by simp), ← e y (by simp)]; exact hf.1 l
  · cases nonempty_fintype (ι a)
    obtain ⟨f, hf, e⟩ := h (Finset.univ.image x)
    have : (fun i => g (x i)) = fun i => f (x i) := funext fun i => (e _ (by simp)).symm
    rw [this]; exact hf.2 a x hx

omit [WellFoundedLT X] in
/-- Bounds at finitely many places are enough. -/
theorem finite_bounds
    (h : ∀ (s : Finset X) (c : X → X), (∃ f ∈ Endo R, ∀ x ∈ s, c x ≤ f x) →
      ∃ f, IsLeast {f | f ∈ Endo R ∧ ∀ x ∈ s, c x ≤ f x} f)
    {f g : X → X} (hf : f ∈ Endo R) (hg : g ∈ Endo R) : f ⊓ g ∈ Endo R := by
  refine endo_of_local fun s => ?_
  obtain ⟨m, ⟨hm, lo⟩, le⟩ := h s (f ⊓ g) ⟨f, hf, fun x _ => inf_le_left⟩
  exact ⟨m, hm, fun x hx => le_antisymm
    (le_inf (le ⟨hf, fun x _ => inf_le_left⟩ x) (le ⟨hg, fun x _ => inf_le_right⟩ x)) (lo x hx)⟩

/-- The least one of a family of endomorphisms closed under minima. -/
theorem least_of_inf (cl : ∀ f ∈ Endo R, ∀ g ∈ Endo R, f ⊓ g ∈ Endo R) (s : Set X) (c : X → X)
    (ne : ∃ f ∈ Endo R, ∀ x ∈ s, c x ≤ f x) :
    ∃ f, IsLeast {f | f ∈ Endo R ∧ ∀ x ∈ s, c x ≤ f x} f := by
  classical
  let M := {f | f ∈ Endo R ∧ ∀ x ∈ s, c x ≤ f x}
  have nx : ∀ x, ∃ m, m ∈ (fun f : X → X => f x) '' M ∧ ∀ f ∈ M, m ≤ f x := fun x => by
    obtain ⟨f, hf⟩ := ne
    obtain ⟨m, hm, l⟩ := WellFounded.has_min (wellFounded_lt (α := X))
      ((fun f : X → X => f x) '' M) ⟨_, f, hf, rfl⟩
    exact ⟨m, hm, fun f hf => not_lt.mp (l _ ⟨f, hf, rfl⟩)⟩
  choose g ga gl using nx
  have loc : ∀ t : Finset X, ∃ f ∈ M, ∀ x ∈ t, f x = g x := fun t => by
    induction t using Finset.induction_on with
    | empty => obtain ⟨f, hf⟩ := ne; exact ⟨f, hf, by simp⟩
    | insert y t _ ih =>
      obtain ⟨f, hf, e⟩ := ih
      obtain ⟨h, hh, e'⟩ := ga y
      have hm : f ⊓ h ∈ M := ⟨cl f hf.1 h hh.1, fun x hx => le_inf (hf.2 x hx) (hh.2 x hx)⟩
      refine ⟨f ⊓ h, hm, fun x hx => ((gl x _ hm).antisymm ?_).symm⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact inf_le_right.trans_eq e'
      · exact inf_le_left.trans_eq (e x hx)
  refine ⟨g, ⟨endo_of_local fun t => ?_, fun x hx => ?_⟩, fun f hf x => gl x f hf⟩
  · obtain ⟨f, hf, e⟩ := loc t; exact ⟨f, hf.1, e⟩
  · obtain ⟨f, hf, e⟩ := loc {x}
    rw [← e x (by simp)]; exact hf.2 x hx

/-- Exact condition for whole maps. -/
theorem least_iff_inf :
    (∀ c : X → X, (∃ f ∈ Endo R, c ≤ f) → ∃ f, IsLeast {f | f ∈ Endo R ∧ c ≤ f} f) ↔
      ∀ f ∈ Endo R, ∀ g ∈ Endo R, f ⊓ g ∈ Endo R := by
  constructor
  · intro h f hf g hg
    obtain ⟨m, ⟨hm, lo⟩, le⟩ := h (f ⊓ g) ⟨f, hf, inf_le_left⟩
    rwa [(le_inf (le ⟨hf, inf_le_left⟩) (le ⟨hg, inf_le_right⟩)).antisymm lo] at hm
  · intro h c ne
    have := least_of_inf h univ c (by simpa [Pi.le_def] using ne)
    simpa [Pi.le_def] using this

/-- `R` is closed under minima of two members that lie above a third one. -/
def Up {κ : Type*} (S : Set (κ → X)) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≤ y → x ≤ z → y ⊓ z ∈ S

omit [WellFoundedLT X] in
theorem up_of_median {κ : Type*} {S : Set (κ → X)}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z) ∈ S) : Up S := by
  intro x hx y hy z hz xy xz
  have := h x hx y hy z hz
  rwa [inf_eq_left.mpr xy, inf_eq_left.mpr xz, sup_eq_right.mpr (le_inf xy xz),
    sup_eq_left.mpr (le_inf xy xz)] at this

theorem id_le {f : X → X} (hf : StrictMono f) (x : X) : x ≤ f x := hf.le_apply

omit [∀ a, Finite (ι a)] in
/-- The identity lies below all endomorphisms, so the weaker closure is enough. -/
theorem inf_of_up (h : ∀ a, Up (R a)) : ∀ f ∈ Endo R, ∀ g ∈ Endo R, f ⊓ g ∈ Endo R :=
  fun _ hf _ hg => ⟨fun _ _ l => min_lt_min (hf.1 l) (hg.1 l), fun a x hx =>
    h a x hx _ (hf.2 a x hx) _ (hg.2 a x hx) (fun _ => id_le hf.1 _) (fun _ => id_le hg.1 _)⟩

end whole

section finite
variable {X A : Type*} [LinearOrder X] {ι : A → Type} {R : ∀ a, Set (ι a → X)}

/-- `y` is a copy of `x`: the same order, and all relations between members of `x` are kept. -/
def Copy (R : ∀ a, Set (ι a → X)) {κ : Type} (x y : κ → X) : Prop :=
  (∀ i j, x i < x j → y i < y j) ∧ (∀ i j, x i = x j → y i = y j) ∧
    ∀ a (p : ι a → κ), x ∘ p ∈ R a → y ∘ p ∈ R a

theorem Copy.comp {κ μ : Type} {x y : κ → X} (h : Copy R x y) (p : μ → κ) :
    Copy R (x ∘ p) (y ∘ p) :=
  ⟨fun _ _ l => h.1 _ _ l, fun _ _ l => h.2.1 _ _ l, fun a q hq => h.2.2 a (p ∘ q) hq⟩

/-- Exact condition for finite tuples: only tuples of a single relation have to be looked at. -/
theorem copies_iff [∀ a, Finite (ι a)] :
    (∀ (κ : Type) [Finite κ] (x y z : κ → X), Copy R x y → Copy R x z → Copy R x (y ⊓ z)) ↔
      ∀ a, ∀ x ∈ R a, ∀ y z, Copy R x y → Copy R x z → y ⊓ z ∈ R a := by
  constructor
  · intro h a x hx y z hy hz
    exact (h (ι a) x y z hy hz).2.2 a id hx
  · intro h κ _ x y z hy hz
    exact ⟨fun i j l => min_lt_min (hy.1 i j l) (hz.1 i j l),
      fun i j l => congrArg₂ min (hy.2.1 i j l) (hz.2.1 i j l),
      fun a p hp => h a _ hp _ _ (hy.comp p) (hz.comp p)⟩

/-- The same for copies above the tuple. -/
theorem copiesUp_iff [∀ a, Finite (ι a)] :
    (∀ (κ : Type) [Finite κ] (x y z : κ → X), Copy R x y → Copy R x z → x ≤ y → x ≤ z →
      Copy R x (y ⊓ z)) ↔
      ∀ a, ∀ x ∈ R a, ∀ y z, Copy R x y → Copy R x z → x ≤ y → x ≤ z → y ⊓ z ∈ R a := by
  constructor
  · intro h a x hx y z hy hz ly lz
    exact (h (ι a) x y z hy hz ly lz).2.2 a id hx
  · intro h κ _ x y z hy hz ly lz
    exact ⟨fun i j l => min_lt_min (hy.1 i j l) (hz.1 i j l),
      fun i j l => congrArg₂ min (hy.2.1 i j l) (hz.2.1 i j l),
      fun a p hp => h a _ hp _ _ (hy.comp p) (hz.comp p) (fun i => ly _) (fun i => lz _)⟩

/-- Least copies above all bounds, for all finite tuples, exactly under the condition of
`copies_iff`. -/
theorem least_copies_iff [WellFoundedLT X] [∀ a, Finite (ι a)] :
    (∀ (κ : Type) [Finite κ] (x c : κ → X), (∃ y, Copy R x y ∧ c ≤ y) →
      ∃ y, IsLeast {y | Copy R x y ∧ c ≤ y} y) ↔
      ∀ a, ∀ x ∈ R a, ∀ y z, Copy R x y → Copy R x z → y ⊓ z ∈ R a := by
  rw [← copies_iff]
  constructor
  · intro h κ _ x y z hy hz
    exact (least_iff (R := {y | Copy R x y})).mp (h κ x) y hy z hz
  · intro h κ _ x
    exact (least_iff (R := {y | Copy R x y})).mpr fun y hy z hz => h κ x y z hy hz

/-- The condition for copies above a tuple is enough for whole maps. -/
theorem inf_of_copiesUp [WellFoundedLT X]
    (h : ∀ a, ∀ x ∈ R a, ∀ y z, Copy R x y → Copy R x z → x ≤ y → x ≤ z → y ⊓ z ∈ R a) :
    ∀ f ∈ Endo R, ∀ g ∈ Endo R, f ⊓ g ∈ Endo R := by
  have cp : ∀ {f}, f ∈ Endo R → ∀ a (x : ι a → X), Copy R x (fun i => f (x i)) := fun hf a x =>
    ⟨fun _ _ l => hf.1 l, fun _ _ l => by simp only [l], fun b p hp => hf.2 b _ hp⟩
  exact fun f hf g hg => ⟨fun _ _ l => min_lt_min (hf.1 l) (hg.1 l), fun a x hx =>
    h a x hx _ _ (cp hf a x) (cp hg a x) (fun i => id_le hf.1 _) (fun i => id_le hg.1 _)⟩

end finite
end LogicUnity.CrossRepo.RoadFoothills

#print axioms LogicUnity.CrossRepo.RoadFoothills.least_iff_inf
#print axioms LogicUnity.CrossRepo.RoadFoothills.finite_bounds
#print axioms LogicUnity.CrossRepo.RoadFoothills.up_of_median
#print axioms LogicUnity.CrossRepo.RoadFoothills.inf_of_up
#print axioms LogicUnity.CrossRepo.RoadFoothills.least_copies_iff
#print axioms LogicUnity.CrossRepo.RoadFoothills.copiesUp_iff
#print axioms LogicUnity.CrossRepo.RoadFoothills.inf_of_copiesUp
