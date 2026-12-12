import Mathlib.Data.Set.Function

/-!
# Binary reconstruction of a pairing without an embedding hypothesis
The relation-algebra fragment fixes all unary graph images and the
coordinate coding used in finite-arity compression.
-/
namespace LogicUnity.TrackA.BinaryPacking

abbrev Rel (A : Type*) := Set (A × A)

def flip {A : Type*} (R : Rel A) : Rel A := {z | (z.2,z.1) ∈ R}

def compose {A : Type*} (R S : Rel A) : Rel A :=
  {z | ∃ y, (z.1,y) ∈ R ∧ (y,z.2) ∈ S}

def diag {A : Type*} : Rel A := {z | z.1 = z.2}

def graph {A : Type*} (f : A → A) : Rel A := {z | f z.1 = z.2}

def test {A : Type*} (S : Set A) : Rel A := {z | z.1 = z.2 ∧ z.1 ∈ S}

@[simp] theorem mem_diag {A : Type*} {x y : A} : (x,y) ∈ (diag : Rel A) ↔ x=y := Iff.rfl
@[simp] theorem mem_graph {A : Type*} (f : A → A) {x y : A} : (x,y) ∈ graph f ↔ f x=y := Iff.rfl
@[simp] theorem mem_test {A : Type*} (S : Set A) {x y : A} :
    (x,y) ∈ test S ↔ x=y ∧ x∈S := Iff.rfl
@[simp] theorem mem_flip {A : Type*} (R : Rel A) {x y : A} :
    (x,y) ∈ flip R ↔ (y,x) ∈ R := Iff.rfl
@[simp] theorem mem_compose {A : Type*} (R S : Rel A) {x z : A} :
    (x,z) ∈ compose R S ↔ ∃ y, (x,y) ∈ R ∧ (y,z) ∈ S := Iff.rfl

structure BinaryMap (A B : Type*) where
  send : Rel A → Rel B
  id_pres : send diag = diag
  all_pres : send Set.univ = Set.univ
  inter_pres : ∀ R S, send (R ∩ S) = send R ∩ send S
  flip_pres : ∀ R, send (flip R) = flip (send R)
  comp_pres : ∀ R S, send (compose R S) = compose (send R) (send S)

namespace BinaryMap

variable {A B : Type*} (J : BinaryMap A B)

theorem mono : Monotone J.send := by
  intro R S sub
  have e : R ∩ S = R := Set.inter_eq_left.mpr sub
  have h := J.inter_pres R S
  rw [e] at h
  exact Set.inter_eq_left.mp h.symm

theorem graph_is_total (f : A → A) (u : B) :
    ∃ v, (u,v) ∈ J.send (graph f) := by
  have e : diag ⊆ compose (graph f) (flip (graph f)) := by
    rintro ⟨a,b⟩ (rfl : a=b)
    exact ⟨f a,rfl,rfl⟩
  have h := J.mono e
  rw [J.id_pres,J.comp_pres,J.flip_pres] at h
  obtain ⟨v,hv,_⟩ := h (show (u,u) ∈ (diag : Rel B) from rfl)
  exact ⟨v,hv⟩

theorem graph_is_functional (f : A → A) {u v w : B}
    (a : (u,v) ∈ J.send (graph f)) (b : (u,w) ∈ J.send (graph f)) :
    v=w := by
  have e : compose (flip (graph f)) (graph f) ⊆ diag := by
    rintro ⟨x,y⟩ ⟨t,ht,hv⟩
    exact ht.symm.trans hv
  have h := J.mono e
  rw [J.id_pres,J.comp_pres,J.flip_pres] at h
  exact h (show (v,w) ∈ compose (flip (J.send (graph f))) (J.send (graph f))
    from ⟨u,a,b⟩)

noncomputable def lift (f : A → A) (u : B) : B :=
  Classical.choose (J.graph_is_total f u)

theorem graph_image (f : A → A) : J.send (graph f) = graph (J.lift f) := by
  ext ⟨u,v⟩
  have h := Classical.choose_spec (J.graph_is_total f u)
  constructor
  · intro all
    exact J.graph_is_functional f h all
  · intro e
    change J.lift f u = v at e
    exact e ▸ h

theorem graph_compose (f g : A → A) : compose (graph f) (graph g) = graph (g ∘ f) := by
  ext ⟨x,z⟩
  simp [Function.comp_apply]

theorem lift_comp (f g : A → A) : J.lift (g ∘ f) = J.lift g ∘ J.lift f := by
  have h := congrArg J.send (graph_compose f g)
  rw [J.comp_pres,J.graph_image,J.graph_image,J.graph_image,graph_compose] at h
  funext u
  exact (h ▸ (show (u,J.lift (g ∘ f) u) ∈ graph (J.lift (g ∘ f)) from rfl)).symm

private theorem graph_span (f g : A → A) (x y : A) :
    (x,y) ∈ compose (flip (graph f)) (graph g) ↔ ∃ t, f t=x ∧ g t=y := by
  rfl

private theorem graph_kernel (f : A → A) (x y : A) :
    (x,y) ∈ compose (graph f) (flip (graph f)) ↔ f x=f y := by
  simp [eq_comm]

/-- The transported projections of a ground pairing are jointly bijective
without reference to an elementary embedding of the ambient universe. -/
theorem pair_projections_bijective (p : A × A ≃ A) :
    Function.Bijective (fun u => (J.lift (fun a => (p.symm a).1) u,
      J.lift (fun a => (p.symm a).2) u)) := by
  let f (a : A) := (p.symm a).1
  let g (a : A) := (p.symm a).2
  change Function.Bijective (fun u => (J.lift f u,J.lift g u))
  constructor
  · let R := compose (graph f) (flip (graph f))
    let S := compose (graph g) (flip (graph g))
    have e : R ∩ S = diag := by
      ext ⟨a,b⟩
      simp only [R,S,Set.mem_inter_iff,graph_kernel,mem_diag]
      constructor
      · intro h
        apply p.symm.injective
        exact Prod.ext h.1 h.2
      · rintro rfl
        exact ⟨rfl,rfl⟩
    have ed := congrArg J.send e
    rw [J.inter_pres,J.id_pres] at ed
    change J.send (compose (graph f) (flip (graph f))) ∩
      J.send (compose (graph g) (flip (graph g))) = diag at ed
    simp only [J.comp_pres,J.flip_pres,J.graph_image] at ed
    intro u v h
    have eq : (u,v) ∈
      compose (graph (J.lift f)) (flip (graph (J.lift f))) ∩
      compose (graph (J.lift g)) (flip (graph (J.lift g))) :=
      ⟨(graph_kernel _ _ _).mpr (congrArg Prod.fst h),
       (graph_kernel _ _ _).mpr (congrArg Prod.snd h)⟩
    rw [ed] at eq
    exact eq
  · have e : compose (flip (graph f)) (graph g) = Set.univ := by
      ext ⟨a,b⟩
      simp only [graph_span,Set.mem_univ]
      constructor
      · intro _; trivial
      · intro _
        exact ⟨p (a,b),by simp [f],by simp [g]⟩
    have er := congrArg J.send e
    rw [J.all_pres,J.comp_pres,J.flip_pres,J.graph_image,J.graph_image] at er
    rintro ⟨u,v⟩
    have h := (graph_span (J.lift f) (J.lift g) u v).mp
      (er.symm ▸ (Set.mem_univ (u,v)))
    obtain ⟨w,hu,hv⟩ := h
    exact ⟨w,Prod.ext hu hv⟩

noncomputable def targetCode (p : A × A ≃ A) : B ≃ B × B :=
  Equiv.ofBijective _ (J.pair_projections_bijective p)

def predicate (S : Set A) : Set B := {b | (b,b) ∈ J.send (test S)}

theorem test_image (S : Set A) : J.send (test S) = test (J.predicate S) := by
  have subset : J.send (test S) ⊆ (diag : Rel B) := by
    rw [←J.id_pres]
    apply J.mono
    rintro ⟨a,b⟩ h
    exact h.1
  ext ⟨u,v⟩
  constructor
  · intro h
    have h' : u=v := subset h
    subst v
    exact ⟨rfl,h⟩
  · intro h
    have e : u=v := h.1
    subst v
    exact h.2

/-- Coding a binary relation by one predicate commutes with a binary
relation-algebra map. Consequently the pairing data are operational,
not just labels for a proposed higher-arity extension. -/
theorem image_via_code (p : A × A ≃ A) (R : Rel A) (b : B) :
    b ∈ J.predicate (p.symm ⁻¹' R) ↔ J.targetCode p b ∈ J.send R := by
  let f (a : A) := (p.symm a).1
  let g (a : A) := (p.symm a).2
  have e : test (p.symm ⁻¹' R) =
      diag ∩ compose (graph f) (compose R (flip (graph g))) := by
    ext ⟨x,y⟩
    simp only [mem_test,Set.mem_inter_iff,mem_diag,mem_compose,mem_graph,mem_flip]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,f x,rfl,g x,h,rfl⟩
    · rintro ⟨rfl,u,rfl,w,h,e⟩
      refine ⟨rfl,?_⟩
      change (f x,g x) ∈ R
      rwa [e]
  change (b,b) ∈ J.send (test (p.symm ⁻¹' R)) ↔ (J.lift f b,J.lift g b) ∈ J.send R
  rw [e,J.inter_pres,J.id_pres]
  simp only [J.comp_pres,J.flip_pres,J.graph_image,Set.mem_inter_iff,
    mem_diag,mem_compose,mem_graph,mem_flip,true_and]
  constructor
  · rintro ⟨_,rfl,w,h,rfl⟩
    exact h
  · intro h
    exact ⟨_,rfl,_,h,rfl⟩


/-- Test a relation on its diagonal using just intersection with identity. -/
theorem diagonal_test (R : Rel A) :
    J.predicate {a | (a,a) ∈ R} = {b | (b,b) ∈ J.send R} := by
  have eq : test {a | (a,a) ∈ R} = diag ∩ R := by
    ext ⟨a,b⟩
    simp only [mem_test,Set.mem_setOf_eq,Set.mem_inter_iff,mem_diag]
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
  ext b
  simp only [predicate,Set.mem_setOf_eq,eq,J.inter_pres,J.id_pres,Set.mem_inter_iff,
    mem_diag,true_and]

/-- Unary predicates commute with inverse images of lifted maps. -/
theorem predicate_preimage (f : A → A) (S : Set A) :
    J.predicate (f ⁻¹' S) = J.lift f ⁻¹' J.predicate S := by
  have eq : f ⁻¹' S = {a | (a,a) ∈ compose (graph f) (compose (test S) (flip (graph f)))} := by
    ext a
    simp
  rw [eq,J.diagonal_test]
  simp only [J.comp_pres,J.flip_pres,J.graph_image,J.test_image]
  ext b
  simp

/-- Direct images, and hence existential projection of a coded coordinate,
are transported by the same binary relation-algebra map. -/
theorem predicate_image (f : A → A) (S : Set A) :
    J.predicate (f '' S) = J.lift f '' J.predicate S := by
  have eq : f '' S = {a | (a,a) ∈ compose (flip (graph f)) (compose (test S) (graph f))} := by
    ext a
    simp only [Set.mem_image,Set.mem_setOf_eq,mem_compose,mem_flip,mem_graph,mem_test]
    constructor
    · rintro ⟨x,h,e⟩
      exact ⟨x,e,x,⟨rfl,h⟩,e⟩
    · rintro ⟨x,e,y,⟨rfl,h⟩,_⟩
      exact ⟨x,h,e⟩
  rw [eq,J.diagonal_test]
  simp only [J.comp_pres,J.flip_pres,J.graph_image,J.test_image]
  ext b
  simp only [Set.mem_image,Set.mem_setOf_eq,mem_compose,mem_flip,mem_graph,mem_test]
  constructor
  · rintro ⟨x,e,y,⟨rfl,h⟩,_⟩
    exact ⟨x,h,e⟩
  · rintro ⟨x,h,e⟩
    exact ⟨x,e,x,⟨rfl,h⟩,e⟩

theorem lift_id : J.lift (id : A → A) = id := by
  have eq : graph (id : A → A) = diag := rfl
  have lift := J.graph_image id
  rw [eq,J.id_pres] at lift
  funext b
  exact show (b,b) ∈ graph (J.lift id) from
    lift ▸ (show (b,b) ∈ (diag : Rel B) from rfl)

theorem lift_pair (p : A × A ≃ A) (f g : A → A) (b : B) :
    J.lift (fun a => p (f a,g a)) b =
      (J.targetCode p).symm (J.lift f b,J.lift g b) := by
  apply (J.targetCode p).injective
  rw [Equiv.apply_symm_apply]
  let h (a : A) := p (f a,g a)
  let q₁ (a : A) := (p.symm a).1
  let q₂ (a : A) := (p.symm a).2
  have ef : q₁ ∘ h = f := by funext x; simp [q₁,h,Function.comp_apply]
  have eg : q₂ ∘ h = g := by funext x; simp [q₂,h,Function.comp_apply]
  change (J.lift q₁ (J.lift h b),J.lift q₂ (J.lift h b)) = _
  have hf := congrFun (J.lift_comp h q₁) b
  have hg := congrFun (J.lift_comp h q₂) b
  rw [ef] at hf
  rw [eg] at hg
  exact Prod.ext hf.symm hg.symm

end BinaryMap

/-- Unary syntax on packed data: choose a coordinate or build another pair. -/
inductive Program where
  | input
  | left (a : Program)
  | right (a : Program)
  | pair (a b : Program)

def Program.eval {A : Type*} (p : A × A ≃ A) : Program → A → A
  | .input => id
  | .left a => fun x => (p.symm (a.eval p x)).1
  | .right a => fun x => (p.symm (a.eval p x)).2
  | .pair a b => fun x => p (a.eval p x,b.eval p x)

/-- Every expression in the pairing and its inverses transports by
lifting only unary functions. -/
theorem BinaryMap.lift_program {A B : Type*} (J : BinaryMap A B)
    (p : A × A ≃ A) (t : Program) :
    J.lift (t.eval p) = t.eval (J.targetCode p).symm := by
  induction t with
  | input => exact J.lift_id
  | left a ih =>
    change J.lift ((fun x => (p.symm x).1) ∘ a.eval p) = _
    rw [J.lift_comp,ih]
    rfl
  | right a ih =>
    change J.lift ((fun x => (p.symm x).2) ∘ a.eval p) = _
    rw [J.lift_comp,ih]
    rfl
  | pair a b ih₁ ih₂ =>
    funext x
    change J.lift (fun y => p (a.eval p y,b.eval p y)) x = _
    rw [J.lift_pair,ih₁,ih₂]
    rfl

/-- Interpret a tuple relation by its unary code. -/
def BinaryMap.coded {A B X Y : Type*} (J : BinaryMap A B)
    (sourceCode : X ≃ A) (targetCode : Y ≃ B) (S : Set X) : Set Y :=
  targetCode ⁻¹' J.predicate (sourceCode.symm ⁻¹' S)

theorem BinaryMap.coded_preimage {A B X X' Y Y' : Type*} (J : BinaryMap A B)
    (a : X ≃ A) (b : Y ≃ B) (c : X' ≃ A) (d : Y' ≃ B)
    (f : X → X') (g : Y → Y')
    (comm : ∀ y, d (g y) = J.lift (c ∘ f ∘ a.symm) (b y))
    (S : Set X') :
    J.coded a b (f ⁻¹' S) = g ⁻¹' J.coded c d S := by
  have eq : a.symm ⁻¹' (f ⁻¹' S) = (c ∘ f ∘ a.symm) ⁻¹' (c.symm ⁻¹' S) := by
    ext x
    simp [Function.comp_apply]
  unfold BinaryMap.coded
  rw [eq,J.predicate_preimage]
  ext y
  simp only [Set.mem_preimage,comm]

theorem BinaryMap.coded_image {A B X X' Y Y' : Type*} (J : BinaryMap A B)
    (a : X ≃ A) (b : Y ≃ B) (c : X' ≃ A) (d : Y' ≃ B)
    (f : X → X') (g : Y → Y')
    (comm : ∀ y, d (g y) = J.lift (c ∘ f ∘ a.symm) (b y))
    (S : Set X) :
    J.coded c d (f '' S) = g '' J.coded a b S := by
  have eq : c.symm ⁻¹' (f '' S) = (c ∘ f ∘ a.symm) '' (a.symm ⁻¹' S) := by
    ext u
    simp only [Set.mem_preimage,Set.mem_image,Function.comp_apply]
    constructor
    · rintro ⟨x,h,e⟩
      exact ⟨a x,by simpa using h,by simp [e]⟩
    · rintro ⟨x,h,e⟩
      exact ⟨a.symm x,h,c.injective (e.trans (c.apply_symm_apply u).symm)⟩
  unfold BinaryMap.coded
  rw [eq,J.predicate_image]
  ext y
  simp only [Set.mem_preimage,Set.mem_image]
  constructor
  · rintro ⟨u,h,e⟩
    refine ⟨b.symm u,by simpa using h,d.injective ?_⟩
    rwa [comm,b.apply_symm_apply]
  · rintro ⟨u,h,rfl⟩
    exact ⟨b u,h,(comm u).symm⟩

/-- When two proposed transports preserve complements, a one-sided
packing check for all relations suffices. -/
theorem one_sided_compression {X Y : Type*} (F G : Set X → Set Y)
    (negF : ∀ S, F Sᶜ = (F S)ᶜ) (negG : ∀ S, G Sᶜ = (G S)ᶜ)
    (check : ∀ S, F S ⊆ G S) : F = G := by
  funext S
  apply Set.Subset.antisymm (check S)
  have reverse := check Sᶜ
  rw [negF,negG] at reverse
  exact Set.compl_subset_compl.mp reverse

end LogicUnity.TrackA.BinaryPacking
