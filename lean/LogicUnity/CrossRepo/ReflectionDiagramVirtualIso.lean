import LogicUnity.CrossRepo.ReflectionDiagramVirtualHull

/-! Canonical virtual diagrams and their views are invariant under
renaming a well-order by an order isomorphism. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

open FirstOrder FirstOrder.Language DiagramRecursion DiagramElementaryGame DiagramGame
open ReflectionCompletion.ShapedFacts

universe u
variable {Ω Ξ : Type u} [LinearOrder Ω] [LinearOrder Ξ]

def capIso (f : Ω ≃o Ξ) (d : Ω) : Point d ≃o Point (f d) where
  toFun x := ⟨f x.val, f.monotone x.prop⟩
  invFun x := ⟨f.symm x.val, by simpa using f.symm.monotone x.prop⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)
  map_rel_iff' := by intro a b; exact f.le_iff_le

def pullback (f : Ω ≃o Ξ) (R : Data Ξ) : Data Ω := fun xs l => R (xs.map f) l

def relIso (f : Ω ≃o Ξ) (R : Data Ξ) (d : Ω) (mode : Bool) :
    @FirstOrder.Language.Equiv DiagramLanguage.language (Point d) (Point (f d))
      (DiagramLanguage.structureOf (view (pullback f R) d mode))
      (DiagramLanguage.structureOf (view R (f d) mode)) := by
  letI := DiagramLanguage.structureOf (view (pullback f R) d mode)
  letI := DiagramLanguage.structureOf (view R (f d) mode)
  refine ⟨(capIso f d).toEquiv,?_,?_⟩
  · intro _ bad _
    exact Empty.elim bad
  · intro n rel x
    cases rel with
    | lt => exact f.lt_iff_lt
    | row n l =>
      change view R (f d) mode (List.ofFn (capIso f d ∘ x)) l ↔
        view (pullback f R) d mode (List.ofFn x) l
      rw [← List.map_ofFn]
      simp only [view,pullback,List.map_map,Function.comp_def,List.forall_mem_map]
      change R ((List.ofFn x).map (fun z => f z.val)) l ∧
        ((∀ z ∈ List.ofFn x, f z.val < f d) ∨ mode = true ∧ l = 1) ↔ _
      simp only [f.lt_iff_lt]

noncomputable def elementaryIso (f : Ω ≃o Ξ) (R : Data Ξ) (d : Ω) (mode : Bool) :
    @ElementaryEmbedding DiagramLanguage.language (Point d) (Point (f d))
      (DiagramLanguage.structureOf (view (pullback f R) d mode))
      (DiagramLanguage.structureOf (view R (f d) mode)) := by
  letI := DiagramLanguage.structureOf (view (pullback f R) d mode)
  letI := DiagramLanguage.structureOf (view R (f d) mode)
  exact (relIso f R d mode).toElementaryEmbedding

private theorem allowed_iso {e c : Ω} (f : Ω ≃o Ξ) (a : Ω) (xs : List Ω)
    (l : ℕ) (x : Point e) (y : Point c) :
    allowed a xs l x y ↔ allowed (f a) (xs.map f) l (capIso f e x) (capIso f c y) := by
  constructor
  · rintro ⟨fix,row,cap⟩
    refine ⟨fun h => congrArg f (fix (f.lt_iff_lt.mp h)),?_,fun h => congrArg f (cap (f.injective h))⟩
    intro i z hx hz
    rw [List.getElem?_map] at hx hz
    have ex : xs[i]? = some x.val := by
      cases h : xs[i]? with
      | none => simp [h] at hx
      | some w =>
        have h' : f w = f x.val := by
          change ((xs[i]?).map f) = some (f x.val) at hx
          rw [h,Option.map_some] at hx
          exact Option.some.inj hx
        exact congrArg some (f.injective h')
    cases h : xs[i+l]? with
    | none => simp [h] at hz
    | some w =>
      have wz : f w = z := Option.some.inj (by simpa only [h,Option.map_some] using hz)
      exact (congrArg f (row i w ex h)).trans wz
  · rintro ⟨fix,row,cap⟩
    refine ⟨fun h => f.injective (fix (f.lt_iff_lt.mpr h)),?_,fun h => f.injective (cap (congrArg f h))⟩
    intro i z hx hz
    apply f.injective
    apply row i (f z)
    · simp [hx,capIso]
    · simp [hz]

theorem test_iso (f : Ω ≃o Ξ) (R : Data Ξ) (a e c : Ω)
    (xs : List Ω) (l : ℕ) (mode : Bool) :
    Test (view (pullback f R) e mode) (view (pullback f R) c mode) a xs l ↔
      Test (view R (f e) mode) (view R (f c) mode) (f a) (xs.map f) l := by
  letI := DiagramLanguage.structureOf (view (pullback f R) e mode)
  letI := DiagramLanguage.structureOf (view (pullback f R) c mode)
  letI := DiagramLanguage.structureOf (view R (f e) mode)
  letI := DiagramLanguage.structureOf (view R (f c) mode)
  let G := request (view R (f e) mode) (view R (f c) mode) (f a) (xs.map f) l
  let H := request (view (pullback f R) e mode) (view (pullback f R) c mode) a xs l
  let i := elementaryIso f R e mode
  let j := elementaryIso f R c mode
  have allowed_eq : allowed (e := e) (c := c) a xs l =
      fun x y => allowed (f a) (xs.map f) l (i x) (j y) := by
    funext x y
    exact propext (allowed_iso f a xs l x y)
  let C : Reindex G H := {
    state := List.map (liftPair i j)
    query := i
    answer := j
    legal := by intro s; change Legal _ (allowed a xs l) s ↔ _; rw [allowed_eq]
                exact legal_lift_iff i j _ s
    commute _ _ _ := rfl }
  exact not_congr (C.outcome_of_surjective (capIso f e).surjective (capIso f c).surjective [])

theorem candidate_iso (f : Ω ≃o Ξ) (R : Data Ξ) (c : Ω) (xs : List Ω) (l : ℕ) (mode : Bool) :
    Candidate (pullback f R) c xs l mode ↔ Candidate R (f c) (xs.map f) l mode := by
  have shape : Shape xs l ↔ Shape (xs.map f) l := by
    simp only [Shape,List.pairwise_map,List.length_map,f.lt_iff_lt]
  have len : (xs.map f).length = xs.length := List.length_map _
  have rel (k : ℕ) (x : Ω) : (xs.map f)[k]? = some (f x) ↔ xs[k]? = some x := by
    rw [List.getElem?_map]
    cases h : xs[k]? <;> simp [f.injective.eq_iff]
  have head (x : Ω) : (xs.map f).head? = some (f x) ↔ xs.head? = some x := by
    rw [List.head?_map]
    cases h : xs.head? <;> simp [f.injective.eq_iff]
  constructor
  · rintro ⟨s,n,a,e,ha,he,ec,T⟩
    refine ⟨shape.mp s,by simpa only [len] using n,f a,f e,(head _).mpr ha,?_,f.lt_iff_lt.mpr ec,
      (test_iso f R a e c xs l mode).mp T⟩
    rw [len]
    exact (rel _ _).mpr he
  · rintro ⟨s,n,a,e,ha,he,ec,T⟩
    obtain ⟨a,rfl⟩ := f.surjective a
    obtain ⟨e,rfl⟩ := f.surjective e
    rw [len] at he
    exact ⟨shape.mpr s,by simpa only [len] using n,a,e,(head _).mp ha,(rel _ _).mp he,
      f.lt_iff_lt.mp ec,(test_iso f R a e c xs l mode).mpr T⟩

variable [WellFoundedLT Ω] [WellFoundedLT Ξ]

theorem fact_iso (f : Ω ≃o Ξ) : pullback f DiagramVirtual.Fact = DiagramVirtual.Fact := by
  apply unique
  · intro l
    simp [pullback,DiagramVirtual.Fact]
  · intro xs c l hc
    have ends : (xs.map f).getLast? = some (f c) := by rw [List.getLast?_map,hc]; rfl
    exact (virtual_fact_iff_candidate ends).trans (candidate_iso f _ c xs l (l != 1)).symm

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.fact_iso
