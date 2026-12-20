import LogicUnity.CrossRepo.ImageCoreCofinalLiftTagged

/-!
# Countable hulls retaining finite signed diagrams over their own points

Close a countable set under the usual image-system operations, all
predecessors of its points that have countable initial segments, and
one choice of a representative for each finite signed diagram with
a finite list of named parameters. Every finite test can then be
moved into the hull fixing the parameters it already contains.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageInvariance

universe u
variable {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
variable {a b x y : Λ} {F G : Finset Λ} {A B : Set Λ}

structure DiagramHull (B : Set Λ) : Prop where
  count : B.Countable
  closed : ClosedI (Subtype.val : B → Λ)
  down : ∀ x ∈ B, (Set.Iio x).Countable → ∀ y < x, y ∈ B
  diagram : ∀ F : Finset Λ, ∃ f : Λ → Λ,
    (∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q) ∧ (∀ x ∈ F, f x ∈ B) ∧
    (∀ x ∈ F, x ∈ B → f x = x) ∧
    ∀ zs l, (∀ x ∈ zs, x ∈ F) → (Fact zs l ↔ Fact (zs.map f) l)

private abbrev HullCode := ℕ × List (List Bool) × List ℕ

private def represents (a : Λ) (t : HullCode) (P : List Λ) (F : Finset Λ) :=
  tau a F = (t.1,[],t.2.1) ∧ (F.sort (· ≤ ·)).map (fun x => P.idxOf x) = t.2.2

open Classical in
private noncomputable def diagramRep (a : Λ) (t : HullCode) (P : List Λ) : Finset Λ :=
  if h : ∃ F : Finset Λ, represents a t P F then h.choose else ∅

private theorem diagramRep_spec (ha : ∀ x, a ≤ x) (P : List Λ) (F : Finset Λ) :
    ∃ t : HullCode, ∃ f, Copy a F f ∧ (∀ x ∈ F, f x ∈ diagramRep a t P) ∧
      ∀ x ∈ F, x ∈ P → f x = x := by
  classical
  let t : HullCode := ((tau a F).1,(tau a F).2.2,(F.sort (· ≤ ·)).map (fun x => P.idxOf x))
  have lo (L : List Λ) : L.takeWhile (fun x => decide (x < a)) = [] := by
    cases L with
    | nil => rfl
    | cons x xs => simp [(ha x).not_gt]
  have e : represents a t P F := by
    refine ⟨?_,rfl⟩
    simp only [t,tau,lo]
  have v : ∃ G : Finset Λ, represents a t P G := ⟨F,e⟩
  have k : represents a t P (diagramRep a t P) := by
    rw [diagramRep,dif_pos v]
    exact v.choose_spec
  obtain ⟨f,cf,m,j⟩ := tag_copy (fun x => P.idxOf x) (e.1.trans k.1.symm) (e.2.trans k.2.symm)
  refine ⟨t,f,cf,m,?_⟩
  intro x i w
  have h : P.idxOf (f x) = P.idxOf x := j _ i
  have l := List.idxOf_lt_length_of_mem w
  have l' : P.idxOf (f x) < P.length := h.trans_lt l
  exact (List.getElem_idxOf l').symm.trans
    ((show P[P.idxOf (f x)] = P[P.idxOf x] from by congr 1).trans (List.getElem_idxOf l))

omit [WellFoundedLT Λ] in
private theorem down_enum (x : Λ) :
    ∃ f : ℕ → Λ, (Set.Iio x).Countable → ∀ y < x, ∃ n, f n = y := by
  classical
  by_cases h : (Set.Iio x).Countable ∧ (Set.Iio x).Nonempty
  · obtain ⟨f,e⟩ := h.1.exists_eq_range h.2
    exact ⟨f,fun _ y v => (show y ∈ Set.range f from e ▸ (show y ∈ Set.Iio x from v))⟩
  exact ⟨fun _ => x,fun t y v => (h ⟨t,y,v⟩).elim⟩

theorem exists_diagramHull (a : Λ) (v : A.Countable) :
    ∃ B : Set Λ, A ⊆ B ∧ DiagramHull B := by
  classical
  let b := wellFounded_lt.min (Set.univ : Set Λ) ⟨a,Set.mem_univ _⟩
  have hb (x : Λ) : b ≤ x := wellFounded_lt.min_le (Set.mem_univ _)
  choose enum he using (down_enum (Λ:=Λ))
  let ar : (ℕ × ℕ) ⊕ ℕ ⊕ HullCode → List Λ → List Λ → List Λ → List Λ :=
    fun i P Q R => match i with
      | .inl t => ImageInvariance.op t P Q R
      | .inr (.inl n) => P.map (fun x => enum x n)
      | .inr (.inr t) => (diagramRep b t P).toList
  obtain ⟨B,sub,c,h⟩ := hull ar v
  have cl : ClosedI (Subtype.val : B → Λ) :=
    (closed_of_ops (fun i => h (.inl i))).1
  have nil : ∀ x ∈ ([] : List Λ), x ∈ B := by simp
  refine ⟨B,sub,c,cl,?_,?_⟩
  · intro x i t y l
    obtain ⟨n,e⟩ := he x t _ l
    have m : ∀ x' ∈ [x], x' ∈ B := by simpa
    exact h (.inr (.inl n)) [x] [] [] m nil nil y (by simp [ar,e])
  intro F
  let P := (F.filter (· ∈ B)).toList
  have m (x) (i : x ∈ P) : x ∈ B := (Finset.mem_filter.mp (Finset.mem_toList.mp i)).2
  obtain ⟨t,f,k,u,j⟩ := diagramRep_spec hb P F
  refine ⟨f,k.1,?_,fun x i e => j _ i (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨i,e⟩)),
    k.2.2⟩
  exact fun x i => h (.inr (.inr t)) P [] [] m nil nil _ (Finset.mem_toList.mpr (u _ i))

theorem DiagramHull.no_max (k : DiagramHull B) (u : ∀ x : Λ, ∃ y, x < y) :
    ∀ p : B, ∃ q : B, p < q := by
  intro p
  obtain ⟨y,e⟩ := u p
  obtain ⟨f,m,v,h,_⟩ := k.diagram {p.1,y}
  exact ⟨⟨f y,v _ (by simp)⟩,show p.1 < f y from
    (h _ (by simp) p.2).symm.trans_lt (m _ (by simp) _ (by simp) e)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.exists_diagramHull
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.DiagramHull.no_max
