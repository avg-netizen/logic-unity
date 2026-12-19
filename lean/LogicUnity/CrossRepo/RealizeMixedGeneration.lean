import LogicUnity.CrossRepo.RealizeMixedDecoder

/-!
# Generation by one parameter and the inclusion order on supports

Two points generate exactly the same unary consequences if and only if
they have the same finite support. A joint parameter for any finite
family may be taken with support exactly the union.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

def Fn.assemble (f : Fn I Ω) (d : I → Ω → Ω) (a : Ω) := f.f fun i => d i a

theorem decode_all (x : Ult S) (F : Finset I) (h : F ⊆ support S x) :
    ∃ d : I → Ω → Ω, ∀ i ∈ F, unary S (d i) x = seed S i := by
  have e (i : I) : ∃ f, i ∈ F → unary S f x = seed S i := by
    by_cases b : i ∈ F
    · obtain ⟨f,t⟩ := decode_seed S x (h b)
      exact ⟨f,fun _ => t⟩
    exact ⟨id,fun m => (b m).elim⟩
  exact Classical.axiomOfChoice e

theorem assemble (f : Fn I Ω) (d : I → Ω → Ω) (x : Ult S)
    (a : ∀ i ∈ f.F, unary S (d i) x = seed S i) :
    unary S (f.assemble d) x = mk S f := by
  revert a
  refine Quotient.inductionOn x fun g a => ?_
  have m (i : f.F) : AE S {s | d i (g.f s) = s i} := (mk_eq S).mp (a _ i.prop)
  apply (mk_eq S).mpr
  exact (ae_finite S _ m).mono fun s e => f.sup _ _ fun i b => e ⟨i,b⟩

theorem projects (x y : Ult S) :
    (∃ f, unary S f x = y) ↔ support S y ⊆ support S x := by
  constructor
  · rintro ⟨f,rfl⟩
    exact unary_support S f x
  intro h
  obtain ⟨d,e⟩ := decode_all S x _ h
  exact ⟨_,(assemble S (name S y) d x e).trans (mk_name S y)⟩

theorem shared (x y : Ult S) :
    ∃ z, support S z = support S x ∪ support S y ∧
      (∃ f, unary S f z = x) ∧ (∃ g, unary S g z = y) := by
  suffices p : ∃ z, support S z = support S x ∪ support S y by
    obtain ⟨z,m⟩ := p
    exact ⟨z,m,(projects S _ _).mpr (by rw [m];exact Finset.subset_union_left),
      (projects S _ _).mpr (by rw [m];exact Finset.subset_union_right)⟩
  by_cases c : (support S y).Nonempty
  · haveI : Nonempty I := ⟨c.choose⟩
    exact every_support S _
  exact ⟨x,by rw [Finset.not_nonempty_iff_eq_empty.mp c,Finset.union_empty]⟩

theorem joint {K : Type*} [Fintype K] [Nonempty I] (x : K → Ult S) :
    ∃ z, support S z = Finset.univ.biUnion (support S ∘ x) ∧
      ∀ i, ∃ f, unary S f z = x i := by
  obtain ⟨z,e⟩ := every_support S (Finset.univ.biUnion (support S ∘ x))
  refine ⟨z,e,fun i => (projects S _ _).mpr ?_⟩
  rw [e]
  exact fun k h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩

variable {J : Type v} [LinearOrder J] (T : J → NormalMeasure Ω)

omit [LinearOrder I] in
theorem assemble_congr (f : Fn I Ω) (d : I → Ω → Ω) (x y : Ult T)
    (a : ∀ i ∈ f.F, unary T (d i) x = unary T (d i) y) :
    unary T (f.assemble d) x = unary T (f.assemble d) y := by
  revert a
  refine Quotient.inductionOn₂ x y fun g k a => ?_
  have m (i : f.F) : AE T {s | d i (g.f s) = d i (k.f s)} := (mk_eq T).mp (a _ i.prop)
  apply (mk_eq T).mpr
  exact (ae_finite T _ m).mono fun s e => f.sup _ _ fun i b => e ⟨i,b⟩

def Commutes (F : Ult S → Ult T) :=
  ∀ (f : Ω → Ω) (x : Ult S), F (unary S f x) = unary T f (F x)

variable {S T} {F G : Ult S → Ult T}

theorem Commutes.constant (h : Commutes S T F) (a : Ω) : F (konst S a) = konst T a := by
  exact (h (fun _ => a) (konst S a)).trans (unary_const T a _)

theorem Commutes.unique_at (h : Commutes S T F) (g : Commutes S T G) (x : Ult S)
    (a : ∀ i ∈ support S x, F (seed S i) = G (seed S i)) : F x = G x := by
  obtain ⟨d,p⟩ := decode_all S x (support S x) (Finset.Subset.refl _)
  have e := (assemble S (name S x) d x p).trans (mk_name S x)
  have b (i) (l : i ∈ support S x) : unary T (d i) (F x) = unary T (d i) (G x) := by
    rw [←h,←g,p i l,a i l]
  have w := assemble_congr T (name S x) d (F x) (G x) b
  rwa [←h,←g,e] at w

theorem Commutes.unique (h : Commutes S T F) (g : Commutes S T G)
    (a : ∀ i, F (seed S i) = G (seed S i)) : F = G :=
  funext fun x => h.unique_at g x fun i _ => a i

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.assemble
#print axioms LogicUnity.CrossRepo.MixedIter.projects
#print axioms LogicUnity.CrossRepo.MixedIter.shared
#print axioms LogicUnity.CrossRepo.MixedIter.joint
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.constant
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.unique_at
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.unique
