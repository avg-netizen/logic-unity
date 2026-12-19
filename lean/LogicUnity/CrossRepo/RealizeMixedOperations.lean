import LogicUnity.CrossRepo.RealizeMixedMaps

/-!
# All finite ground operations on a mixed iterate

Preservation of the unary operations suffices. The finite argument
types may be arbitrary, including the empty type for constants.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

variable {K : Type*} [Fintype K]

def Fn.operation (f : (K → Ω) → Ω) (g : K → Fn I Ω) : Fn I Ω :=
  ⟨fun z => f (fun k => (g k).f z), Finset.univ.biUnion (fun k => (g k).F),by
    intro x y h
    exact congrArg f (funext fun k => (g k).sup _ _ fun i m =>
      h i (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,m⟩))⟩

noncomputable def operation (f : (K → Ω) → Ω) (x : K → Ult S) :=
  mk S (Fn.operation f (name S ∘ x))

theorem operation_support (f : (K → Ω) → Ω) (x : K → Ult S) :
    support S (operation S f x) ⊆ Finset.univ.biUnion (support S ∘ x) :=
  support_mk S _

theorem operation_mk (f : (K → Ω) → Ω) (g : K → Fn I Ω) :
    operation S f (mk S ∘ g) = mk S (Fn.operation f g) := by
  have a (k) : AE S {z | (name S (mk S (g k))).f z = (g k).f z} :=
    (mk_eq S).mp (mk_name S _)
  apply (mk_eq S).mpr
  exact (ae_finite S _ a).mono fun _ h => congrArg f (funext h)

theorem operation_unary (f : Ω → Ω) (x : Ult S) (k : K) :
    operation S (fun t => f (t k)) (fun _ => x) = unary S f x := by
  conv_rhs => rw [←mk_name S x]
  exact (mk_eq S).mpr (ae_of_forall S fun _ => rfl)

theorem operation_seed (f : (K → Ω) → Ω) (a : K → I) :
    ∃ g : Fn I Ω, operation S f (seed S ∘ a) = mk S g ∧
      ∀ z, g.f z = f (z ∘ a) := by
  let b : K → Fn I Ω := fun k =>
    ⟨fun z => z (a k),{a k},fun _ _ e => e _ (Finset.mem_singleton_self _)⟩
  exact ⟨_,operation_mk S f b,fun _ => rfl⟩

theorem generate (x : Ult S) :
    ∃ f, operation S f (fun i : support S x => seed S i) = x := by
  let a : support S x → I := Subtype.val
  let f : (support S x → Ω) → Ω :=
    fun t => (name S x).f (Function.extend a t (dflt S))
  obtain ⟨g,e,d⟩ := operation_seed S f a
  refine ⟨f,e.trans (Eq.trans ?_ (mk_name S x))⟩
  apply (mk_eq S).mpr
  refine ae_of_forall S fun z => ?_
  change g.f z = _
  rw [d]
  exact (name S x).sup _ _ fun i h =>
    (show Function.Injective a from Subtype.val_injective).extend_apply (z ∘ a) _ ⟨i,h⟩

variable {J : Type v} [LinearOrder J] (T : J → NormalMeasure Ω)

theorem emb_operation {a : I → J} (m : StrictMono a) (w : ∀ i, T (a i) = S i)
    (f : (K → Ω) → Ω) (x : K → Ult S) :
    emb S T m w (operation S f x) = operation T f (emb S T m w ∘ x) := by
  let g := fun k => (name S (x k)).comp a
  have e : emb S T m w ∘ x = mk T ∘ g := by
    funext k
    exact congrArg (emb S T m w) (mk_name S (x k)).symm
  rw [e,operation_mk]
  exact (mk_eq T).mpr (ae_of_forall T fun _ => rfl)

variable {S T} {F : Ult S → Ult T}

theorem Commutes.operation_eq (h : Commutes S T F) (f : (K → Ω) → Ω) (x : K → Ult S) :
    F (operation S f x) = operation T f (F ∘ x) := by
  obtain ⟨a,rfl,_⟩ := (exact_maps S T F).mp h
  exact emb_operation S T a.val.strictMono a.prop f x

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.operation_support
#print axioms LogicUnity.CrossRepo.MixedIter.operation_mk
#print axioms LogicUnity.CrossRepo.MixedIter.generate
#print axioms LogicUnity.CrossRepo.MixedIter.emb_operation
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.operation_eq
