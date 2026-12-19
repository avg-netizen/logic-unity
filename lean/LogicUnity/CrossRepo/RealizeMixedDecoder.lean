import LogicUnity.CrossRepo.RealizeMixedShuffles

/-!
# The intrinsic support of a mixed ultrapower element

A coordinate belongs to the least support if and only if a ground
unary function decodes its seed. This holds on arbitrary linear
index orders with a normal measure per index.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

def Fn.post (f : Ω → Ω) (g : Fn I Ω) : Fn I Ω :=
  ⟨f ∘ g.f,g.F,fun x y e => congrArg f (g.sup x y e)⟩

def unary (f : Ω → Ω) : Ult S → Ult S :=
  Quotient.lift (s:=Fn.setoid S) (fun g => mk S (g.post f)) fun _ _ e =>
    (mk_eq S).mpr (AE.mono e fun _ h => congrArg f h)

theorem unary_mk (f : Ω → Ω) (g : Fn I Ω) : unary S f (mk S g) = mk S (g.post f) := rfl

theorem unary_konst (f : Ω → Ω) (a : Ω) : unary S f (konst S a) = konst S (f a) := rfl

theorem unary_const (a : Ω) (x : Ult S) : unary S (fun _ => a) x = konst S a := by
  refine Quotient.inductionOn x fun g => ?_
  exact (mk_eq S).mpr (ae_of_forall S fun _ => rfl)

theorem unary_comp (f g : Ω → Ω) (x : Ult S) :
    unary S f (unary S g x) = unary S (f ∘ g) x :=
  Quotient.inductionOn x fun _ => rfl

theorem unary_support (f : Ω → Ω) (x : Ult S) : support S (unary S f x) ⊆ support S x := by
  conv_lhs => rw [←mk_name S x]
  exact support_mk S ((name S x).post f)

theorem emb_unary {J : Type v} [LinearOrder J] (T : J → NormalMeasure Ω)
    {a : I → J} (m : StrictMono a) (w : ∀ i, T (a i) = S i) (f : Ω → Ω) (x : Ult S) :
    emb S T m w (unary S f x) = unary T f (emb S T m w x) := by
  refine Quotient.inductionOn x fun g => ?_
  exact (mk_eq T).mpr (ae_of_forall T fun _ => rfl)

theorem decode_finite [Fintype I] (x : Ult S) {i : I} (h : i ∈ support S x) :
    ∃ f, unary S f x = seed S i := by
  classical
  let g := name S x
  obtain ⟨R,r,m⟩ := canonical_ae S g
  haveI : Nonempty Ω := TriplesMeasureSeeds.nonempty_of_normalMeasure (S i)
  let f := fun a => Classical.epsilon fun b => ∃ z ∈ R, g.f z = a ∧ z i = b
  refine ⟨f,?_⟩
  have e : mk S g = x := mk_name S x
  rw [←e,unary_mk]
  apply (mk_eq S).mpr
  refine r.mono fun z u => ?_
  have q : ∃ t ∈ R, g.f t = g.f z ∧ t i = f (g.f z) :=
    Classical.epsilon_spec (show ∃ b, ∃ t ∈ R, g.f t = g.f z ∧ t i = b from
      ⟨_,z,u,rfl,rfl⟩)
  obtain ⟨t,v,l,d⟩ := q
  exact d.symm.trans ((m t v z u).mp l i (e.symm ▸ h))

theorem decode_seed (x : Ult S) {i : I} (h : i ∈ support S x) :
    ∃ f, unary S f x = seed S i := by
  let F := support S x
  let a : F → I := Subtype.val
  let R := S ∘ a
  have m : StrictMono a := fun _ _ l => l
  obtain ⟨p,e⟩ := (emb_range R S m (fun _ => rfl) x).mpr fun j l => ⟨⟨j,l⟩,rfl⟩
  have d : i ∈ (support R p).image a := by
    rw [←support_emb R S m (fun _ => rfl),e]
    exact h
  obtain ⟨j,l,rfl⟩ := Finset.mem_image.mp d
  obtain ⟨f,z⟩ := decode_finite R p l
  exact ⟨f,by rw [←e,←emb_unary,z,emb_seed]⟩

theorem decode_iff (x : Ult S) (i : I) :
    (∃ f, unary S f x = seed S i) ↔ i ∈ support S x := by
  refine ⟨?_,decode_seed S x⟩
  rintro ⟨f,e⟩
  have d := unary_support S f x
  rw [e,support_seed] at d
  exact Finset.singleton_subset_iff.mp d

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.unary_support
#print axioms LogicUnity.CrossRepo.MixedIter.emb_unary
#print axioms LogicUnity.CrossRepo.MixedIter.decode_finite
#print axioms LogicUnity.CrossRepo.MixedIter.decode_seed
#print axioms LogicUnity.CrossRepo.MixedIter.decode_iff
