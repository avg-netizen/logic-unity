import LogicUnity.CrossRepo.RealizeMixedRigidity

/-!
# Full faithfulness in the ground unary signature

No elementary, order, constant, seed, or support hypothesis on the
function is required. The forward and reverse constructions are inverse.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

variable {J : Type v} [LinearOrder J] (T : J → NormalMeasure Ω)
  {K : Type v} [LinearOrder K] (R : K → NormalMeasure Ω)

abbrev Labelled := {a : I ↪o J // ∀ i, T (a i) = S i}
abbrev UnaryMaps := {F : Ult S → Ult T // Commutes S T F}

def induced (a : Labelled S T) : UnaryMaps S T :=
  ⟨emb S T a.val.strictMono a.prop,emb_unary _ _ _ _⟩

theorem induced_seed (a : Labelled S T) (i : I) : (induced S T a).val (seed S i) =
    seed T (a.val i) := emb_seed S T a.val.strictMono a.prop i

theorem induced_injective : Function.Injective (induced S T) := by
  intro a b e
  apply Subtype.ext
  ext i
  apply (seed_increasing T).injective
  rw [←induced_seed,←induced_seed,e]

theorem induced_surjective : Function.Surjective (induced S T) := by
  rintro ⟨F,h⟩
  choose a e using fun i => h.marks i
  have m : StrictMono a := by
    intro i j l
    apply (seed_increasing T).lt_iff_lt.mp
    rw [e,e]
    exact h.mono (seed_increasing S l)
  let t : Labelled S T := ⟨OrderEmbedding.ofStrictMono a m,fun i => h.label (e i).symm⟩
  exact ⟨t,Subtype.ext ((induced S T t).prop.unique h fun i =>
    (induced_seed S T t i).trans (e i))⟩

noncomputable def unaryEquiv : Labelled S T ≃ UnaryMaps S T :=
  Equiv.ofBijective (induced S T) ⟨induced_injective S T,induced_surjective S T⟩

def mergeMaps (a : Labelled S T) (b : Labelled T R) : Labelled S R :=
  ⟨a.val.trans b.val,fun i => (b.prop _).trans (a.prop i)⟩

theorem induced_comp (a : Labelled S T) (b : Labelled T R) :
    (induced S R (mergeMaps S T R a b)).val = (induced T R b).val ∘ (induced S T a).val :=
  funext fun x => emb_comp S T a.val.strictMono a.prop R b.val.strictMono b.prop x

theorem induced_id : (induced S S ⟨(OrderIso.refl I).toOrderEmbedding,fun _ => rfl⟩).val = id :=
  funext fun x => emb_id S x

theorem exact_maps (F : Ult S → Ult T) :
    Commutes S T F ↔ ∃! a : Labelled S T, F = (induced S T a).val := by
  constructor
  · intro h
    obtain ⟨a,u⟩ := induced_surjective S T ⟨F,h⟩
    have e : (induced S T a).val = F := congrArg Subtype.val u
    exact ⟨a,e.symm,fun b hb => induced_injective S T (Subtype.ext (hb.symm.trans e.symm))⟩
  rintro ⟨a,rfl,_⟩
  exact (induced S T a).prop

theorem onto (a : Labelled S T) :
    Function.Surjective (induced S T a).val ↔ Function.Surjective a.val := by
  constructor
  · intro h j
    have b := (emb_range S T a.val.strictMono a.prop (seed T j)).mp (h _)
    exact b j (by rw [support_seed];simp)
  exact fun h y => (emb_range S T a.val.strictMono a.prop y).mpr fun j _ => h j

theorem isomorphic :
    (∃ F : Ult S ≃ Ult T, Commutes S T F) ↔ ∃ a : I ≃o J, ∀ i, T (a i) = S i := by
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨a,e,_⟩ := (exact_maps S T F).mp h
    have q : Function.Surjective (induced S T a).val := e ▸ F.surjective
    exact ⟨a.val.strictMono.orderIsoOfSurjective _ ((onto S T a).mp q),a.prop⟩
  rintro ⟨a,p⟩
  let t : Labelled S T := ⟨a.toOrderEmbedding,p⟩
  have h := (induced S T t).prop
  exact ⟨Equiv.ofBijective _ ⟨h.mono.injective,(onto S T t).mpr a.surjective⟩,h⟩

variable {S T} {F : Ult S → Ult T}

theorem Commutes.elementary [WellFoundedLT Ω] [WellFoundedLT I] [WellFoundedLT J]
    [Nonempty I] [Nonempty J] (h : Commutes S T F) : FactLogic.Elementary F := by
  obtain ⟨a,rfl,_⟩ := (exact_maps S T F).mp h
  exact emb_el S T a.val.strictMono a.prop

theorem Commutes.support_image (h : Commutes S T F) (x : Ult S) :
    (support T (F x)).image (seed T) = (support S x).image (F ∘ seed S) := by
  obtain ⟨a,rfl,_⟩ := (exact_maps S T F).mp h
  change (support T (emb S T a.val.strictMono a.prop x)).image _ = _
  rw [support_emb,Finset.image_image]
  exact Finset.image_congr fun i _ => (induced_seed S T a i).symm

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.unaryEquiv
#print axioms LogicUnity.CrossRepo.MixedIter.induced_comp
#print axioms LogicUnity.CrossRepo.MixedIter.induced_id
#print axioms LogicUnity.CrossRepo.MixedIter.exact_maps
#print axioms LogicUnity.CrossRepo.MixedIter.onto
#print axioms LogicUnity.CrossRepo.MixedIter.isomorphic
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.elementary
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.support_image
