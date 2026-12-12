import Mathlib.Order.Filter.Map

/-! The disjoint-mask limit preserves exactly as much
intersection completeness as its external index filter,
provided each section already has that completeness. -/
namespace LogicUnity.TrackA.MaskedCompleteness

open Filter Set

variable {I X Y J : Type*}

def CompleteFor (J : Type*) (U : Filter X) : Prop :=
  ∀ A : J → Set X,(∀ j,A j∈U) → (⋂ j,A j)∈U

theorem complete_map {U : Filter X} {g : X → Y}
    (h : CompleteFor J U) : CompleteFor J (U.map g) := by
  intro A each
  rw [Filter.mem_map,Set.preimage_iInter]
  exact h (fun j=>g ⁻¹' A j) (fun j=>Filter.mem_map.mp (each j))

theorem complete_bind {U : Filter I} {T : I → Filter X}
    (hU : CompleteFor J U) (hT : ∀ i,CompleteFor J (T i)) :
    CompleteFor J (U.bind T) := by
  intro A each
  rw [Filter.mem_bind']
  have h := hU (fun j=>{i | A j∈T i}) (fun j=>Filter.mem_bind'.mp (each j))
  exact mem_of_superset h (fun i hi=>hT i A (fun j=>Set.mem_iInter.mp hi j))

noncomputable def decode [Nonempty I] (masks : I → Set X) (x : X) : I := by
  classical
  exact if h : ∃ i,x∈masks i then Classical.choose h else Classical.arbitrary I

theorem decode_mask [Nonempty I] {masks : I → Set X}
    (separate : ∀ i j x,x∈masks i → x∈masks j → i=j) {i : I} {x : X}
    (hx : x∈masks i) : decode masks x=i := by
  classical
  let h : ∃ j,x∈masks j := ⟨i,hx⟩
  unfold decode
  rw [dif_pos h]
  exact separate _ _ _ (Classical.choose_spec h) hx

theorem masked_decodes [Nonempty I] (U : Filter I) (T : I → Filter X)
    [∀ i,(T i).NeBot] (masks : I → Set X)
    (large : ∀ i,masks i∈T i)
    (separate : ∀ i j x,x∈masks i → x∈masks j → i=j) :
    (U.bind T).map (decode masks)=U := by
  have e (i : I) : (T i).map (decode masks)=pure i := by
    have hmask : ∀ᶠ x in T i, x∈masks i := large i
    have agree : decode masks =ᶠ[T i] fun _=>i :=
      hmask.mono (fun _ hx=>decode_mask separate hx)
    rw [Filter.map_congr agree,Filter.map_const]
  ext A
  rw [Filter.mem_map,Filter.mem_bind']
  have eq : {i | decode masks ⁻¹' A∈T i}=A := by
    ext i
    change decode masks ⁻¹' A∈T i ↔ i∈A
    rw [←Filter.mem_map,e]
    rfl
  rw [eq]

theorem common_marginal (U : Filter I) [U.NeBot] (T : I → Filter X) (g : X → Y)
    (W : Filter Y) (same : ∀ i,(T i).map g=W) :
    (U.bind T).map g=W := by
  ext A
  rw [Filter.mem_map,Filter.mem_bind']
  have eq : {i | g ⁻¹' A∈T i} = {i : I | A∈W} := by
    ext i
    change g ⁻¹' A∈T i ↔ A∈W
    rw [←Filter.mem_map,same]
  rw [eq]
  exact Filter.eventually_const

theorem completeness_iff_index [Nonempty I] (U : Filter I) (T : I → Filter X)
    [∀ i,(T i).NeBot] (masks : I → Set X)
    (large : ∀ i,masks i∈T i)
    (separate : ∀ i j x,x∈masks i → x∈masks j → i=j)
    (sections : ∀ i,CompleteFor J (T i)) :
    CompleteFor J (U.bind T) ↔ CompleteFor J U := by
  constructor
  · intro h
    have mapped := complete_map (g:=decode masks) h
    rwa [masked_decodes U T masks large separate] at mapped
  · intro h
    exact complete_bind h sections

end LogicUnity.TrackA.MaskedCompleteness

#print axioms LogicUnity.TrackA.MaskedCompleteness.masked_decodes
#print axioms LogicUnity.TrackA.MaskedCompleteness.completeness_iff_index
