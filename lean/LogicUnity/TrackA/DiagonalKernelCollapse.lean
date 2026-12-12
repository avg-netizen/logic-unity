import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Map

/-! A diagonal-complete limit of only κ-many co-bounded
sections cannot mix distinct sections. Index normality is
not needed for this direction. -/
namespace LogicUnity.TrackA.DiagonalKernelCollapse

open Filter Set

variable {I K : Type*} [LT K]

def DiagonalComplete (D : Filter K) : Prop :=
  ∀ A : K → Set K,(∀ i,A i∈D) → {x | ∀ i<x,x∈A i}∈D

omit [LT K] in
private theorem separate_ultrafilter {D T : Ultrafilter K} (ne : T≠D) :
    ∃ A : Set K,A∈D ∧ A∉T := by
  by_contra! h
  have le : (T : Filter K)≤(D : Filter K) := fun A hA=>h A hA
  exact ne (Ultrafilter.eq_of_le le)

/-- Every tail is needed only on an index-large set, and
only above the code of that respective section. -/
theorem diagonal_bind_constant (U : Filter I) (T : I → Ultrafilter K) (D : Ultrafilter K)
    (code : I → K) (inj : Function.Injective code)
    (tails : ∀ᶠ i in U,{x | code i<x}∈T i)
    (diagonal : DiagonalComplete (D : Filter K))
    (image : U.bind (fun i=>(T i : Filter K))=(D : Filter K)) :
    ∀ᶠ i in U,T i=D := by
  classical
  let exclude (i : I) : Set K :=
    if h : T i≠D then Classical.choose (separate_ultrafilter h) else univ
  have dmem (i : I) : exclude i∈D := by
    by_cases h : T i≠D
    · unfold exclude
      rw [dif_pos h]
      exact (Classical.choose_spec (separate_ultrafilter h)).1
    · unfold exclude
      rw [dif_neg h]
      exact Filter.univ_mem
  have missing (i : I) (ne : T i≠D) : exclude i∉T i := by
    unfold exclude
    rw [dif_pos ne]
    exact (Classical.choose_spec (separate_ultrafilter ne)).2
  let row (j : K) : Set K :=
    if h : ∃ i,code i=j then exclude (Classical.choose h) else univ
  have row_at (i : I) : row (code i)=exclude i := by
    let h : ∃ k,code k=code i := ⟨i,rfl⟩
    unfold row
    rw [dif_pos h,inj (Classical.choose_spec h)]
  have row_mem (j : K) : row j∈D := by
    by_cases h : ∃ i,code i=j
    · unfold row
      rw [dif_pos h]
      exact dmem _
    · unfold row
      rw [dif_neg h]
      exact Filter.univ_mem
  let Q : Set K := {x | ∀ j<x,x∈row j}
  have qD : Q∈(D : Filter K) := diagonal row row_mem
  rw [←image] at qD
  have qU : ∀ᶠ i in U,Q∈(T i : Filter K) := Filter.mem_bind'.mp qD
  apply (qU.and tails).mono
  rintro i ⟨hq,ht⟩
  by_contra ne
  have both : Q∩{x | code i<x}∈(T i : Filter K) := inter_mem hq ht
  apply missing i ne
  apply mem_of_superset both
  intro x hx
  simpa only [row_at] using hx.1 (code i) hx.2

omit [LT K] in
/-- Matching section labels are sufficient for the stated
marginal when they occupy an index-large set. -/
theorem bind_constant_of_eventually (U : Filter I) [U.NeBot]
    (T : I → Ultrafilter K) (D : Ultrafilter K)
    (same : ∀ᶠ i in U,T i=D) :
    U.bind (fun i=>(T i : Filter K))=(D : Filter K) := by
  ext S
  rw [Filter.mem_bind']
  constructor
  · intro h
    change ∀ᶠ i in U,S∈(T i : Filter K) at h
    obtain ⟨i,hi,eq⟩ := (h.and same).exists
    rwa [eq] at hi
  · intro h
    exact same.mono (fun i eq=>by rw [eq]; exact h)

theorem diagonal_bind_iff (U : Filter I) [U.NeBot] (T : I → Ultrafilter K) (D : Ultrafilter K)
    (code : I → K) (inj : Function.Injective code)
    (tails : ∀ᶠ i in U,{x | code i<x}∈T i)
    (diagonal : DiagonalComplete (D : Filter K)) :
    U.bind (fun i=>(T i : Filter K))=(D : Filter K) ↔ ∀ᶠ i in U,T i=D :=
  ⟨diagonal_bind_constant U T D code inj tails diagonal,bind_constant_of_eventually U T D⟩

end LogicUnity.TrackA.DiagonalKernelCollapse

#print axioms LogicUnity.TrackA.DiagonalKernelCollapse.diagonal_bind_constant
#print axioms LogicUnity.TrackA.DiagonalKernelCollapse.diagonal_bind_iff
