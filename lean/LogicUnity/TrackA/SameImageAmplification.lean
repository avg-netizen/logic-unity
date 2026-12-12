import LogicUnity.TrackA.MaskedCompleteness
import LogicUnity.TrackA.NormalFactorBound

/-! The original conflict does not need a normal target or
sequence-coded sections. Only many distinct maps with the
same rigid image and the indicated small intersections. -/
namespace LogicUnity.TrackA.SameImageAmplification

open Filter Set LogicUnity.TrackA.MaskedCompleteness

variable {I J X Y : Type*}

def masks [LT I] (f : I → X → Y) (i : I) : Set (X×Y) :=
  {p | p.2=f i p.1 ∧ ∀ j<i,f j p.1≠f i p.1}

theorem mask_large [LT I] (V : Filter X) (f : I → X → Y)
    (complete : ∀ i,CompleteFor {j : I // j<i} V)
    (distinct : ∀ j i,j<i → ∀ᶠ x in V,f j x≠f i x) (i : I) :
    masks f i ∈ V.map (fun x=>(x,f i x)) := by
  rw [Filter.mem_map]
  have h := complete i (fun j=>{x | f j.1 x≠f i x}) (fun j=>distinct j.1 i j.2)
  apply mem_of_superset h
  intro x hx
  refine ⟨rfl,?_⟩
  intro j ji
  exact Set.mem_iInter.mp hx ⟨j,ji⟩

theorem mask_disjoint [LinearOrder I] (f : I → X → Y) (i j : I) (p : X×Y)
    (hi : p∈masks f i) (hj : p∈masks f j) : i=j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (hj.2 _ lt (hi.1.symm.trans hj.1)).elim
  · exact eq
  · exact (hi.2 _ gt (hj.1.symm.trans hi.1)).elim

theorem no_large_injective_if_two [Nonempty Y] (V : Filter X) (D : Filter Y)
    (f g : X → Y) (samef : V.map f=D) (sameg : V.map g=D)
    (different : ¬(f =ᶠ[V] g))
    (rigid : ∀ h : Y → Y,D.map h=D → ∀ᶠ y in D,h y=y)
    (A : Set X) (large : A∈V) :
    ¬ InjOn f A := by
  intro inj
  apply different
  exact LogicUnity.TrackA.NormalFactorBound.same_kernel_same_factor V D f g A large
    (fun x hx y hy eq=>congrArg g (inj hx hy eq)) samef sameg rigid

def sumFilter (U : Filter I) (V : I → Filter X) : Filter (I×X) :=
  U.bind (fun i=>(V i).map (Prod.mk i))

theorem sum_maps (U : Filter I) [U.NeBot] (V : I → Filter X)
    (g : I → X → Y) (D : Filter Y)
    (same : ∀ᶠ i in U,(V i).map (g i)=D) :
    (sumFilter U V).map (fun t=>g t.1 t.2)=D := by
  ext A
  rw [Filter.mem_map,sumFilter,Filter.mem_bind']
  change (∀ᶠ i in U,g i ⁻¹' A∈V i) ↔ A∈D
  have e : ∀ᶠ i in U,g i ⁻¹' A∈V i ↔ A∈D := by
    apply same.mono
    intro i hi
    rw [←Filter.mem_map,hi]
  exact (Filter.eventually_congr e).trans Filter.eventually_const

theorem sum_distinguishes (U : Filter I) (V : I → Filter X)
    (f g : I → X → Y) (diff : ∀ᶠ i in U,∀ᶠ x in V i,f i x≠g i x)
    [U.NeBot] [∀ i,(V i).NeBot] :
    ¬ ((fun t : I×X=>f t.1 t.2) =ᶠ[sumFilter U V] (fun t=>g t.1 t.2)) := by
  intro h
  have v : ∀ᶠ i in U,∀ᶠ x in V i,f i x=g i x := by
    change {t : I×X | f t.1 t.2=g t.1 t.2}∈sumFilter U V at h
    rw [sumFilter,Filter.mem_bind'] at h
    exact h
  obtain ⟨i,hi,hj⟩ := (v.and diff).exists
  obtain ⟨x,he,hn⟩ := (hi.and hj).exists
  exact hn he

end LogicUnity.TrackA.SameImageAmplification

#print axioms LogicUnity.TrackA.SameImageAmplification.mask_disjoint
#print axioms LogicUnity.TrackA.SameImageAmplification.no_large_injective_if_two
#print axioms LogicUnity.TrackA.SameImageAmplification.sum_maps
