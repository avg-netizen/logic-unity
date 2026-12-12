import LogicUnity.TrackA.DependentOrbitSwap
import Mathlib.Order.Filter.Map

/-! Retaining all functional graph tests fixes every dependent
site. Projection is then witnessed by the unchanged sites, so
the remaining independent sites can be assigned separately. -/
namespace LogicUnity.TrackA.GraphOrbitClassification

open Set Filter LogicUnity.TrackA.DependentOrbitSwap

variable {A B T X Y : Type*} {n : ℕ}

/-- A supported section of a projection is the unique way to
lift its marginal to that graph. No ultrafilter assumption is
needed for this uniqueness direction. -/
theorem graph_support_determines {P : Filter T} (drop : T → X) (section' : X → T)
    (support : ∀ᶠ t in P,section' (drop t)=t) :
    (P.map drop).map section'=P := by
  rw [Filter.map_map]
  calc
    P.map (section' ∘ drop)=P.map id := Filter.map_congr support
    _=P := Filter.map_id

def Graph (i : Fin (n+1)) (f : (Fin n → A) → A) : Set (Point A n) :=
  {t | t i=f (drop i t)}

theorem drop_graph_support {P : Filter (Point A n)} (i : Fin (n+1)) (f : (Fin n → A) → A)
    (h : Graph i f∈P) :
    ∀ᶠ t in P,Fin.insertNth i (f (drop i t)) (drop i t)=t := by
  filter_upwards [h] with t ht
  funext j
  by_cases eq : j=i
  · subst j
    exact (Fin.insertNth_apply_same _ _ _).trans ht.symm
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    rw [Fin.insertNth_apply_succAbove]
    rfl

theorem same_marginal_same_supported_graph (P Q : Filter (Point A n)) (i : Fin (n+1))
    (f : (Fin n → A) → A) (marginal : P.map (drop i)=Q.map (drop i))
    (hp : Graph i f∈P) (hq : Graph i f∈Q) :
    P=Q := by
  let s : (Fin n → A) → Point A n := fun xs=>Fin.insertNth i (f xs) xs
  calc
    P = (P.map (drop i)).map s := (graph_support_determines _ _ (drop_graph_support i f hp)).symm
    _ = (Q.map (drop i)).map s := congrArg (Filter.map s) marginal
    _ = Q := graph_support_determines _ _ (drop_graph_support i f hq)

def Independent (P : Filter (Point A n)) : Prop :=
  ∀ (i : Fin (n+1)) (f : (Fin n → A) → A),Graph i f∉P

theorem different_with_graph_agreement (P Q : Filter (Point A n))
    (marginal : ∀ i,P.map (drop i)=Q.map (drop i))
    (graph : ∀ i f,Graph i f∈P ↔ Graph i f∈Q) (ne : P≠Q) :
    Independent P ∧ Independent Q := by
  have hp : Independent P := by
    intro i f h
    exact ne (same_marginal_same_supported_graph P Q i f (marginal i) h ((graph i f).mp h))
  exact ⟨hp,fun i f h=>hp i f ((graph i f).mpr h)⟩

theorem independent_graph_agreement (P Q : Filter (Point A n))
    (hp : Independent P) (hq : Independent Q) (i : Fin (n+1)) (f : (Fin n → A) → A) :
    Graph i f∈P ↔ Graph i f∈Q :=
  ⟨fun h=>(hp i f h).elim,fun h=>(hq i f h).elim⟩

/-- A pointwise replacement that retains every grounded witness
has exact existential projections. The other inclusion uses
only the common marginal and each assigned type's monotonicity. -/
theorem projection_of_fixed_selectors
    (before after : Point B n → Filter (Point A n)) (i : Fin (n+1))
    (K : Set (Fin n → A) → Set (Fin n → B))
    (marginal : ∀ t,(before t).map (drop i)=(after t).map (drop i))
    (genuine : ∀ S,drop i '' {t | S∈before t}=K (drop i '' S))
    (cylinder : ∀ t P,P∈(before t).map (drop i) ↔ drop i t∈K P)
    (selectors : ∀ S t,S∈before t → ∃ w, S∈before w ∧ drop i w=drop i t ∧ after w=before w)
    (S : Set (Point A n)) :
    drop i '' {t | S∈after t}=K (drop i '' S) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    apply (cylinder t _).mp
    rw [marginal,Filter.mem_map]
    exact mem_of_superset ht (fun x hx=>Set.mem_image_of_mem (drop i) hx)
  · intro hy
    rw [←genuine] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    obtain ⟨w,hw,eq,h⟩ := selectors S t ht
    refine ⟨w,?_,eq⟩
    change S∈after w
    rwa [h]

end LogicUnity.TrackA.GraphOrbitClassification

#print axioms LogicUnity.TrackA.GraphOrbitClassification.different_with_graph_agreement
#print axioms LogicUnity.TrackA.GraphOrbitClassification.projection_of_fixed_selectors
