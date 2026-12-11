import LogicUnity.Lanes.AstraC4.OrderActualThreeComponents
import LogicUnity.Lanes.AstraC4.OrderedMiddleExclusion
import LogicUnity.Lanes.AstraC4.PairEndFiltration

/-! A bare two-element support class with singleton complement yields
an ordered layout. Strictness rules out the middle position without
requiring the order or the singleton embeddings in the hypothesis. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

private def singleCoord (a : Fin 4) : Fin 1 ↪ Fin 4 :=
  ⟨fun _=>a,fun _ _ _=>Subsingleton.elim _ _⟩

private theorem range_singleCoord (a i : Fin 4) : i∈Set.range (singleCoord a) ↔ i=a :=
  ⟨fun ⟨_,h⟩=>h.symm,fun h=>⟨0,h.symm⟩⟩

private def pairSize : Fin 3 → ℕ := Fin.cases 2 (fun _=>1)

private def pairBlocks (pair : Fin 2 ↪ Fin 4) (rest : Fin 2→Fin 4) (k : Fin 3) :
    Fin (pairSize k) ↪ Fin 4 :=
  Fin.cases (motive:=fun k=>Fin (pairSize k) ↪ Fin 4) pair (fun j=>singleCoord (rest j)) k

private theorem class_refl' (I : MatrixInterp 4) (i : Fin 4) : InClass I i i :=
  ⟨returns_refl I i,returns_refl I i⟩

private theorem pair_complement_order (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4)
    (o : Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j) :
    ∃ rest : Fin 2→Fin 4, ∃ e : Fin 3 ≃ Fin 3,
      Nonempty (ThreeComponentOrder I
        (pairBlocks pair rest (e 0)) (pairBlocks pair rest (e 1)) (pairBlocks pair rest (e 2))) := by
  classical
  have card : Fintype.card {i : Fin 4 // i∉Set.range pair}=2 := by
    rw [Fintype.card_subtype_compl]
    change Fintype.card (Fin 4)-Fintype.card (Set.range pair)=2
    rw [Fintype.card_range pair]
    decide
  let restE := (Fintype.equivFinOfCardEq card).symm
  let rest (i : Fin 2) : Fin 4 := (restE i).val
  let rep : Fin 3 → Fin 4 := Fin.cases o rest
  have prop (i : Fin 2) : rest i∉Set.range pair := (restE i).prop
  have rest_inj : Function.Injective rest := fun _ _ h=>restE.injective (Subtype.ext h)
  have inP : o∈Set.range pair := (actual o).mp (class_refl' I o)
  have outClass (i : Fin 2) (j : Fin 4) : InClass I (rest i) j ↔ j=rest i :=
    ⟨fun h=>(outside _ (prop i) _ h).symm,fun h=>h.symm ▸ class_refl' I (rest i)⟩
  have cover (i : Fin 4) : ∃ k, InClass I (rep k) i := by
    by_cases h : i∈Set.range pair
    · exact ⟨0,(actual i).mpr h⟩
    · obtain ⟨j,eq⟩ := restE.surjective ⟨i,h⟩
      have key : rest j=i := congrArg Subtype.val eq
      exact ⟨j.succ,(outClass j i).mpr key.symm⟩
  have distinct (k l : Fin 3) (h : InClass I (rep k) (rep l)) : k=l := by
    refine Fin.cases ?_ (fun i=>?_) k h
    · refine Fin.cases (fun _=>rfl) (fun j h=>?_) l
      exact (prop j ((actual _).mp h)).elim
    · refine Fin.cases (fun h=>?_) (fun j h=>?_) l
      · exact (prop i (((outClass i o).mp h) ▸ inP)).elim
      · exact congrArg Fin.succ (rest_inj ((outClass i (rest j)).mp h).symm)
  have exactBlocks (k : Fin 3) (i : Fin 4) : InClass I (rep k) i ↔ i∈Set.range (pairBlocks pair rest k) :=
    Fin.cases (actual i) (fun j=>(outClass j i).trans (range_singleCoord _ _).symm) k
  exact ⟨rest,order_actual_three_components I pairSize (pairBlocks pair rest) rep cover distinct exactBlocks⟩

/-- The selected actual pair appears in one of the three positions
after sorting its two singleton complement coordinates. -/
theorem actual_pair_three_positions (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4)
    (o : Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j) :
    (∃ s t : Fin 1 ↪ Fin 4, Nonempty (ThreeComponentOrder I pair s t)) ∨
      (∃ s t : Fin 1 ↪ Fin 4, Nonempty (ThreeComponentOrder I s pair t)) ∨
      (∃ s t : Fin 1 ↪ Fin 4, Nonempty (ThreeComponentOrder I s t pair)) := by
  obtain ⟨rest,e,⟨ord⟩⟩ := pair_complement_order I pair o actual outside
  have h01 : e 0≠e 1 := fun h=> (by decide : (0:Fin 3)≠1) (e.injective h)
  have h02 : e 0≠e 2 := fun h=> (by decide : (0:Fin 3)≠2) (e.injective h)
  have h12 : e 1≠e 2 := fun h=> (by decide : (1:Fin 3)≠2) (e.injective h)
  generalize e 0=a at ord h01 h02
  generalize e 1=b at ord h01 h12
  generalize e 2=c at ord h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  all_goals first
    | exact Or.inl ⟨_,_,⟨ord⟩⟩
    | exact Or.inr (Or.inl ⟨_,_,⟨ord⟩⟩)
    | exact Or.inr (Or.inr ⟨_,_,⟨ord⟩⟩)

/-- Strict orientation requires an end-position pair, even when only
the unordered actual two-state class was supplied. -/
theorem strict_actual_pair_is_at_an_end (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1≤I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (o : Fin 4)
    (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j) :
    (∃ s t : Fin 1 ↪ Fin 4, Nonempty (ThreeComponentOrder I pair s t)) ∨
      (∃ s t : Fin 1 ↪ Fin 4, Nonempty (ThreeComponentOrder I s t pair)) := by
  rcases actual_pair_three_positions I pair o actual outside with first|⟨s,t,⟨mid⟩⟩|last
  · exact Or.inl first
  · exact (no_strict_of_ordered_middle_pair I hw h00 s t pair mid o actual r hs).elim
  · exact Or.inr last

/-- With an unordered actual two-state class and singleton complement,
the only strict ordered residuals are QPN and NPQ, each with both
adjacent digit links. This does not assume a choice of ordering. -/
theorem strict_actual_pair_end_patterns (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1≤I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (o : Fin 4)
    (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j) :
    (∃ s t : Fin 1 ↪ Fin 4, Nonempty (ThreeComponentOrder I pair s t) ∧
      leading I .t (s 0) (s 0) ≠ leading I .f (s 0) (s 0) ∧
      leading I .t (t 0) (t 0) = leading I .f (t 0) (t 0) ∧
      (∃ a, IsDigit a ∧ ∃ j, 0 < leading I a (s 0) (pair j)) ∧
      (∃ a, IsDigit a ∧ 0 < leading I a (t 0) (s 0))) ∨
    (∃ s t : Fin 1 ↪ Fin 4, Nonempty (ThreeComponentOrder I s t pair) ∧
      leading I .t (s 0) (s 0) = leading I .f (s 0) (s 0) ∧
      leading I .t (t 0) (t 0) ≠ leading I .f (t 0) (t 0) ∧
      (∃ a, IsDigit a ∧ 0 < leading I a (t 0) (s 0)) ∧
      (∃ a, IsDigit a ∧ ∃ j, 0 < leading I a (pair j) (t 0))) := by
  rcases strict_actual_pair_is_at_an_end I hw h00 hs pair o actual outside with ⟨s,t,⟨ord⟩⟩|⟨s,t,⟨ord⟩⟩
  · exact Or.inl ⟨s,t,⟨ord⟩,
      strict_rightmost_pair_middle_unequal I hw h00 hs pair s t ord o actual,
      strict_three_component_last_singleton_matching I hw h00 hs pair s t ord,
      strict_rightmost_pair_pair_link I hw h00 hs pair s t ord o actual,
      strict_rightmost_pair_singleton_link I hw h00 hs pair s t ord o actual⟩
  · obtain ⟨sm,tu⟩ := strict_leftmost_pair_singleton_pattern I hw h00 hs s t pair ord o actual
    obtain ⟨left,right⟩ := strict_leftmost_pair_adjacent_links I hw h00 hs s t pair ord o actual
    exact Or.inr ⟨s,t,⟨ord⟩,sm,tu,left,right⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.actual_pair_three_positions
#print axioms LogicUnity.Lanes.AstraC4.strict_actual_pair_is_at_an_end

#print axioms LogicUnity.Lanes.AstraC4.strict_actual_pair_end_patterns
