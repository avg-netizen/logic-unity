import LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest
namespace LogicUnity.CrossRepo.DotRecoverFullFiniteAgeScalar
open DotRecoverFullScalarProgram DotRecoverFullConstraintElimination
open DotRecoverFullCappedAction DotRecoverFullFiniteGraphTest
variable {K ι : Type} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [CompleteLinearOrder α] [WellFoundedLT α]

theorem vars_card (n : ℕ) : Fintype.card (Vars n)=n+1 := by
  induction n with
  | zero => decide
  | succ n IH =>
    change Fintype.card (Option (Vars n))=n+1+1
    rw [Fintype.card_option,IH]

noncomputable def slots : Vars (Fintype.card ι)≃Option ι := by
  classical
  let e := Fintype.equivOfCardEq (show Fintype.card (Vars (Fintype.card ι))=Fintype.card (Option ι) by rw [vars_card,Fintype.card_option])
  exact e.trans (Equiv.swap (e (sink (Fintype.card ι))) none)

theorem slots_sink :
    (slots (ι:=ι)) (sink (Fintype.card ι))=none := by
  classical
  unfold slots
  simp

noncomputable def position (i : ι) : Vars (Fintype.card ι) := (slots (ι:=ι)).symm (some i)

theorem slot_position (i : ι) : (slots (ι:=ι)) (position i)=some i :=
  (slots (ι:=ι)).apply_symm_apply _

/-- Extend a tuple into the finite network with a common roof
equal to the finite maximum of its points. -/
noncomputable def withRoof (x : ι→α) : Vars (Fintype.card ι)→α :=
  fun j=>match slots j with
    | none => Finset.univ.sup x
    | some i => x i

theorem roof_position (x : ι→α) (i : ι) : withRoof x (position i)=x i := by
  simp [withRoof,slot_position]

theorem roof_sink (x : ι→α) : withRoof x (sink (Fintype.card ι))=Finset.univ.sup x := by
  simp [withRoof,slots_sink]

theorem roof_all (x : ι→α) (j : Vars (Fintype.card ι)) :
    withRoof x j≤withRoof x (sink (Fintype.card ι)) := by
  rw [roof_sink]
  unfold withRoof
  split
  · exact le_rfl
  · exact Finset.le_sup (f:=x) (Finset.mem_univ _)

theorem sup_lt_top (x : ι→α) (B : (⊥:α)<⊤) (H : ∀ i,x i<⊤) :
    Finset.univ.sup x<⊤ := by
  have T (s : Finset ι) : s.sup x<⊤ := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using B
    | @insert i s N IH => rw [Finset.sup_insert];exact max_lt (H i) IH
  exact T _

noncomputable def orderConstraint (x : ι→α) (i j : ι) : Constraint K (Vars (Fintype.card ι)) :=
  if x i<x j then .lt (position i) (position j) else .le (position j) (position i)

noncomputable def graphConstraint (A : Capped K α) (x : ι→α) (w : K) (i j : ι) :
    Constraint K (Vars (Fintype.card ι)) :=
  if A.act w (x i)=x j then .eq w (position i) (position j)
  else if A.act w (x i)<x j then .before w (position i) (position j)
  else .after w (position i) (position j)

/-- Encode every order fact and every signed graph fact for a
finite program set; the false graph facts retain their actual
orientation rather than being dropped or replaced by a positive
subpattern. -/
noncomputable def constraints (A : Capped K α) (x : ι→α) (W : List K) :
    List (Constraint K (Vars (Fintype.card ι))) := by
  classical
  exact (Finset.univ.toList.flatMap fun i : ι=>Finset.univ.toList.map fun j : ι=>orderConstraint x i j) ++
    (W.flatMap fun w=>Finset.univ.toList.flatMap fun i : ι=>Finset.univ.toList.map fun j : ι=>graphConstraint A x w i j)

theorem order_mem (A : Capped K α) (x : ι→α) (W : List K) (i j : ι) :
    orderConstraint x i j∈constraints A x W := by
  classical
  exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩))

theorem graph_mem (A : Capped K α) (x : ι→α) (W : List K) {w : K} (H : w∈W) (i j : ι) :
    graphConstraint A x w i j∈constraints A x W := by
  classical
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨w,H,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩⟩))

theorem source_holds (A : Capped K α) (x : ι→α) (W : List K) :
    ∀ c∈constraints A x W,Holds A (withRoof x) c := by
  classical
  intro c C
  rcases List.mem_append.mp C with C|C
  · obtain ⟨i,_,C⟩:=List.mem_flatMap.mp C
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp C
    unfold orderConstraint
    split
    · rename_i H
      simpa [Holds,roof_position] using H
    · rename_i H
      simpa [Holds,roof_position] using le_of_not_gt H
  · obtain ⟨w,_,C⟩:=List.mem_flatMap.mp C
    obtain ⟨i,_,C⟩:=List.mem_flatMap.mp C
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp C
    unfold graphConstraint
    split
    · rename_i E
      simpa [Holds,roof_position] using E
    · rename_i E
      split
      · rename_i L
        simpa [Holds,roof_position] using L
      · rename_i L
        simpa [Holds,roof_position] using lt_of_le_of_ne (le_of_not_gt L) (Ne.symm E)

/-- Every finite signed graph/order observation transfers if the
two capped actions have the same scalar-expression success test.
This is the precise scalar reduction of the original RECOVER
observation definition. -/
theorem age_transfer {β : Type*} [CompleteLinearOrder β] [WellFoundedLT β]
    (A : Capped K α) (B : Capped K β) (Small : (⊥:α)<⊤)
    (C : ∀ w : Expr (Prim K),eval A.primitive w ⊥<⊤↔eval B.primitive w ⊥<⊤)
    (x : ι→α) (X : ∀ i,x i<⊤) (W : List K) :
    ∃ y : ι→β,(∀ i,y i<⊤) ∧ (∀ i j,x i<x j↔y i<y j) ∧
      ∀ w∈W,∀ i j,A.act w (x i)=x j↔B.act w (y i)=y j := by
  classical
  have H := (graph_transfer A B C (Fintype.card ι) (constraints A x W)).mp
    ⟨withRoof x,roof_all x,by rw [roof_sink];exact sup_lt_top x Small X,source_holds A x W⟩
  obtain ⟨Y,R,L,E⟩:=H
  let y (i : ι) := Y (position i)
  refine ⟨y,fun i=>(R (position i)).trans_lt L,?_ ,?_⟩
  · intro i j
    have F := E _ (order_mem A x W i j)
    unfold orderConstraint at F
    split at F
    · rename_i G
      exact iff_of_true G F
    · rename_i G
      exact iff_of_false G (not_lt_of_ge F)
  · intro w M i j
    have F := E _ (graph_mem A x W M i j)
    unfold graphConstraint at F
    split at F
    · rename_i G
      exact iff_of_true G F
    · rename_i G
      split at F
      · exact iff_of_false G (ne_of_lt F)
      · exact iff_of_false G (ne_of_gt F)

#print axioms age_transfer
end LogicUnity.CrossRepo.DotRecoverFullFiniteAgeScalar
