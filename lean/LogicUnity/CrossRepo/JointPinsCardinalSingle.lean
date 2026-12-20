import LogicUnity.CrossRepo.JointPinsCardinalStability

/-!
# What an early failure with just one omitted point would imply

A failure below the order threshold on old points and seed one
forces one fixed formula or joint-pin row to shatter every finite
increasing tuple of a measure-one subset of the ground order. This
uses the unexpanded language. The parameters witnessing each pattern
are themselves points of the ground order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
local notation "D" => Set.Iio (s 1)
namespace Traces
variable {H : Set Ω} {F : Set (IterUlt M)}

theorem stable_zone (h : H ∈ M.U) (u : ∀ P, Uniform M (family Ω P) H) :
    Stable M H (zone M) dropFirst := by
  classical
  constructor
  · intro φ x m
    let B := ((List.range (bd φ)).map x).toFinset
    have v : (B : Set I) ⊆ zone M := by
      intro p l
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp l)
      exact m _
    apply fm_tail h u
    refine Filter.mem_of_superset (finite_return B v) fun b r => ?_
    exact DiagramOn.formulas r φ x (fun i l => List.mem_toFinset.mpr
      (List.mem_map_of_mem (List.mem_range.mpr l)))
  intro n x y m l
  let B := ((List.range (n+1)).map x ++ (List.range (n+1)).map y).toFinset
  have v : (B : Set I) ⊆ zone M := by
    intro p q
    rcases List.mem_append.mp (List.mem_toFinset.mp q) with r|r
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
      exact m _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
    exact l _
  apply row_tail h u
  refine Filter.mem_of_superset (finite_return B v) fun b r => DiagramOn.rows r n x y ?_
  intro i k
  have t := List.mem_range.mpr (Nat.lt_succ_of_le k)
  exact ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem t)),
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem t))⟩

theorem zone_slices {p : I} (h : p ∈ insert (s 1) (Set.range (kShift M))) :
    {a | slice p a ∈ zone M} ∈ M.U := by
  rcases h with rfl|⟨z,rfl⟩
  · have t : up M (s 0) = s 1 := shift_seed M _ succ_strict 0
    rw [←t]
    exact Filter.mem_of_superset (slice_up (s 0)) fun _ v => .inl v
  exact Filter.mem_of_superset (slice_k z) fun _ v => .inr ⟨_,Eq.symm v⟩

theorem single_retraction (h : ¬ Independent M) (b : #F < Order.cof D)
    (w : F ⊆ insert (s 1) (Set.range (kShift M))) :
    ∃ g, Function.LeftInverse g (kShift M) ∧ DiagramOn F g := by
  obtain ⟨H,m,u⟩ := common h
  exact (stable_zone m u).retract (.inl rfl) m returns b fun _ p => zone_slices (w p)

theorem single_failure (b : #F < Order.cof D)
    (w : F ⊆ insert (s 1) (Set.range (kShift M))) (n : ¬ Signed F) : Independent M := by
  by_contra h
  obtain ⟨_,e,d⟩ := single_retraction h b w
  obtain ⟨r,t,l⟩ := application_of_retraction e d
  exact n ⟨r,l,t⟩

theorem single_exact (h : ¬ Independent M) :
    IsLeast {c | ∃ F : Set I, F ⊆ insert (s 1) (Set.range (kShift M)) ∧
      ¬ Signed F ∧ #F = c} (Order.cof D) := by
  obtain ⟨F,t,n,e⟩ := (exact_order_threshold M).1
  refine ⟨⟨F,t,fun v => n v.order,e⟩,?_⟩
  rintro _ ⟨F,u,r,rfl⟩
  exact le_of_not_gt fun l => h (single_failure l u r)

theorem sharp_alternative (C : Direct.Coding Ω) (h : gapSize M 2 < Order.cof D) :
    Independent M ∨ ∃ F : Set I, F ⊆ insert (s 1) (Set.range (kShift M)) ∧
      #F = gapSize M 2 ∧ Signed F ∧ ¬ Direct.Expanded 2 C.one F := by
  obtain ⟨F,t,e,v⟩ := (C.restricted M 2).1
  by_cases d : Signed F
  · exact .inr ⟨F,t,e,d,v⟩
  exact .inl (single_failure (e.trans_lt h) t d)

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.stable_zone
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.single_retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.single_failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.single_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.sharp_alternative
