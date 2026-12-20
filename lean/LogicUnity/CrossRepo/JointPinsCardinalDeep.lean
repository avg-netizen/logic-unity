import LogicUnity.CrossRepo.JointPinsCardinalResidual

/-!
# Reduced obstruction for failure at one omitted seed

The independence obstruction can be restricted to the remaining
probes. For a row this requires width at least two. At width two
the variable must occupy a first position or both middle positions.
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
namespace Traces.Width
variable {H : Set Ω} {F : Set (IterUlt M)}

theorem stable_zone (h : H ∈ M.U) (u : ∀ P, Basic P → Uniform M (family Ω P) H) :
    Stable M H (zone M) dropFirst := by
  classical
  constructor
  · intro φ x m
    induction φ with
    | neg φ ih =>
      obtain ⟨c,v⟩ := ih
      exact ⟨c,fun a p l => not_congr (v a p l)⟩
    | and φ ψ ih jh =>
      obtain ⟨c,v⟩ := ih
      obtain ⟨d,w⟩ := jh
      exact ⟨max c d,fun a p l => and_congr
        (v a p (lt_of_le_of_lt (le_max_left _ _) l))
        (w a p (lt_of_le_of_lt (le_max_right _ _) l))⟩
    | _ => exact basic_fm h u _ x m (fun _ => trivial)
  intro n x y m l
  let B := ((List.range (n+1)).map x ++ (List.range (n+1)).map y).toFinset
  have v : (B : Set I) ⊆ zone M := by
    intro p q
    rcases List.mem_append.mp (List.mem_toFinset.mp q) with r|r
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
      exact m _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
    exact l _
  obtain ⟨L,z,e⟩ := positions x (n+1)
  obtain ⟨K,r,g⟩ := positions y (n+1)
  let P : Probe := .inr (n,L,K)
  have t (b) : E n (dropFirst b ∘ x) (dropFirst b ∘ y) ↔ truth P (konst M b) z r :=
    row_congr (fun i l => e b i (Nat.lt_succ_of_le l)) (fun i l => g b i (Nat.lt_succ_of_le l))
  have k (i : ℕ) (a : i ≤ n) : x i ∈ B ∧ y i ∈ B := by
    have o := List.mem_range.mpr (Nat.lt_succ_of_le a)
    exact ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem o)),
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem o))⟩
  obtain ⟨c,w⟩ := eventual (p:=E n x y) h u P (by trivial) z r
    (Filter.mem_of_superset (finite_return B v) fun b f => (DiagramOn.rows f n x y k).trans (t b))
  exact ⟨c,fun b p l => (w b p l).trans (t b).symm⟩

theorem single_retraction (h : ¬ Residual M) (b : #F < Order.cof D)
    (w : F ⊆ insert (s 1) (Set.range (kShift M))) :
    ∃ g, Function.LeftInverse g (kShift M) ∧ DiagramOn F g := by
  obtain ⟨H,m,u⟩ := basic_common h
  exact (stable_zone m u).retract (.inl rfl) m returns b fun _ p => zone_slices (w p)

theorem single_failure (b : #F < Order.cof D)
    (w : F ⊆ insert (s 1) (Set.range (kShift M))) (n : ¬ Signed F) : Residual M := by
  by_contra h
  obtain ⟨_,e,d⟩ := single_retraction h b w
  obtain ⟨r,t,l⟩ := application_of_retraction e d
  exact n ⟨r,l,t⟩

theorem single_exact (h : ¬ Residual M) :
    IsLeast {c | ∃ F : Set I, F ⊆ insert (s 1) (Set.range (kShift M)) ∧
      ¬ Signed F ∧ #F = c} (Order.cof D) := by
  obtain ⟨F,t,n,e⟩ := (exact_order_threshold M).1
  refine ⟨⟨F,t,fun v => n v.order,e⟩,?_⟩
  rintro _ ⟨F,u,r,rfl⟩
  exact le_of_not_gt fun l => h (single_failure l u r)

theorem row_depth (h : Deep (.inr (n,L,K))) : 2 ≤ n := by
  cases n with
  | zero => exact (h trivial).elim
  | succ m =>
    by_contra r
    obtain rfl : m = 0 := by omega
    exact (h ⟨fun i p => (Nat.not_lt_zero i p).elim,fun _ _ => rfl⟩).elim

end Traces.Width

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.stable_zone
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.single_retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.single_failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.single_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.row_depth
