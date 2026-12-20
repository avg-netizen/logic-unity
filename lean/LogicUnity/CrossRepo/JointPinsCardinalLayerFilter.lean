import LogicUnity.CrossRepo.JointPinsCardinalLayerMatrix

/-!
# When the restricted threshold equals the unrestricted gap number

It suffices that every measure-one set contain a tail of an
intersection of fewer than κ allowed sets. There is no restriction
on the arity, syntax or sign of the probes used for different sets.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

variable {A : Set (Set Ω)} {n : ℕ} {z : IterUlt M}

theorem constant (T : Set Ω) (l : z < s (n+1)) :
    Reads M n (fun _ => T) z ↔ MemLift M T z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨f,rfl⟩ := below_unary l
    exact reads_zero M _ f
  | succ n ih =>
    have e : up M (s (n+1)) = s (n+1+1) := shift_seed _ _ succ_strict _
    rw [←e,lt_up] at l
    rw [Reads,slice_lift]
    constructor <;> intro u <;>
      refine Filter.mem_of_superset (M.U.inter_mem u l) fun _ t => ?_
    · exact (ih t.2).mp t.1
    exact (ih t.2).mpr t.1

theorem hits_allowed (b : #A < number M n) (t : A ⊆ Allowed M) : Hits M n A := by
  let B := (fun T => fun _ : Ω => T) '' A
  have w : Solves M n B := by
    by_contra h
    apply b.not_ge
    refine le_trans ((matrix_first M n).2 ⟨B,rfl,?_,h⟩) mk_image_le
    rintro _ ⟨T,m,rfl⟩ _
    exact t m
  obtain ⟨y,g,k,u⟩ := solves.mp w
  exact ⟨y,g,k,fun T m => (constant T k).mp (u _ ⟨T,m,rfl⟩)⟩

theorem powers_small {α : Type u} (b : #α < #Ω) {N : ℕ}
    (T : α → Set (Fin N → Ω)) (w : ∀ i, prodMem M N (T i)) :
    prodMem M N {t | ∀ i, t ∈ T i} := by
  induction N with
  | zero => exact w
  | succ N ih =>
    let Y (i) := {a | prodMem M N {t | Fin.cons a t ∈ T i}}
    have m : ∀ S ∈ Set.range Y, S ∈ M.U := by
      rintro _ ⟨i,rfl⟩
      exact w i
    refine Filter.mem_of_superset (small_intersection m (mk_range_le.trans_lt b)) fun a h => ?_
    let R (i : α) : Set (Fin N → Ω) := {t | Fin.cons a t ∈ T i}
    exact ih R (fun i => h _ (Set.mem_range_self i))

theorem lift_small (b : #A < #Ω) (w : ∀ T ∈ A, MemLift M T z) :
    MemLift M {a | ∀ T ∈ A, a ∈ T} z := by
  rw [←rep_spec z] at w ⊢
  have u := powers_small (M:=M) b (fun i : A => {t | (rep z).fn t ∈ i.val})
    (fun i => w _ i.property)
  refine prodMem_mono M ?_ u
  exact fun _ h T m => h ⟨T,m⟩

def Generates (M : NormalMeasure Ω) (A : Set (Set Ω)) :=
  ∀ S ∈ A, ∃ B ⊆ Allowed M, #B < #Ω ∧ ∃ d, ∀ a, d < a → (∀ T ∈ B, a ∈ T) → a ∈ S

theorem hits_generated (h : Generates M A) (b : #A < number M n) :
    Hits M n A := by
  choose B p u d q using fun i : A => h _ i.property
  have l := ((selector_bounds M).1.trans_le (gap_bounds M n).1).trans_le (bounds M n).1
  haveI := infinite_base M
  have c := (aleph0_le_mk Ω).trans (le_max_left (#Ω) (#A))
  have t : #(⋃ i, B i) < number M n := (mk_iUnion_le B).trans_lt
    ((mul_le_of_le c (le_max_right _ _) (ciSup_le' fun i =>
      (u i).le.trans (le_max_left _ _))).trans_lt (max_lt l b))
  obtain ⟨y,g,k,v⟩ := hits_allowed t (Set.iUnion_subset p)
  refine ⟨y,g,k,fun S m => ?_⟩
  let i : A := ⟨S,m⟩
  have r := lift_small (z:=y) (u i) (fun T e => v _ (Set.mem_iUnion.mpr ⟨i,e⟩))
  exact eventually_lift g r ⟨d i,fun a u l => q i a l u⟩

theorem cofinal (h : ∀ S ∈ M.U, ∃ B ⊆ Allowed M, #B < #Ω ∧
      ∃ d, ∀ a, d < a → (∀ T ∈ B, a ∈ T) → a ∈ S) (n : ℕ) :
    number M n = gapSize M n := by
  obtain ⟨A,e,u,r⟩ := (gap_least M n).1
  exact le_antisymm (le_of_not_gt fun t =>
    r (hits_generated (fun S m => h _ (u S m)) (e.trans_lt t))) (bounds M n).1

theorem signed_of_cofinal (h : ∀ S ∈ M.U, ∃ B ⊆ Allowed M, #B < #Ω ∧
      ∃ d, ∀ a, d < a → (∀ T ∈ B, a ∈ T) → a ∈ S) :
    threshold M = gapSize M 2 :=
  le_antisymm ((hierarchy M).2.1.trans_eq (cofinal h 2)) (hierarchy M).1

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.hits_allowed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.lift_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.hits_generated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.signed_of_cofinal
