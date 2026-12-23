import LogicUnity.CrossRepo.DotWitnessReverseAtomicFiber
import LogicUnity.CrossRepo.DotWitnessReverseWindowExclusion

namespace LogicUnity.CrossRepo.DotWitnessReverseBoundedCertificate

open LogicUnity.TrackA.Raw AppDyadicCritical RealizeCompletion
open RealizeTapeRecognition RealizeTapeMinimum RealizeTapePointwise RoadmapFront
open DotWitnessReversePartialCut DotWitnessReverseAtomicFiber
open DotWitnessReverseWindowExclusion

variable {P : Pat} {k t : ℕ}

def localMin (P : Pat) (n : ℕ) (y : List ℕ) : Prop :=
  y ∈ pool P n ∧ ∀ z ∈ pool P n, below z y → z = y

instance (P : Pat) (n : ℕ) (y : List ℕ) : Decidable (localMin P n y) := by
  unfold localMin
  infer_instance

theorem local_min_iff {P : Pat} {n : ℕ} {y : List ℕ} :
    localMin P n y ↔ MinimalChart P y ∧ ∀ i ∈ y, i ≤ n := by
  constructor
  · rintro ⟨Y,F⟩
    obtain ⟨A,B⟩ := in_pool.mp Y
    refine ⟨⟨A,?_⟩,B⟩
    intro z Z L
    have E := (pointwise_iff L.length_eq).mp L
    apply F z _ (fun _ i => E _ (List.mem_range.mp i))
    apply in_pool.mpr
    refine ⟨Z,?_⟩
    intro v V
    obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp V
    have T := E j J
    rw [read_pos J, read_pos (J.trans_eq L.length_eq)] at T
    exact T.trans (B _ (List.getElem_mem _))
  · rintro ⟨⟨A,B⟩,D⟩
    refine ⟨in_pool.mpr ⟨A,D⟩,?_⟩
    intro z Z L
    have C := (in_pool.mp Z).1
    apply B z C
    exact (pointwise_iff (C.length.trans A.length.symm)).mpr
      (fun _ j => L _ (List.mem_range.mpr j))

/-- This test searches only up to the given old chart's final coordinate,
not the global budget for the completed tape. It makes no initial-model
queries; the model is used only in the correctness theorem. -/
def certificate (P : Pat) (k t : ℕ) (xs : List ℕ) (r : ℕ) : Prop :=
  let Q := cutTape P k [t]
  let n := last xs
  ¬ localMin P n xs ∧ ∃ y ∈ pool Q n,
    cutProject P k 1 y = xs ∧ newValue k y = r ∧ localMin Q n y

instance (P : Pat) (k t : ℕ) (xs : List ℕ) (r : ℕ) :
    Decidable (certificate P k t xs r) := by
  unfold certificate
  infer_instance

theorem exact_certificate (H : Leveled) (C : Cut P k [t])
    (xs : List ℕ) (r : ℕ) :
    certificate P k t xs r ↔ Wedge H C xs r ∧ xs ∉ front H P := by
  constructor
  · rintro ⟨D,y,_,E,R,M⟩
    have F := (exact_front H).mpr (local_min_iff.mp M).1
    have W := (wedge_iff H C).mpr ⟨y,F,E,R⟩
    refine ⟨W,?_⟩
    intro L
    exact D (local_min_iff.mpr ⟨(exact_front H).mp L,fun _ V => le_last W.1 V⟩)
  · rintro ⟨W,D⟩
    obtain ⟨y,F,E,R⟩ := (wedge_iff H C).mp W
    have Y := (exact_front H).mp F
    have B : ∀ i ∈ y, i ≤ last xs := by
      intro i I
      have J := (retained_band C Y.1 (p:=0) (q:=last xs+1) (by
        simp only [List.length_singleton,E]
        exact fun v V => ⟨Nat.zero_le _,Nat.lt_succ_of_le (le_last W.1 V)⟩)) i I
      exact Nat.le_of_lt_succ J.2
    exact ⟨fun M => D ((exact_front H).mpr (local_min_iff.mp M).1),
      y,in_pool.mpr ⟨Y.1,B⟩,E,R,local_min_iff.mpr ⟨Y,B⟩⟩

#print axioms local_min_iff
#print axioms exact_certificate

end LogicUnity.CrossRepo.DotWitnessReverseBoundedCertificate
