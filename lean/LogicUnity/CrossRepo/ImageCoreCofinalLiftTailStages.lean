import LogicUnity.CrossRepo.ImageCoreCofinalLiftFixedPoint

/-!
# Removing the low part from the signed stages above D

When D is strictly below the signed core there is a fixed finite
diagram that forces D to stay high. Including it in any signed test
turns coverage with all parameters below D into coverage entirely
inside the final segment starting at D. Conversely the low part
can be restored by global separation.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreSignedRestart
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "D" => leastPosCoreI reg
local notation "C" => leastCoreI reg

def TailCovers (d p b : Ω) : Prop :=
  ∀ H : Finset Ω, (∀ x ∈ H, d ≤ x) →
    ∃ f, Copy p H f ∧ ∀ x ∈ H, d ≤ f x ∧ f x < b

theorem TailCovers.lt (k : TailCovers d p b) : d < b := by
  obtain ⟨f,_,t⟩ := k {d} (by simp)
  have m := t _ (Finset.mem_singleton_self _)
  exact m.1.trans_lt m.2

theorem TailCovers.covers (k : TailCovers d p b) (s : Separates d Set.univ) : Covers p b := by
  intro H
  let L := H.filter (· < d)
  let R := H.filter (d ≤ ·)
  have left (x) (i : x ∈ L) : x < d := (Finset.mem_filter.mp i).2
  have right (x) (i : x ∈ R) : d ≤ x := (Finset.mem_filter.mp i).2
  have e : L ∪ R = H := by ext x; simp [L,R,← and_or_left,lt_or_ge x d]
  obtain ⟨f,m,u⟩ := k R right
  have up (x) (i : x ∈ R) := (u _ i).1
  have h := copy_splice_of_mixedFactPreserved left right m
    (fun _ i _ j => (left _ i).trans_le (up _ j)) (s.mixed left right up)
  rw [e] at h
  refine ⟨_,⟨h.1,?_,h.2.2⟩,?_⟩
  · intro x i l
    split
    · rfl
    exact m.2.1 _ (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩) l
  intro x i
  split
  · exact lt_trans (by assumption) k.lt
  exact (u _ (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩)).2

theorem tail_of_holds (h : HoldsUp d (Copy d) d) (v : d ≤ p) (k : Covers p b) :
    TailCovers d p b := by
  obtain ⟨F,j,w⟩ := h
  intro H high
  obtain ⟨f,t,m⟩ := k (F ∪ H)
  have sf : F ⊆ F ∪ H := Finset.subset_union_left
  have sh : H ⊆ F ∪ H := Finset.subset_union_right
  have u := w f (copy_param (copy_mono_subset t sf) v)
  refine ⟨f,copy_mono_subset t sh,fun x i => ⟨?_,m _ (sh i)⟩⟩
  rcases (high _ i).lt_or_eq with e|e
  · exact u.trans (t.1 _ (sf j) _ (sh i) e).le
  rwa [← e]

theorem tail_iff (v : D < C) (u : D ≤ p) :
    TailCovers D p b ↔ Covers p b :=
  ⟨fun t => t.covers (separates_D reg),
    tail_of_holds ((signed_failure_iff reg).mp v) u⟩

theorem next_D_isLeast (v : D < C) : IsLeast {b | TailCovers D D b} (next D) := by
  have t := next_spec reg (Iio_leastPosCoreI_countable reg)
  refine ⟨(tail_iff reg v le_rfl).mpr t.2.1,?_⟩
  intro b k
  exact t.2.2.2 _ (TailCovers.lt k).le ((tail_iff reg v le_rfl).mp k)

theorem tail_stage (v : D < S) : IsLeast {b | TailCovers D D b} S := by
  have k := cover_D_of_lt v
  have dc := v.trans_le (stageOneI_le_leastCoreI reg)
  refine ⟨(tail_iff reg dc le_rfl).mpr k,?_⟩
  intro b t
  have c := ((tail_iff reg dc le_rfl).mp t).mono_left (botI_le reg _)
  exact (next_spec reg (Iio_botI_countable reg)).2.2.2 _ (botI_le reg _) c

theorem next_D_of_lt (v : D < S) : next D = S :=
  (next_D_isLeast reg (v.trans_le (stageOneI_le_leastCoreI reg))).unique (tail_stage reg v)

theorem tail_signed_core (v : D < S) : S = C ↔ TailCovers D S S :=
  (stageOneI_eq_leastCoreI_iff reg).trans
    (tail_iff reg (v.trans_le (stageOneI_le_leastCoreI reg)) v.le).symm

theorem tail_threshold (v : D < S) (p : Ω) (up : D ≤ p) :
    Covers p S ↔ TailCovers D p S :=
  (tail_iff reg (v.trans_le (stageOneI_le_leastCoreI reg)) up).symm

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tail_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tail_stage
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.next_D_of_lt
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tail_signed_core

