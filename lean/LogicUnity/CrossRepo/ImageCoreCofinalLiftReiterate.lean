import LogicUnity.CrossRepo.ImageCoreCofinalLiftSeparators

/-!
# Every globally separating cut below the signed stage restarts it

At a separating cut a, pull a back to a threshold d.  If every high
coordinate lies above that threshold, use the split and fix the low
coordinates.  Otherwise the threshold is strictly higher than a and
itself separates. Repeat there, with at least one fewer high coordinate.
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
variable {reg : Reg Ω}
local notation "S" => stageOneI reg
local notation "O" => botI reg

theorem Separates.splice (v : Separates a Set.univ)
    (k : Copy b H f) (lt : a ≤ c) (low : ∀ x ∈ H, f x < c)
    (high : ∀ x ∈ H, a ≤ x → a ≤ f x) :
    ∃ g, Copy a H g ∧ ∀ x ∈ H, g x < c := by
  let L := H.filter (· < a)
  let R := H.filter (a ≤ ·)
  have left (x) (i : x ∈ L) : x < a := (Finset.mem_filter.mp i).2
  have right (x) (i : x ∈ R) : a ≤ x := (Finset.mem_filter.mp i).2
  have rs : R ⊆ H := Finset.filter_subset _ _
  have up (x) (i : x ∈ R) := high _ (rs i) (right _ i)
  have e : L ∪ R = H := by ext x; simp [L,R,← and_or_left,lt_or_ge x a]
  have h := copy_splice_of_mixedFactPreserved left right (copy_mono_subset k rs)
    (fun x i y j => (left _ i).trans_le (up _ j)) (v.mixed left right up)
  rw [e] at h
  refine ⟨_,h,?_⟩
  intro x i
  split
  · exact lt_of_lt_of_le (by assumption) lt
  exact low _ i

theorem Separates.copy {a : Ω} (v : Separates a Set.univ) (lt : a < S) (H : Finset Ω) :
    ∃ g, Copy a H g ∧ ∀ x ∈ H, g x < S := by
  obtain ⟨d,q,t⟩ := split_below reg lt
  by_cases free : ∀ x ∈ H, a ≤ x → d ≤ x
  · obtain ⟨f,k,m,w⟩ := t H
    exact v.splice k lt.le m (fun _ i j =>
      le_of_not_gt (fun e => (free _ i j).not_gt ((w _ i).mpr e)))
  push Not at free
  obtain ⟨x,hx,ax,xd⟩ := free
  have ad := ax.trans_lt xd
  have s := t.separates (v.restrict _)
  obtain ⟨g,k,m⟩ := s.copy q H
  exact ⟨g,copy_param k ad.le,m⟩
termination_by (H.filter (a ≤ ·)).card
decreasing_by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro y i
    obtain ⟨j,m⟩ := Finset.mem_filter.mp i
    exact Finset.mem_filter.mpr ⟨j,ad.le.trans m⟩
  exact fun u => xd.not_ge (Finset.mem_filter.mp (u (Finset.mem_filter.mpr ⟨hx,ax⟩))).2

theorem Separates.covers (v : Separates a Set.univ) (lt : a < S) : Covers a S :=
  fun H => v.copy lt H

/-- A local separation always pulls back to a global one that
already supports signed copying with all its low parameters fixed. -/
theorem restart_split (v : Separates a (Set.Iic S)) (lt : a < S) :
    ∃ d < S, Split reg a d ∧ Separates d Set.univ ∧ Covers d S := by
  obtain ⟨d,q,t⟩ := split_below reg lt
  have k := t.separates v
  exact ⟨d,q,t,k,k.covers q⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Separates.covers
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.restart_split
