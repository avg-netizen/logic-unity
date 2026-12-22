import LogicUnity.CrossRepo.ImageCoreCrossingLossCopy

/-!
# A recurring failure forces infinitely many interior losses on the copied prefix
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

theorem Vanishes.unique (j : Vanishes q z xs l) (u : Vanishes q y xs l) : z = y :=
  le_antisymm (le_of_not_gt fun t => u.fails (j.holds _ u.past.le t))
    (le_of_not_gt fun t => j.fails (u.holds _ j.past.le t))

/-- A finite set of prefixes only accounts for losses below a
bounded point of the stage. -/
theorem bounded_losses (s : q < d) (l : ℕ) (B : Finset (List Ω)) :
    ∃ b < d, ∀ xs ∈ B, ∀ z < d, Vanishes q z xs l → z ≤ b := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨_,s,by simp⟩
  | @insert xs B _ ih =>
    obtain ⟨b,h,t⟩ := ih
    by_cases e : ∃ z < d, Vanishes q z xs l
    · obtain ⟨z,i,j⟩ := e
      refine ⟨max b z,max_lt h i,?_⟩
      intro ys k y u v
      rcases Finset.mem_insert.mp k with rfl|k
      · exact (v.unique j).le.trans (le_max_right _ _)
      exact (t _ k _ u v).trans (le_max_left _ _)
    refine ⟨_,h,?_⟩
    intro ys k y u v
    rcases Finset.mem_insert.mp k with rfl|k
    · exact (e ⟨_,u,v⟩).elim
    exact t _ k _ u v

theorem RecurringFailure.avoid (v : RecurringFailure S xs l) (c : Cut q)
    (i : p ∈ xs) (pq : p < q) (pa : p < a) (s : q < S)
    (u : Covers a S) (h : t < S) (F : Finset Ω) (B : Finset (List Ω)) :
    ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < S) ∧ (∀ x ∈ xs, x < a → f x = x) ∧
      xs.map f ∉ B ∧ ∃ z, t < z ∧ z < S ∧ Vanishes q z (xs.map f) l := by
  obtain ⟨b,j,w⟩ := bounded_losses s l B
  obtain ⟨f,k,m,e,z,n,r,o⟩ := v.late reg c i pq pa s u (max_lt h j) F
  exact ⟨_,k,m,e,fun g => (max_lt_iff.mp n).2.not_ge (w _ g _ r o),
    z,(max_lt_iff.mp n).1,r,o⟩

theorem RecurringFailure.avoid_point (v : RecurringFailure S (xs ++ [x]) l)
    (c : Cut q) (i : p ∈ xs) (pq : p < q) (s : q < S)
    (lo : ∀ r ∈ xs, r < a) (u : Covers a S)
    (h : t < S) (F B : Finset Ω) :
    ∃ f, Copy a F f ∧ (∀ z ∈ F, f z < S) ∧ f x ∉ B ∧ f x < q ∧
      ∃ z, t < z ∧ z < S ∧ Vanishes q z (xs ++ [f x]) l := by
  obtain ⟨f,k,m,e,n,z,r,b,w⟩ := v.avoid reg c (List.mem_append_left _ i) pq
    (lo _ i) s u h F (B.image fun y => xs ++ [y])
  have eq : xs.map f = xs :=
    (List.map_congr_left (g:=id) fun y j => e _ (List.mem_append_left _ j) (lo _ j)).trans
      (List.map_id _)
  rw [List.map_append,eq,List.map_singleton] at n w
  exact ⟨f,k,m,fun j => n (Finset.mem_image_of_mem (fun y => xs ++ [y]) j),
    w.inside _ (by simp),_,r,b,w⟩

theorem RecurringFailure.not_fixed (v : RecurringFailure S xs l)
    (c : Cut q) (i : p ∈ xs) (pq : p < q) (s : q < S)
    (lo : ∀ r ∈ xs, r < a) : ¬ Covers a S := by
  intro u
  obtain ⟨f,_,_,e,n,_⟩ := v.avoid reg c i pq (lo _ i) s u s ∅ {xs}
  exact n (Finset.mem_singleton.mpr
    ((List.map_congr_left (g:=id) fun y j => e _ j (lo _ j)).trans (List.map_id _)))

#print axioms Vanishes.unique
#print axioms bounded_losses
#print axioms RecurringFailure.avoid
#print axioms RecurringFailure.avoid_point
#print axioms RecurringFailure.not_fixed

end LogicUnity.CrossRepo.ImageCoreCofinalLift
