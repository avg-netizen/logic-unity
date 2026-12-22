import LogicUnity.CrossRepo.ImageCoreCrossingEarly
import LogicUnity.CrossRepo.ImageCoreCofinalLiftClosedGap

/-!
# Every upper positive diagram fits strictly before a pin of the last cut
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

/-- An interval receives every positive diagram based at a or higher,
without a condition on the first image beyond its lower bound. -/
def UpperAge (a b : Ω) : Prop :=
  ∀ G : Finset Ω, (∀ x ∈ G, a ≤ x) → Fits G a b

theorem UpperAge.extend (v : UpperAge a b) (k : b ≤ c) : UpperAge a c :=
  fun G h => (v G h).mono le_rfl k

include reg in
theorem UpperAge.closed (v : UpperAge a b) (c : Cut a) (u : Active a)
    (early : ∀ y, a < y → Cut y → b ≤ y)
    (hi : ∀ x ∈ G, a ≤ x) : ClosedRoom G a := by
  have t : a ≤ b := by
    obtain ⟨_,p,_⟩ := v {a} (by simp)
    have k := p a (by simp)
    exact k.1.trans k.2.le
  exact (closed_room_iff reg c u (v G hi).closed t).mpr
    (fun _ j k => (v G hi).mono le_rfl (early _ j k))

theorem open_room_of_larger
    (h : ClosedRoom (insert t G) a) (k : ∀ x ∈ G, x < t) : PinRoom G a := by
  obtain ⟨q,w,f,b,m,u⟩ := h
  have i := Finset.mem_insert_self t G
  have s := Finset.subset_insert t G
  exact ⟨q,w,f,fun _ j => ⟨(b _ (s j)).1,(m _ (s j) _ i (k _ j)).trans_le (b _ i).2⟩,
    fun _ j _ h => m _ (s j) _ (s h),fun _ _ e => u _ _ (fun _ j => s (e _ j))⟩

include reg in
theorem upper_rooms_iff (c : Cut a) (u : Active a) :
    (∀ G : Finset Ω, (∀ x ∈ G, a ≤ x) → PinRoom G a) ↔
    ∀ y, a < y → Cut y → UpperAge a y := by
  refine ⟨fun h _ j k G i => (h G i).closed.before j k,?_⟩
  intro r G i
  let H := insert a G
  have n : H.Nonempty := Finset.insert_nonempty _ _
  let p := H.max' n
  let t := stepUp reg p
  have pt : p < t := (cov_step reg p).1
  have at' : a ≤ t := (H.le_max' _ (Finset.mem_insert_self ..)).trans pt.le
  have gt (x) (m : x ∈ G) : x < t := (H.le_max' _ (Finset.mem_insert_of_mem m)).trans_lt pt
  have high : ∀ x ∈ insert t G, a ≤ x := by
    intro x l
    exact (Finset.mem_insert.mp l).elim (fun e => e.symm ▸ at') (i _)
  have v : FitsClosed (insert t G) a t := by
    refine FitsClosed.self fun x j => ⟨high _ j,?_⟩
    exact (Finset.mem_insert.mp j).elim Eq.le (fun k => (gt _ k).le)
  exact open_room_of_larger ((closed_room_iff reg c u v at').mpr
    (fun _ j k => r _ j k _ high)) gt

theorem LastCut.upper_age (v : LastCut a S) : UpperAge a S := by
  intro G hi
  obtain ⟨f,k,h⟩ := (v.guard reg).upper reg hi
  exact ⟨f,h,k.1,(posCopy_of_copy k).2.2⟩

theorem LastCut.rooms (v : LastCut a S) (hi : ∀ x ∈ G, a ≤ x) : PinRoom G a := by
  have u : Active a := ⟨S,v.lt,v.reach reg⟩
  apply (upper_rooms_iff reg v.cut u).mpr _ G hi
  intro x i c
  exact (v.upper_age reg).extend (le_of_not_gt fun t => i.not_ge (v.greatest _ c t))

#print axioms UpperAge.extend
#print axioms UpperAge.closed
#print axioms open_room_of_larger
#print axioms upper_rooms_iff
#print axioms LastCut.upper_age
#print axioms LastCut.rooms

end LogicUnity.CrossRepo.ImageCoreCofinalLift
