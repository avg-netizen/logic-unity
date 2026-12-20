import LogicUnity.CrossRepo.ImageCoreCofinalLiftFloorEnd

/-!
# The first component permitting a downward move

A renewed terminal truth forces a limit of earlier stopped
components. Every finite positive test in this component can
be copied with its root arbitrarily close below its old position,
including tests using the last reachable point.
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


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

structure FirstMobile (b x z r : Ω) : Prop where
  start : Stopped x
  high : x < r
  stop : Stopped r
  mobile : ¬RootFloor b z r
  lower : ∀ y, x ≤ y → y < r → Stopped y → RootFloor b z y

include reg in
theorem FixedBoundary.mobile (s : FixedBoundary b x z) (sx : Stopped x) (xp : x ≤ p) (pz : p ≤ z)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a < x)
    (h : Fact (xs ++ [z]) l) (no : ¬ Fact (xs ++ [p]) l) :
    ∃ t < p, FirstMobile b x z t := by
  obtain ⟨r,xr,rp,sr,u⟩ := s.change reg sx xp pz lim h no
  let A := {t | x ≤ t ∧ Stopped t ∧ ¬ RootFloor b z t}
  have j : r ∈ A := ⟨xr,sr,u⟩
  let t := wellFounded_lt.min A ⟨r,j⟩
  have q : t ∈ A := wellFounded_lt.min_mem A _
  have k : x < t := q.1.lt_of_ne (fun e => q.2.2 (e ▸ s.floor.root))
  exact ⟨t,(wellFounded_lt.min_le j).trans_lt rp,sx,k,q.2.1,q.2.2,
    fun y i l g => of_not_not (fun n =>
      wellFounded_lt.not_lt_min A (show y ∈ A from ⟨i,g,n⟩) l)⟩

namespace FirstMobile
variable (v : FirstMobile b x z r) (rd : r < leastPosCoreI reg)
include reg v rd

theorem later (l : a < r) : ∃ t, a < t ∧ t < r ∧ Stopped t ∧ Floor b z t := by
  let y := max a x
  have m : y < r := max_lt l v.high
  let w := reachRoot reg y
  have s : Stopped w := stopped_reachRoot reg _
  have t : w < r := (reachRoot_le reg _).trans_lt m
  have u := (v.lower w (stopped_root_after reg v.start (le_max_right ..)) t s).past (t.trans rd) s
  have k := reachBound_le_of_stopped_lt reg (t.trans rd) v.stop t
  exact ⟨_,(le_max_left a x).trans_lt (lt_reachBound_reachRoot reg (m.trans rd)),
    k.lt_of_ne (fun e => v.mobile (e ▸ u.root)),stopped_reachBound_of_stopped reg (t.trans rd) s,u⟩

theorem limit (a : Ω) : ¬a ⋖ r := by
  intro h
  obtain ⟨_,i,j,_⟩ := v.later reg rd h.1
  exact h.2 i j

theorem shift (l : a < r) (bound : ∀ t ∈ F, t ≤ reachMax reg r) :
    ∃ f, PosCopy b F f ∧ a < f r ∧ f r < r ∧ (∀ t ∈ F, f t < z) := by
  obtain ⟨y,ay,yr,_,A,m,i,k⟩ := v.later reg rd l
  let H := insert r (A ∪ F)
  have j : r ∈ H := Finset.mem_insert_self _ _
  have sa : A ⊆ H := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have sf : F ⊆ H := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have small (t) (h : t ∈ H) : t ≤ r ∨ Reach r t := by
    rcases Finset.mem_insert.mp h with q|q
    · exact .inl q.le
    rcases Finset.mem_union.mp q with p|p
    · exact .inl ((m _ p).trans yr.le)
    exact (le_total t r).imp_right (fun u => (reach_reachMax reg rd).trim u (bound _ p))
  have yes : ∃ f, PosCopy b H f ∧ (∀ t ∈ H, f t < z) ∧ f r < r := by
    by_contra! o
    exact v.mobile ⟨H,small,j,o⟩
  obtain ⟨f,w,t,g⟩ := yes
  have up := k _ (posCopy_mono_subset w sa) (fun _ u => t _ (sa u))
  exact ⟨f,posCopy_mono_subset w sf,(ay.trans_le up).trans (w.1 _ (sa i) _ j yr),g,
    fun _ i => t _ (sf i)⟩

end FirstMobile

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FixedBoundary.mobile
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.later
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.limit
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.shift
