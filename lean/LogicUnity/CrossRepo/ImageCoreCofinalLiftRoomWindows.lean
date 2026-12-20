import LogicUnity.CrossRepo.ImageCoreCofinalLiftCutCompare

/-!
# The signed interval through the first pin accommodating a diagram

The first right endpoint of a pinned interval holding a prescribed
positive diagram is invariant under equality of terminal profiles at
cuts. So is the whole signed interval through the second successor of
that endpoint. The second successor may already be outside reach.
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


structure FirstPivot (d : Ω) (G : Finset Ω) (p : Ω) : Prop where
  pin : Pin d p
  fits : Fits G d p
  least : ∀ y, Pin d y → Fits G d y → p ≤ y

theorem PinRoom.first (v : PinRoom G d) : ∃ p, FirstPivot d G p := by
  let S := {p | Pin d p ∧ Fits G d p}
  have s : S.Nonempty := v
  have k : wellFounded_lt.min S s ∈ S := wellFounded_lt.min_mem _ _
  exact ⟨_,k.1,k.2,fun _ i j => wellFounded_lt.min_le (s:=S) ⟨i,j⟩⟩

variable (reg : Reg Ω)

include reg in
theorem FirstRoom.unique (v : FirstRoom d b x G F) (t : Pin x p) (u : Fits G x p)
    (k : Pin x q) (w : Fits G x q) : p = q := by
  have a := v.endpoint reg t u
  have c := v.endpoint reg k w
  exact le_antisymm (c.last (reach_reachRoot reg _) t) (a.last (reach_reachRoot reg _) k)

theorem FirstRoom.pivot (v : FirstRoom d b x G F) :
    ∃ q, FirstPivot x G q ∧ ExactEnd reg (reachRoot reg x) q := by
  obtain ⟨q,k,w⟩ := v.room
  exact ⟨q,⟨k,w,fun _ t u => (v.unique reg k w t u).le⟩,v.endpoint reg k w⟩

theorem Pin.open_two (v : Pin d p) : OpenReach d (run reg p 2) :=
  open_reach_step (v.cover reg) (run_cov reg p 1)

theorem CutWindow.last_bound (w : CutWindow d (run reg p 2) e z f g)
    (u : TraceLe d e) (v : TraceLe e d) (a : FirstPivot d G p) (b : FirstPivot e G q) :
    run reg q 2 ≤ z := by
  have t : p < run reg p 2 := (cov_step reg _).1.trans (run_cov reg _ 1).1
  obtain ⟨k,h⟩ := w.room reg u v a.pin t a.fits
  have l := b.least _ k h
  rw [← w.finish]
  exact run_le_of_map reg (fun _ i => w.strict _ _ (a.pin.lt.le.trans (run_ge reg _ _))
    (run_cov reg _ _).1 ((run_strict reg _).monotone i)) l

theorem first_pivot_window (s : Cut d) (t : Cut e) (u : TraceLe d e) (v : TraceLe e d)
    (a : FirstPivot d G p) (b : FirstPivot e G q) :
    ∃ f g, CutWindow d (run reg p 2) e (run reg q 2) f g := by
  rcases cut_compare s t (a.pin.open_two reg) (b.pin.open_two reg) with h|h
  · obtain ⟨z,i,f,g,w⟩ := h
    have j := le_antisymm i (w.last_bound reg u v a b)
    exact ⟨f,g,j ▸ w⟩
  obtain ⟨_,i,_,_,w⟩ := h
  exact (i.not_ge (w.last_bound reg v u b a)).elim

local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem run_below_D (a : x < D) (n : ℕ) : run reg x n < D :=
  run_below reg a (fun _ e => by
    obtain ⟨_,l,m,_⟩ := exists_stopped_between reg e.1
    exact e.2 m l) n

theorem through_first_pivot (s : Cut e) (u : TraceLe D e) (v : TraceLe e D)
    (a : FirstPivot D G p) (h : PinRoom G e) (ed : e < D)
    (lim : ∀ x ∈ H, D ≤ x ∧ x ≤ run reg p 2) :
    ∃ f, Copy O H f ∧ ∀ x ∈ H, e ≤ f x ∧ f x < D := by
  obtain ⟨q,m⟩ := h.first
  have qd := lt_of_not_ge fun j => ((least_blocks reg).stopped reg) _ ed
    (m.pin.reach.trim ed.le j)
  obtain ⟨f,g,w⟩ := first_pivot_window reg (cut_of_stopped ((least_blocks reg).stopped reg))
    s u v a m
  exact ⟨f,w.copy reg u v lim,fun _ i =>
    let l := w.out _ (lim _ i).1 (lim _ i).2
    ⟨l.1,l.2.trans_lt (run_below_D reg qd 2)⟩⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.unique
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.pivot
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_pivot_window
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.through_first_pivot
