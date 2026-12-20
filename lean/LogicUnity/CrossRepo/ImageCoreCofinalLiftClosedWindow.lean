import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstClosed

/-!
# Signed comparison through the first accommodating closed pivot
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


theorem FitsClosed.map {w : Ω} (v : FitsClosed G a b) (z : Ω) (r : Ω → Ω)
    (k : ∀ x, a ≤ x → x ≤ b → z ≤ r x ∧ r x ≤ w)
    (u : ∀ x y, a ≤ x → x < y → y ≤ b → r x < r y)
    (t : ∀ xs l, (∀ x ∈ xs, a ≤ x ∧ x ≤ b) → Fact xs l → Fact (xs.map r) l) : FitsClosed G z w := by
  obtain ⟨f,j,m,h⟩ := v
  refine ⟨r ∘ f,fun _ i => k _ (j _ i).1 (j _ i).2,fun _ i _ v l =>
    u _ _ (j _ i).1 (m _ i _ v l) (j _ v).2,?_⟩
  intro xs n a b
  rw [← List.map_map]
  apply t _ _ _ (h _ _ a b)
  intro x i
  obtain ⟨y,jy,rfl⟩ := List.mem_map.mp i
  exact j _ (a _ jy)

namespace CutWindow
variable (w : CutWindow d p e q f g)
include w

theorem closed_room (reg : Reg Ω) (u : TraceLe d e) (v : TraceLe e d) (t : Pin d y)
    (a : y < p) (k : FitsClosed G d y) : Pin e (f y) ∧ FitsClosed G e (f y) := by
  have m := w.same reg u v
  refine ⟨(m _ t.lt a).mp t,k.map e f
    (fun _ l j => ⟨(w.out _ l (j.trans a.le)).1,
      j.lt_or_eq.elim (fun h => (w.strict _ _ l h a.le).le) (fun h => (congrArg f h).le)⟩)
    (fun _ _ i j l => w.strict _ _ i j (l.trans a.le)) ?_⟩
  exact fun _ _ h => w.forward_of_pins m (fun _ i => ⟨(h _ i).1,((h _ i).2.trans a.le)⟩)

end CutWindow

structure FirstClosedPivot (d : Ω) (G : Finset Ω) (p : Ω) : Prop where
  pin : Pin d p
  fits : FitsClosed G d p
  least : ∀ y, Pin d y → FitsClosed G d y → p ≤ y

theorem ClosedRoom.first (v : ClosedRoom G d) : ∃ p, FirstClosedPivot d G p := by
  let S := {p | Pin d p ∧ FitsClosed G d p}
  have s : S.Nonempty := v
  have k : wellFounded_lt.min S s ∈ S := wellFounded_lt.min_mem _ _
  exact ⟨_,k.1,k.2,fun _ i j => wellFounded_lt.min_le (s:=S) ⟨i,j⟩⟩

variable (reg : Reg Ω)

theorem CutWindow.closed_last_bound (w : CutWindow d (run reg p 2) e z f g)
    (u : TraceLe d e) (v : TraceLe e d) (a : FirstClosedPivot d G p) (b : FirstClosedPivot e G q) :
    run reg q 2 ≤ z := by
  have t : p < run reg p 2 := (cov_step reg _).1.trans (run_cov reg _ 1).1
  obtain ⟨k,h⟩ := w.closed_room reg u v a.pin t a.fits
  have l := b.least _ k h
  rw [← w.finish]
  exact run_le_of_map reg (fun _ i => w.strict _ _ (a.pin.lt.le.trans (run_ge reg _ _))
    (run_cov reg _ _).1 ((run_strict reg _).monotone i)) l

theorem first_closed_pivot_window (s : Cut d) (t : Cut e) (u : TraceLe d e) (v : TraceLe e d)
    (a : FirstClosedPivot d G p) (b : FirstClosedPivot e G q) :
    ∃ f g, CutWindow d (run reg p 2) e (run reg q 2) f g := by
  rcases cut_compare s t (a.pin.open_two reg) (b.pin.open_two reg) with h|h
  · obtain ⟨z,i,f,g,w⟩ := h
    have j := le_antisymm i (w.closed_last_bound reg u v a b)
    exact ⟨f,g,j ▸ w⟩
  obtain ⟨_,i,_,_,w⟩ := h
  exact (i.not_ge (w.closed_last_bound reg v u b a)).elim

local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem through_first_closed_pivot (s : Cut e) (u : TraceLe D e) (v : TraceLe e D)
    (a : FirstClosedPivot D G p) (h : ClosedRoom G e) (ed : e < D)
    (lim : ∀ x ∈ H, D ≤ x ∧ x ≤ run reg p 2) :
    ∃ f, Copy O H f ∧ ∀ x ∈ H, e ≤ f x ∧ f x < D := by
  obtain ⟨q,m⟩ := h.first
  have qd := lt_of_not_ge fun j => ((least_blocks reg).stopped reg) _ ed
    (m.pin.reach.trim ed.le j)
  obtain ⟨f,g,w⟩ := first_closed_pivot_window reg (cut_of_stopped ((least_blocks reg).stopped reg))
    s u v a m
  exact ⟨f,w.copy reg u v lim,fun _ i =>
    let l := w.out _ (lim _ i).1 (lim _ i).2
    ⟨l.1,l.2.trans_lt (run_below_D reg qd 2)⟩⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutWindow.closed_room
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_closed_pivot_window
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.through_first_closed_pivot
