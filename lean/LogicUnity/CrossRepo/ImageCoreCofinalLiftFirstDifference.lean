import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootPins

/-!
# The first discrepancy is an isolated change of parent

At the first disagreement of root pins, all rows through the
disputed pivot still agree. Every pin to it from the strict
interior agrees as well, by reflection with the root fixed.
Consequently one pivot has no pin from anywhere and the other
has exactly one, from the root.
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


def DivergesAt (d p e : Ω) (f : Ω → Ω) (y : Ω) :=
  d < y ∧ y < p ∧ SamePins d y e f ∧ ¬ (Pin d y ↔ Pin e (f y))

theorem divergence (h : ¬ SamePins d p e f) : ∃ y, DivergesAt d p e f y := by
  let S := {y | d < y ∧ y < p ∧ ¬(Pin d y ↔ Pin e (f y))}
  have n : S.Nonempty := by
    by_contra m
    exact h (fun _ l t => of_not_not (fun u => m ⟨_,l,t,u⟩))
  let y := wellFounded_lt.min S n
  have k : y ∈ S := wellFounded_lt.min_mem S n
  exact ⟨y,k.1,k.2.1,fun x l t => of_not_not (fun u => wellFounded_lt.not_lt_min S
    (show x ∈ S from ⟨l,t.trans k.2.1,u⟩) t),k.2.2⟩

namespace Window
variable (w : Window d p e q f g)
include w

theorem restrict_to (dx : d ≤ x) (xp : x ≤ p) : Window d x e (f x) f g := by
  have t := w.out _ dx xp
  refine ⟨w.left,w.right,w.toP.trim dx xp,w.toQ.trim t.1 t.2,?_,?_,
    fun _ _ b l z => w.strict _ _ b l (z.trans xp),
    fun _ _ b l z => w.strict' _ _ b l (z.trans t.2),
    fun _ b z => w.gf _ b (z.trans xp),fun _ b z => w.fg _ b (z.trans t.2)⟩
  · intro y l v
    exact ⟨(w.out _ l (v.trans xp)).1,
      v.lt_or_eq.elim (fun h => (w.strict _ _ l h xp).le) (fun h => (congrArg f h).le)⟩
  intro y l v
  rcases v.lt_or_eq with k|rfl
  · exact ⟨(w.below dx xp l k).1,(w.below dx xp l k).2.le⟩
  rw [w.gf _ dx xp]; exact ⟨dx,le_rfl⟩

theorem pins_of_signed
    (k : ∀ zs l, (∀ x ∈ zs, d ≤ x ∧ x ≤ p) → (Fact zs l ↔ Fact (zs.map f) l)) :
    SamePins d p e f := by
  intro y l t
  obtain ⟨z,v,m⟩ := first_successor t
  have row := k [d,y,z] 1 (by simp [w.toP.1,l.le,t.le,m,(l.trans v.1).le])
  simp only [List.map_cons,List.map_nil,w.start] at row
  exact ⟨fun h => ⟨_,row.mp (h.at_succ v)⟩,
    fun h => ⟨_,row.mpr (h.at_succ (w.cov l.le v m))⟩⟩

theorem signed_iff_pins :
    (∀ zs l, (∀ x ∈ zs, d ≤ x ∧ x ≤ p) → (Fact zs l ↔ Fact (zs.map f) l)) ↔
      SamePins d p e f :=
  ⟨w.pins_of_signed,fun u _ _ => w.signed_of_pins u⟩

theorem reverse_difference (v : DivergesAt d p e f y) : DivergesAt e q d g (f y) := by
  obtain ⟨l,t,k,m⟩ := v
  refine ⟨w.start.symm.trans_lt (w.strict _ _ le_rfl l t.le),
    (w.strict _ _ l.le t le_rfl).trans_eq w.finish,
    (w.restrict_to l.le t.le).reverse_pins k,?_⟩
  rw [w.gf _ l.le t.le]
  exact fun h => m h.symm

theorem interior_pin (v : DivergesAt d p e f y) (l : d < a) (u : Pin a y) :
    Pin (f a) (f y) := by
  obtain ⟨dy,yp,pins,_⟩ := v
  obtain ⟨z,t,m⟩ := first_successor yp
  have k := w.restrict_to dy.le yp.le
  have lim (x) (_i : d ≤ x) (b : x < z) : x ≤ y := le_of_not_gt (fun g => t.2 g b)
  have push : OnPrefix d z e (f z) f := by
    refine ⟨fun _ i b => ⟨(w.out _ i (b.le.trans m)).1,w.strict _ _ i b m⟩,
      fun _ _ i b c => w.strict _ _ i b (c.le.trans m),?_⟩
    intro zs n h j
    exact k.forward_of_pins pins (fun _ i => ⟨(h _ i).1,lim _ (h _ i).1 (h _ i).2⟩) j
  have pull : OnPrefix e (f z) d z g := by
    refine ⟨fun _ => w.below (dy.trans t.1).le m,fun _ _ i b c =>
      w.strict' _ _ i b (c.le.trans (w.out _ (dy.trans t.1).le m).2),?_⟩
    intro zs n h j
    exact k.rev.forward_of_pins (k.reverse_pins pins) (fun _ i =>
      ⟨(h _ i).1,le_of_not_gt (fun s => (w.cov dy.le t m).2 s (h _ i).2)⟩) j
  have range := w.out _ (dy.trans t.1).le m
  have frame : Interior d z e (f z) f g := ⟨dy.trans t.1,w.right,w.toQ.trim range.1 range.2,
    push,pull,fun _ b h => w.gf _ b (h.le.trans m),
    fun _ b h => w.fg _ b (h.le.trans range.2)⟩
  exact ⟨f z,frame.carries rfl (u.at_succ t) (by simp [l,dy,dy.trans t.1]) (by simp)⟩

theorem unique_root (v : DivergesAt d p e f y) (u : Pin a y) : a = d := by
  have dy := v.1
  have k := v.2.2.1
  have h := v.2.2.2
  rcases lt_trichotomy a d with l|l|l
  · exact (w.left _ l (u.reach.trim l.le dy.le)).elim
  · exact l
  have b := w.start.symm.trans_lt (w.strict _ _ le_rfl l (u.lt.le.trans v.2.1.le))
  exact (h ((u.same_below l).symm.trans ((k _ l u.lt).trans
    ((w.interior_pin v l u).same_below b)))).elim

theorem first_difference (v : DivergesAt d p e f y) :
    (Pin d y ∧ First (f y)) ∨ (First y ∧ Pin e (f y)) := by
  by_cases t : Pin d y
  · refine .inl ⟨t,fun a k => ?_⟩
    rw [w.rev.unique_root (w.reverse_difference v) k] at k
    exact v.2.2.2 (iff_of_true t k)
  refine .inr ⟨fun a k => t ((w.unique_root v k) ▸ k),of_not_not ?_⟩
  exact fun m => v.2.2.2 (iff_of_false t m)

end Window

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.divergence
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.signed_iff_pins
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.interior_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.unique_root
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.first_difference
