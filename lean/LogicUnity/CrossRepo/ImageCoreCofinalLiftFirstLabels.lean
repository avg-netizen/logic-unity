import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstDifference

/-!
# A unary invariant for the whole reached interval

The predicate First is intrinsic to a point, with no reference
to an interval or its origin. Matching it at the strictly interior
points is necessary and sufficient for full signed agreement on
the closed intervals. A disagreement always has a least pivot,
and that pivot is a terminal point of an internal triple on both sides.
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


def SameFirst (d p : Ω) (f : Ω → Ω) :=
  ∀ y, d < y → y < p → (First y ↔ First (f y))

def InternalTerminal (d y : Ω) := ∃ a b, d ≤ a ∧ Fact [a,b,y] 1

theorem First.internal (u : First y) (s : Stopped d) (t : Reach d y) (l : d < y)
    (v : y ⋖ z) : InternalTerminal d y := by
  by_contra! k
  exact u d ⟨_,triple_at_next s l v t (fun a h b w => k ⟨a,b,h,w⟩)⟩

namespace Window
variable (w : Window d p e q f g)
include w

theorem transport_pin (t : SamePins d p e f) (v : Pin x y) (dy : d < y)
    (yp : y < p) : Pin (f x) (f y) := by
  obtain ⟨z,u,b⟩ := first_successor yp
  have dx : d ≤ x := le_of_not_gt (fun l => w.left _ l (v.reach.trim l.le dy.le))
  have xp := v.lt.trans yp
  exact ⟨f z,w.forward_of_pins t (zs:=[x,y,z])
    (by simp [dx,xp.le,dy.le,yp.le,(dy.trans u.1).le,b]) (v.at_succ u)⟩

theorem first_of_pins (h : SamePins d p e f) : SameFirst d p f := by
  intro y u v
  constructor
  · intro k x t
    have m := w.rev.transport_pin (w.reverse_pins h) t
      (w.start.symm.trans_lt (w.strict _ _ le_rfl u v.le))
      ((w.strict _ _ u.le v le_rfl).trans_eq w.finish)
    rw [w.gf _ u.le v.le] at m
    exact k _ m
  exact fun k x t => k _ (w.transport_pin h t u v)

theorem pins_of_first (h : SameFirst d p f) : SamePins d p e f := by
  by_contra t
  obtain ⟨y,v⟩ := divergence t
  have a := h _ v.1 v.2.1
  rcases w.first_difference v with ⟨b,m⟩|⟨m,b⟩
  exacts [(a.mpr m) _ b,(a.mp m) _ b]

theorem signed_iff_first :
    (∀ zs l, (∀ x ∈ zs, d ≤ x ∧ x ≤ p) → (Fact zs l ↔ Fact (zs.map f) l)) ↔
      SameFirst d p f :=
  w.signed_iff_pins.trans ⟨w.first_of_pins,w.pins_of_first⟩

theorem copy_of_first (reg : Reg Ω) (h : SameFirst d p f)
    (inside : ∀ x ∈ H, d ≤ x ∧ x ≤ p) : Copy (botI reg) H f :=
  w.copy_of_pins reg (w.pins_of_first h) inside

theorem terminal_image (h : SamePins d p e f) (yp : y ≤ p) (m : InternalTerminal d y) :
    InternalTerminal e (f y) := by
  obtain ⟨a,b,da,k⟩ := m
  obtain ⟨ab,by'⟩ := triple_shape k
  have ap := (ab.trans by').le.trans yp
  have db := da.trans ab.le
  exact ⟨_,_,(w.out _ da ap).1,w.forward_of_pins h (zs:=[a,b,y])
    (by simp [da,db,db.trans by'.le,ap,by'.le.trans yp,yp]) k⟩

theorem difference_terminals (v : DivergesAt d p e f y) :
    InternalTerminal d y ∧ InternalTerminal e (f y) := by
  have m := w.restrict_to v.1.le v.2.1.le
  have h := v.2.2.1
  obtain ⟨z,t,a⟩ := first_successor v.2.1
  rcases w.first_difference v with ⟨_,k⟩|⟨k,_⟩
  · have u := k.internal m.right m.toQ (w.reverse_difference v).1 (w.cov v.1.le t a)
    have j := m.rev.terminal_image (m.reverse_pins h) le_rfl u
    rw [w.gf _ v.1.le v.2.1.le] at j
    exact ⟨j,u⟩
  have u := k.internal m.left m.toP v.1 t
  exact ⟨u,m.terminal_image h le_rfl u⟩

theorem difference_contact (v : DivergesAt d p e f y) :
    (Contact d ∧ Pin d y ∧ First (f y)) ∨
      (Contact e ∧ First y ∧ Pin e (f y)) := by
  obtain ⟨⟨_,_,a,h⟩,⟨_,_,b,k⟩⟩ := w.difference_terminals v
  rcases w.first_difference v with ⟨u,t⟩|⟨t,u⟩
  exacts [.inl ⟨contact_of_pin w.left u a h,u,t⟩,
    .inr ⟨contact_of_pin w.right u b k,t,u⟩]

end Window

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.signed_iff_first
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.copy_of_first
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.difference_terminals
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.difference_contact

