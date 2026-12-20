import LogicUnity.CrossRepo.ImageCoreCofinalLiftNoContactSupply

/-!
# The least width-one head in a component without contact

Let x be the first head admitting a width-one pair past the stopped
root. The point x and the point two positions later are both blank.
The pair therefore occurs at x and x+2, giving a genuine completion
on the first five positions. This conclusion uses no hypothesis
about earlier completions.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω}


structure FirstWidth (reg : Reg Ω) (d x : Ω) : Prop where
  above : d ≤ x
  pair : ∃ y, Width reg 1 x y
  least : ∀ r, d ≤ r → r < x → ∀ y, ¬Width reg 1 r y

variable {reg : Reg Ω}

namespace FirstWidth

variable (k : FirstWidth reg d x)
include k

theorem blank : BlankAt d x := by
  intro a da b h
  obtain ⟨y,w⟩ := k.pair
  have l := (triple_shape h).2
  exact k.least a da ((triple_shape h).1.trans l) b
    ⟨_,run_below reg l w.pin.no_prev _,h⟩

theorem pinned (s : Stopped d) (v : Reach d x) : Pin d x := by
  obtain ⟨_,w⟩ := k.pair
  have l := k.above.lt_of_ne (fun e => sparse_cap (e ▸ sparse_of_stopped s) reg _ w)
  exact ⟨_,triple_at_next s l (cov_step reg _) v k.blank⟩

theorem blank_two (s : Stopped d) (v : Reach d x) (o : ¬Contact d) :
    BlankAt d (run reg x 2) := by
  intro a da b h
  obtain ⟨ab,bz⟩ := triple_shape h
  have e : b ≤ run reg x 1 := le_of_not_gt (fun q => (run_cov reg _ 1).2 q bz)
  rcases e.lt_or_eq with q|q
  · have bx : b ≤ x := le_of_not_gt fun l => (run_cov reg _ 0).2 l q
    exact k.least _ da (ab.trans_le bx) b
      ⟨_,(run_mono reg bx 1).trans_lt (run_cov reg _ 1).1,h⟩
  have ax : a ≤ x := le_of_not_gt (fun l => (run_cov reg _ 0).2 l (ab.trans_eq q))
  obtain ⟨y,w⟩ := k.pair
  have pin : Pin a (run reg x 1) := ⟨_,q ▸ h⟩
  rcases ax.lt_or_eq with l|l
  · have gate := k.pinned s v
    have pa := pin.ancestor l (w.pin.reach.trim (run_ge reg _ _) w.gap.le)
    have dp : Pin d (run reg x 1) := by
      rcases da.eq_or_lt with m|m
      · rwa [m]
      exact (gate.tree pa m).trans pin
    exact o (contact_of_pair s (gate.at_succ (run_cov reg _ 0)) dp)
  exact w.no_short_pin le_rfl (l ▸ pin)

theorem square_width (s : Stopped d) (v : Reach d x) (o : ¬Contact d) :
    Width reg 1 x (run reg x 2) := by
  obtain ⟨y,w⟩ := k.pair
  have le : run reg x 2 ≤ y := le_of_not_gt fun r => (run_cov reg _ 1).2 w.gap r
  have q := v.trans (w.cover.trim (w.lt.le.trans (run_ge reg y 1))
    (run_cov reg y 1).1.le)
  exact w.to_finite_blank (k.blank_two s v o) k.above
    (run_strict reg x (show 0 < 2 by decide)) le (separates_reached s q)
    (run_lt_crest reg x 2)

theorem completion (s : Stopped d) (v : Reach d x) (o : ¬Contact d) :
    Fact [x,run reg x 1,run reg x 2,run reg x 3,run reg x 4] 2 :=
  square_fact (k.square_width s v o)

end FirstWidth


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstWidth.blank_two
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstWidth.square_width
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstWidth.completion
