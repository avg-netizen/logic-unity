import LogicUnity.CrossRepo.ImageCoreCofinalLiftFloorTransfer

/-!
# The first point outside the room component is a fixed boundary

Every later terminal type up to the next admissible room is
contained in each earlier type along the successor string,
including the limit of that string. The protected interval of
proper labels now contains the entire room component.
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


variable (reg : Reg Ω)

theorem ExactEnd.next (v : ExactEnd reg r q) : Stopped (run reg q 2) := by
  intro a l t
  have u := run_cov reg q 1
  have m : a ≤ stepUp reg q := le_of_not_gt fun h => u.2 h l
  have b : r ≤ a := le_of_not_gt fun h =>
    v.stop _ h (t.trim h.le (v.cover.1.trans u.1.le))
  exact u.1.not_ge (v.upper _ ((v.cover.trim b m).trans t))

theorem FirstRoom.fixed (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (n : BeforeNextRoom reg d q z G F) : FixedBoundary b (run reg q 2) z :=
  ⟨v.above.trans (u.lt.le.trans (run_ge reg _ _)),cut_of_stopped v.stop,
    cut_of_stopped ((v.endpoint reg u k).next reg),v.prev,
    stepUp reg q,run_cov reg q 1,(v.anchors u k reg n).locked⟩

theorem FixedBoundary.floor (s : FixedBoundary b x z) : Floor b z x := by
  obtain ⟨_,i,k⟩ := s.marker
  exact k.floor.step i

theorem FixedBoundary.initial (s : FixedBoundary b x z) (xp : x ≤ p)
    (pc : p ≤ crest reg x) : DescendsTo b x z p :=
  s.descends xp (fun _ i l => s.floor.before_crest reg i (l.trans_le pc))

theorem FirstRoom.initial (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (n : BeforeNextRoom reg d q z G F) (m : run reg q 2 ≤ p)
    (pc : p ≤ crest reg (run reg q 2)) : DescendsTo b (run reg q 2) z p :=
  (v.fixed reg u k n).initial reg m pc

theorem FirstRoom.change_before (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (m : run reg q 2 ≤ p) (pc : p ≤ crest reg (run reg q 2)) (pz : p ≤ z)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a ≤ stepUp reg q)
    (h : Fact (xs ++ [z]) l) (no : ¬ Fact (xs ++ [p]) l) :
    ∃ y, stepUp reg q < y ∧ y < z ∧ Tests F d y ∧ PinRoom G y := by
  by_contra! n
  exact no (v.initial reg u k n m pc _ pz le_rfl _ _
    (fun _ i => ⟨(lim _ i).1,(lim _ i).2.trans_lt (run_cov reg q 1).1⟩) h)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExactEnd.next
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.fixed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FixedBoundary.initial
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.change_before

