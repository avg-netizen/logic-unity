import LogicUnity.CrossRepo.ImageCoreCofinalLiftMobileDepth

/-!
# Two ways a terminal truth can return after a first room

A truth at a later roof that was absent at an earlier roof
forces either a further admissible placement or an intervening
limit of active heads and a component with cofinal downward
copies. The latter case needs the earlier roof at or below D.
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

theorem FixedBoundary.recovery (s : FixedBoundary b x z) (sx : Stopped x)
    (xp : x ≤ p) (pd : p ≤ D) (pz : p ≤ z) (lim : ∀ a ∈ xs, b ≤ a ∧ a < x)
    (h : Fact (xs ++ [z]) l) (no : ¬ Fact (xs ++ [p]) l) :
    ∃ t r, x < t ∧ t ≤ r ∧ r < p ∧ reachMax reg r < p ∧ FirstMobile b x z r ∧
      Fact (xs ++ [r]) l ∧ (∀ a < t, ∃ y, a < y ∧ y < t ∧ Active y) ∧
      (t = r ∧ Active r ∨ ∃ y, Beyond reg t y r) := by
  obtain ⟨r,rp,k⟩ := s.mobile reg sx xp pz lim h no
  have rd := rp.trans_le pd
  have hr := s.root_descends reg sx k.stop k.high.le k.lower _ (rp.le.trans pz) le_rfl _ _ lim h
  have ep : reachMax reg r < p := lt_of_not_ge fun m =>
    no (lift_fact ((reach_reachMax reg rd).trim rp.le m) hr)
  by_cases a : Active r
  · exact ⟨r,r,k.high,le_rfl,rp,ep,k,hr,fun _ i => k.active reg rd a i,.inl ⟨rfl,a⟩⟩
  obtain ⟨t,_,xt,w⟩ := k.inactive reg rd s (rp.le.trans pz) a
  refine ⟨t,r,xt,((triple_shape w.2.1).1.trans (triple_shape w.2.1).2).le,rp,ep,k,hr,?_,
    .inr ⟨_,w⟩⟩
  intro u l
  obtain ⟨y,i,j,m⟩ := (w.wide 1).incoming {u} (by simpa)
  exact ⟨y,j _ (Finset.mem_singleton_self _),i,m.pin.active⟩

theorem FirstRoom.recovery (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (m : run reg q 2 ≤ p) (pd : p ≤ D) (pz : p ≤ z)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a ≤ stepUp reg q)
    (h : Fact (xs ++ [z]) l) (no : ¬ Fact (xs ++ [p]) l) :
    (∃ y, stepUp reg q < y ∧ y < z ∧ Tests F d y ∧ PinRoom G y) ∨
    (∃ t r, run reg q 2 < t ∧ t ≤ r ∧ r < p ∧ reachMax reg r < p ∧
      FirstMobile b (run reg q 2) z r ∧ Fact (xs ++ [r]) l ∧
      (∀ a < t, ∃ y, a < y ∧ y < t ∧ Active y) ∧
      (t = r ∧ Active r ∨ ∃ y, Beyond reg t y r)) := by
  by_cases n : BeforeNextRoom reg d q z G F
  · exact .inr ((v.fixed reg u k n).recovery reg ((v.endpoint reg u k).next reg) m pd pz
      (fun _ i => ⟨(lim _ i).1,(lim _ i).2.trans_lt (run_cov reg q 1).1⟩) h no)
  unfold BeforeNextRoom at n
  push Not at n
  exact .inl n

theorem FirstRoom.through_isolated (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (n : BeforeNextRoom reg d q z G F) (m : run reg q 2 ≤ p) (pd : p ≤ D)
    (isolated : ∀ t, run reg q 2 < t → t < p →
      ∃ a < t, ∀ y, a < y → y < t → ¬Active y) :
    DescendsTo b (run reg q 2) z p := by
  intro y py yz xs l lim h
  by_contra no
  have j : BeforeNextRoom reg d q y G F :=
    fun _ a t => n _ a (t.trans_le yz)
  obtain ⟨t,r,i,l,e,_,_,_,a,_⟩ := (v.fixed reg u k j).recovery reg
    ((v.endpoint reg u k).next reg) m pd py lim h no
  have tr : t < p := l.trans_lt e
  obtain ⟨q,o,w⟩ := isolated t i tr
  obtain ⟨_,g,t,h⟩ := a _ o
  exact w _ g t h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FixedBoundary.recovery
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.recovery
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.through_isolated

