import LogicUnity.CrossRepo.ImageCoreCofinalLiftLossCuts

/-!
# Strict progression of the first terminal heads

At a unit loss which is also a cut, every least terminal head
works at its own roof and all preceding finite steps. It fails
at all later finite steps. The next head lies beyond every
finite successor of the first.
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

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg
local notation "T" => stepUp reg D

theorem run_step_eq (a : Ω) (n : ℕ) : run reg a (n+1) = stepUp reg (run reg a n) :=
  Function.iterate_succ_apply' _ _ _

theorem predecessor_steps (h : Fact [x,y,run reg r n] 1) (yr : y < r) (mn : m ≤ n) :
    Fact [x,y,run reg r m] 1 := by
  induction n with
  | zero => rwa [Nat.eq_zero_of_le_zero mn]
  | succ n ih =>
    rcases mn.eq_or_lt with e|l
    · rwa [e]
    exact ih (predecessor_triple (run_cov reg _ _) h (yr.trans_le (run_ge reg _ _)))
      (Nat.le_of_lt_succ l)

theorem FirstAt.next_fails (w : FirstAt reg p x y) (v : UnitLoss reg T p) :
    ¬Fact [x,y,stepUp reg p] 1 := by
  intro h
  obtain ⟨xy,yp⟩ := triple_shape w.terminal
  rcases w.start.eq_or_lt with e|dx
  · have u := sparse_of_stopped ((least_blocks reg).stopped reg)
    rw [e] at u
    exact (u.triple_covBy h).2 yp (cov_step reg p).1
  obtain ⟨a,b,j,k⟩ := v.predecessors reg
    (le_of_not_gt fun t => (cov_step reg D).2 dx t) (xy.trans yp) h dx
  exact j.not_ge (w.least a b.le _ k)

theorem FirstAt.span (w : FirstAt reg (run reg r n) x y) (v : UnitLoss reg T r)
    (s : Cut r) (dr : D < r) (m : ℕ) :
    Fact [x,y,run reg r m] 1 ↔ m ≤ n := by
  have j := (v.before reg s dr w.terminal).2
  refine ⟨fun h => le_of_not_gt fun a => ?_,predecessor_steps reg w.terminal j⟩
  apply w.next_fails reg (v.steps reg n)
  rw [← run_step_eq]
  exact predecessor_steps reg h j a

theorem FirstAt.progress (w : FirstAt reg (run reg r n) x y)
    (z : FirstAt reg (run reg r (n+1)) a b) (v : UnitLoss reg T r)
    (s : Cut r) (dr : D < r) : x < a ∧ crest reg x ≤ a := by
  obtain ⟨ar,br⟩ := v.before reg s dr z.terminal
  have u := z.terminal
  rw [run_step_eq] at u
  have da : D < a := by
    refine z.start.lt_of_ne fun e => ?_
    have h := sparse_of_stopped ((least_blocks reg).stopped reg)
    rw [e] at h
    exact (h.triple_covBy u).2 (br.trans_le (run_ge reg r n)) (cov_step reg _).1
  obtain ⟨p,j,m,t⟩ := (v.steps reg n).predecessors reg
    (le_of_not_gt fun l => (cov_step reg D).2 da l)
    (ar.trans_le (run_ge reg r n)) u da
  have xa := (w.least _ j.le _ t).trans_lt m
  have pin : Pin a b := ⟨_,u⟩
  exact ⟨xa,crest_le (run_below reg xa pin.no_prev)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstAt.next_fails
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstAt.span
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstAt.progress

