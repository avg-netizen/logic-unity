import LogicUnity.CrossRepo.ImageCoreCofinalLiftFixedCeiling

/-!
# Entire finite successor intervals of cuts

Above any cut strictly higher than D, a unit loss fixing D
precludes every proper crossing. All its finite successors
inherit this. A triple at one of those successors must therefore
have both proper labels strictly below the initial endpoint.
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

theorem UnitLoss.cut_above (v : UnitLoss reg T r) (s : Cut p) (dp : D < p) (pr : p ≤ r) :
    Cut r := by
  intro zs l h n e y i
  by_contra! t
  obtain ⟨a,j,_,_,_,b,br,u⟩ := crossing_drop h n e i t
  have pa := le_of_not_gt fun ap => (pr.trans t).not_gt (s h n ⟨_,j,ap⟩ _ i)
  have ta : T ≤ a := le_of_not_gt fun l => (cov_step reg D).2 (dp.trans_le pa) l
  apply v
  intro F low
  obtain ⟨f,k,w⟩ := u F (fun _ m => le_of_not_gt fun l => (cov_step reg r).2 l (low _ m))
  exact ⟨f,posCopy_mono_param ta k,fun _ m => (w _ m).trans_lt br⟩

theorem UnitLoss.inactive (v : UnitLoss reg T r) (dr : D < r) : ¬Active r := by
  rintro ⟨z,l,k⟩
  exact v (k.2.mono (le_of_not_gt fun t => (cov_step reg _).2 dr t) le_rfl
    (le_of_not_gt fun t => (cov_step reg _).2 l t))

theorem UnitLoss.cuts (v : UnitLoss reg T r) (s : Cut r) (dr : D < r) (n : ℕ) :
    Cut (run reg r n) :=
  (v.steps reg n).cut_above reg s dr (run_ge reg _ _)

theorem UnitLoss.before (v : UnitLoss reg T r) (s : Cut r) (dr : D < r)
    (h : Fact [x,y,run reg r n] 1) : x < r ∧ y < r := by
  have xp : x < r := by
    by_contra! a
    rcases a.eq_or_lt with e|j
    · have k : Pin r y := ⟨_,e.symm ▸ h⟩
      exact v.inactive reg dr ⟨y,k.lt,k.reach⟩
    obtain ⟨u,c⟩ := run_limit reg j ((triple_shape h).1.trans (triple_shape h).2).le
    exact no_triple_succ c _ _ h
  exact ⟨xp,s h (by simp) ⟨x,by simp,xp⟩ y (by simp)⟩

theorem UnitLoss.first_at (v : UnitLoss reg T r) (s : Cut r) (dr : D < r) (n : ℕ) :
    ∃ x y, FirstAt reg (run reg r n) x y :=
  Cut.first_terminal reg (v.cuts reg s dr n) (dr.trans_le (run_ge reg _ _))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.cut_above
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.cuts
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.before
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.first_at
