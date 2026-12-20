import LogicUnity.CrossRepo.ImageCoreCofinalLiftConfinedDescent

/-!
# Permanent terminal failures at finite steps past the first high cut

Suppose fixing D gives a unit loss at the first cut r above D.
The least high triple head at r+n loses its triple at every
later roof, without a bound on how far that roof can be.
The terminal type at r+ω is exactly the intersection of all
the subsequent finite-step types on triples in [D,r).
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
local notation "P" => posNext T

theorem FirstAt.ceiling (s : NextCut D r) (u : UnitLoss reg T r)
    (h : FirstAt reg (run reg r n) x y) (z : Ω) (v : Fact [x,y,z] 1) :
    z ≤ run reg r n := by
  by_contra! lt
  obtain ⟨xr,yr⟩ := u.before reg s.right s.lt h.terminal
  have dy := h.start.trans (triple_shape h.terminal).1.le
  have l := le_of_not_gt fun k => (run_cov reg r n).2 lt k
  have no := h.next_fails reg (u.steps reg n)
  rw [← run_step_eq] at no
  exact no (s.later reg u (run_ge reg r (n+1)) (run_lt_crest reg _ _).le z l le_rfl
    [x,y] 1 (by simp [h.start,xr,dy,yr]) v)

theorem NextCut.at_limit (s : NextCut D r) (u : UnitLoss reg T r)
    (dx : D ≤ x) (xy : x < y) (yr : y < r) :
    Fact [x,y,crest reg r] 1 ↔ ∀ n, Fact [x,y,run reg r n] 1 := by
  refine ⟨fun h n => s.later reg u (run_ge reg _ n) (run_lt_crest reg _ _).le
    _ (run_lt_crest reg _ _).le le_rfl [x,y] 1 (by
      simp [dx,xy.trans yr,dx.trans xy.le,yr]) h,fun h => ?_⟩
  refine (triple_iff xy (yr.trans (lt_crest reg r))).mpr ?_
  intro F i lim
  obtain ⟨n,k⟩ := crest_bound lim
  obtain ⟨f,v,e,w⟩ := (triple_iff xy (yr.trans_le (run_ge reg _ (n+1)))).mp (h (n+1)) F i
    (fun _ j => (k _ j).trans_lt (run_cov reg _ _).1)
  exact ⟨_,v,e,fun _ j => (w _ j).trans (run_lt_crest reg _ _)⟩

theorem UnitLoss.crest_cut (u : UnitLoss reg T r) (s : Cut r) (l : D < r) :
    Cut (crest reg r) := by
  rintro zs m h n ⟨a,i,t⟩ x j
  obtain ⟨k,v⟩ := before_crest t
  have w := v.trans_lt (run_cov reg _ k).1
  exact ((u.cuts reg s l _ h n ⟨_,i,w⟩ _ j)).trans (run_lt_crest reg _ _)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstAt.ceiling
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.at_limit
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.crest_cut
