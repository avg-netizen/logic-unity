import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteThree
import LogicUnity.CrossRepo.ImageCoreCofinalLiftPinTraces
import LogicUnity.CrossRepo.ImageCoreCofinalLiftCutCriterion

/-!
# The second pin at a cut with no contact
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

/-- A missing last triple yields the next pin. -/
theorem Cut.pin_of_empty_top (reg : Reg Ω) (k : Cut a) (ab : a < b) (R : Reach a b)
    (N : ∀ x y, a ≤ x → ¬ Fact [x,y,b] 1) : Pin a b := by
  apply (Cut.pin_iff reg k ab R).mpr
  rintro H v ⟨x,i,y,_,z,j,o,q⟩
  have e : z = b := Classical.byContradiction fun l => o (Finset.mem_erase.mpr ⟨l,j⟩)
  exact (N x y (v.2 _ (Finset.mem_erase.mp i).2).1 (e ▸ q)).elim

theorem Pin.next_reach (h : Pin a b) (v : b ⋖ c) : Reach a c := by
  refine ⟨h.lt.le.trans v.1.le,h.reach.2.trans ?_⟩
  intro F lim
  obtain ⟨f,Q,_,H⟩ := h.test (F:=F) (fun _ i => le_of_not_gt fun k => v.2 k (lim _ i))
  exact ⟨f,Q,fun _ i => (H _ i).trans_lt h.lt⟩

theorem Cut.second_pin (k : Cut a) (N : ¬Contact a) (R : Reach a (run reg a 3)) :
    Pin a (run reg a 3) := by
  have s : a ⋖ run reg a 1 := run_cov reg a 0
  have j := run_cov reg a 1
  have u := run_cov reg a 2
  have h := s.1.trans (j.1.trans u.1)
  have A := Cut.first_pin reg k ⟨_,h,R⟩
  have B : Fact [a,run reg a 1,run reg a 2] 1 :=
    A.at_succ (show stepUp reg a ⋖ run reg a 2 from j)
  apply Cut.pin_of_empty_top reg k h R
  intro x y ax T'
  have E : a = x := ax.eq_or_lt.resolve_right fun p => by
    obtain ⟨_,v⟩ := run_limit reg p ((triple_shape T').1.trans (triple_shape T').2).le
    exact no_triple_succ v _ _ T'
  subst x
  have m := (Cut.sparse k).triple_covBy T'
  have H : y = run reg a 2 :=
    le_antisymm (le_of_not_gt fun i => u.2 i m.1) (le_of_not_gt fun i => m.2 i u.1)
  subst y
  exact N (Pin.contact ⟨_,T'⟩ le_rfl B)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.pin_of_empty_top
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.next_reach
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.second_pin
