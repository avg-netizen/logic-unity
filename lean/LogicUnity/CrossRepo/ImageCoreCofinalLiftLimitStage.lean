import LogicUnity.CrossRepo.ImageCoreCofinalLiftLossLimit

/-!
# Components at the positive stage fixing D

Either the entire interval before this stage has one component
in the limit, or consecutive component starts occur cofinally
in it and the stage itself is a start.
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

theorem Coherent.starts_late (h : Coherent D U) (e : ExactHigh D U)
    (dx : D ≤ x) (xp : x < P) (different : ¬SameComponent reg U D x) (bp : b < P) :
    ∃ r, max x b ≤ r ∧ Cut r ∧ UnitLoss reg T r ∧
      ∀ n, run reg r (n+1) < P ∧ Initial reg U (run reg r (n+1)) := by
  obtain ⟨r,k,t⟩ := loss_progress reg (max_lt xp bp)
  have xr := (le_max_left ..).trans k
  have dr := dx.trans xr
  have loss : UnitLoss reg T r := (t 0).2
  have sep : ¬ SameComponent reg U D r := fun v => different (v.convex reg h dx xr)
  exact ⟨r,k,loss.is_cut reg h dr sep,loss,fun n =>
    ⟨(t _).1,loss.starts reg h e dr sep n⟩⟩

theorem Coherent.stage_start (h : Coherent D U) (e : ExactHigh D U)
    (dx : D ≤ x) (xp : x < P) (different : ¬SameComponent reg U D x) :
    Initial reg U P := by
  intro b bp t
  obtain ⟨r,k,_,_,v⟩ := h.starts_late reg e dx xp different bp
  have br : b < run reg r 1 := ((le_max_right ..).trans k).trans_lt (run_cov reg r 0).1
  exact (v 0).2 b br (t.convex reg h br.le (v 0).1.le)

theorem Coherent.stage_cases (h : Coherent D U) (e : ExactHigh D U) :
    (∀ x, D ≤ x → x < P → SameComponent reg U D x) ∨
    (Initial reg U P ∧ ∀ b < P, ∃ r, b ≤ r ∧ D < r ∧ Cut r ∧ UnitLoss reg T r ∧
      ∀ n, run reg r (n+1) < P ∧ Initial reg U (run reg r (n+1))) := by
  by_cases u : ∀ x, D ≤ x → x < P → SameComponent reg U D x
  · exact .inl u
  push Not at u
  obtain ⟨x,dx,xp,k⟩ := u
  refine .inr ⟨h.stage_start reg e dx xp k,?_⟩
  intro b j
  obtain ⟨r,m,v,w,t⟩ := h.starts_late reg e dx xp k j
  have l := dx.lt_of_ne fun z => k (z ▸ component_refl reg)
  exact ⟨r,(le_max_right ..).trans m,l.trans_le ((le_max_left ..).trans m),v,w,t⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.starts_late
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.stage_start
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.stage_cases

