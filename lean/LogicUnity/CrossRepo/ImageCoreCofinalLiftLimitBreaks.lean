import LogicUnity.CrossRepo.ImageCoreCofinalLiftTerminalDepth

/-!
# Consecutive stopped components after a positive least top

Suppose the limit preserves all high signs. Once a positive
least maximum has left the component of D, every one of its
successive labels starts a new component. The finite successor
interval cannot be merged even in part.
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

theorem Initial.compress (s : Initial reg U p) (h : Coherent D U)
    (e : ExactHigh D U) (dp : D < p) (t : SameComponent reg U p q) (pq : p < q) :
    Local T p q := by
  obtain ⟨x,y,w⟩ := Cut.first_terminal reg (s.cut reg h) dp
  have k := s.separates reg h dp.le e t
  have u := w.high reg k pq
  exact (w.collapse reg k pq.le).mono
    (le_of_not_gt fun l => (cov_step reg D).2 u l) le_rfl le_rfl

theorem UnitLoss.split (v : UnitLoss reg T r) (h : Coherent D U) (e : ExactHigh D U)
    (dr : D ≤ r) (sep : ¬SameComponent reg U D r) :
    ¬SameComponent reg U r (stepUp reg r) := by
  intro t
  obtain ⟨p,dp,pr,s,m⟩ := h.base reg dr
  have u := dp.lt_of_ne fun j => sep (j.symm ▸ m)
  have k := s.compress reg h e u (m.trans t) (pr.trans_lt (cov_step reg _).1)
  exact v (k.mono le_rfl pr le_rfl)

theorem UnitLoss.start (v : UnitLoss reg T r) (h : Coherent D U) (e : ExactHigh D U)
    (dr : D ≤ r) (sep : ¬SameComponent reg U D r) :
    Initial reg U (stepUp reg r) := by
  intro x i u
  have xr := le_of_not_gt fun l => (cov_step reg r).2 l i
  exact v.split reg h e dr sep ((u.convex reg h xr (cov_step reg _).1.le).symm.trans u)

theorem UnitLoss.starts (v : UnitLoss reg T r) (h : Coherent D U) (e : ExactHigh D U)
    (dr : D ≤ r) (sep : ¬SameComponent reg U D r) (n : ℕ) :
    Initial reg U (run reg r (n+1)) := by
  rw [run_step_eq]
  exact (v.steps reg n).start reg h e (dr.trans (run_ge reg _ _))
    (fun t => sep (t.convex reg h dr (run_ge reg _ _)))

theorem UnitLoss.is_cut (v : UnitLoss reg T r) (h : Coherent D U)
    (dr : D ≤ r) (sep : ¬SameComponent reg U D r) : Cut r := by
  obtain ⟨p,dp,pr,s,m⟩ := h.base reg dr
  exact v.cut_above reg (s.cut reg h) (dp.lt_of_ne fun j => sep (j.symm ▸ m)) pr

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Initial.compress
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.starts
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.is_cut

