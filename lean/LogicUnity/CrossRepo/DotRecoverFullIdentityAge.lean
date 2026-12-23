import LogicUnity.CrossRepo.DotRecoverFullGraphComparison
import LogicUnity.CrossRepo.DotRecoverFullWithIdentity
namespace LogicUnity.CrossRepo.DotRecoverFullIdentityAge
open Function DotRecoverFullGraphComparison DotRecoverFullWithIdentity
open DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
variable {K : Type} {α β : Type*} [LinearOrder α] [LinearOrder β] [WellFoundedLT α] [WellFoundedLT β]
variable (S : ClosedAction K α) (T : ClosedAction K β)

theorem lower_some (a : K) (x : α) :
    (closed S).lower.act.act (some a) x=S.lower.act.act a x := by
  change lowerImage (extend S.act) (some a) x=lowerImage S.act a x
  apply le_antisymm
  · apply (lower_iff _ _ _ _).mpr
    rw [pre_some]
    exact lower_mem _ _ _
  · apply (lower_iff _ _ _ _).mpr
    rw [←pre_some]
    exact lower_mem _ _ _

theorem lower_none (x : α) : (closed S).lower.act.act none x=x :=
  DotRecoverFullOneSeedPaths.lower_id rfl x

theorem extend_age (H : GraphAgeTransfer S.lower.act.act T.act.act) :
    GraphAgeTransfer (closed S).lower.act.act (closed T).act.act := by
  intro J _ W x
  obtain ⟨y,O,G⟩:=H J (W.filterMap id) x
  refine ⟨y,O,?_⟩
  intro a A i j
  cases a with
  | none =>
    rw [lower_none]
    change x i=x j↔y i=y j
    exact (le_antisymm_iff.trans (and_congr (not_lt.symm.trans ((not_congr (O j i)).trans not_lt)) (not_lt.symm.trans ((not_congr (O i j)).trans not_lt)))).trans le_antisymm_iff.symm
  | some a =>
    rw [lower_some]
    exact G a (List.mem_filterMap.mpr ⟨some a,A,rfl⟩) i j

#print axioms lower_some
#print axioms extend_age
end LogicUnity.CrossRepo.DotRecoverFullIdentityAge
