import LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff
import LogicUnity.CrossRepo.DotRecoverFullLowerAge
import LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotRecoverFullOrbitAdapter
open Function DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
open DotRecoverFullFiniteRoundupCore DotRecoverFullOneSeedPaths DotRecoverFullLowerAge
variable {K : Type} {α : Type*} [LinearOrder α] [WellFoundedLT α]
variable (S : ClosedAction K α) (one : K) (Id : S.act.act one=id)
variable (next : α→α) (N : ∀ x y,x<y↔next x≤y) (Rise : ∀ x,x<next x) (Mono : StrictMono next)
variable (Image : ∀ a x,S.act.act a (next x)=next (S.act.act a x))

/-- Connect the exact finite-orbit theorem to the already
proved lower-image and threshold action, with no extra
order-theoretic assumptions beyond successor preservation. -/
noncomputable def core : Core K α where
  act := S.act.act
  lower := lowerImage S.act
  pre := pre S.act
  app := S.act.app
  comp := S.comp
  one := one
  act_strict := S.act.strict
  lower_strict := lower_strict S.act
  act_id := congrFun Id
  lower_id := DotRecoverFullOneSeedPaths.lower_id (S:=S) (one:=one) Id
  pre_id x := by
    have H := pre_act S.act one x
    rw [Id] at H
    exact H
  act_comp := S.composition
  lower_comp := S.lower.composition
  pre_iff := pre_iff S.act
  lower_iff := lower_iff S.act
  transport := S.transports
  adj_transport := adjoint_transport S.act S.transports
  next := next
  next_mono := Mono
  act_next := Image
  lower_next := fun a x=>lower_successor S next N Rise a x

#print axioms core
end LogicUnity.CrossRepo.DotRecoverFullOrbitAdapter
