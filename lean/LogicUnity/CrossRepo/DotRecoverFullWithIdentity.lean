import LogicUnity.CrossRepo.DotRecoverFullLowerAction
namespace LogicUnity.CrossRepo.DotRecoverFullWithIdentity
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient DotRecoverFullLowerAction
variable {K α : Type*} [LinearOrder α] [WellFoundedLT α]
def act (A : Action K α) : Option K→α→α
  | none => id
  | some a => A.act a
def app (f : K→K→K) : Option K→Option K→Option K
  | none,b => b
  | some _,none => none
  | some a,some b => some (f a b)
def comp (f : K→K→K) : Option K→Option K→Option K
  | none,b => b
  | a,none => a
  | some a,some b => some (f a b)
def extend (A : Action K α) : Action (Option K) α where
  act := act A
  app := app A.app
  strict a := by cases a with | none => exact strictMono_id | some a => exact A.strict a
  braid a b x := by cases a <;> cases b <;> simp [act,app,A.braid]
  range_eq a x := by cases a with
    | none => simp [act,app]
    | some a => exact A.range_eq a x

theorem pre_none (A : Action K α) (x : α) : pre (extend A) none x=x := by
  apply le_antisymm
  · exact (pre_iff _ _ _ _).mpr le_rfl
  · exact ceiling_ge ((extend A).act none) (fun _=>le_rfl) x
theorem pre_some (A : Action K α) (a : K) (x : α) : pre (extend A) (some a) x=pre A a x := by
  apply le_antisymm
  · exact (pre_iff _ _ _ _).mpr (ceiling_ge _ _ _)
  · exact (pre_iff _ _ _ _).mpr (ceiling_ge _ _ _)
theorem extend_transports (A : Action K α) (T : TransportsThreshold A) :
    TransportsThreshold (extend A) := by
  intro a b x
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none =>
      change A.act a (pre (extend A) none x)=pre (extend A) none (A.act a x)
      rw [pre_none,pre_none]
    | some b =>
      change A.act a (pre (extend A) (some b) x)=pre (extend A) (some (A.app a b)) (A.act a x)
      rw [pre_some,pre_some]
      exact T a b x
def closed (S : ClosedAction K α) : ClosedAction (Option K) α where
  act := extend S.act
  comp := comp S.comp
  composition a b x := by cases a <;> cases b <;> simp [extend,act,comp,S.composition]
  transports := extend_transports S.act S.transports
  ld a b c := by cases a <;> cases b <;> cases c <;> simp [extend,act,app]; exact S.ld _ _ _
#print axioms extend_transports
#print axioms closed
end LogicUnity.CrossRepo.DotRecoverFullWithIdentity
