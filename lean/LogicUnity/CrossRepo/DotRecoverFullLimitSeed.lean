import LogicUnity.CrossRepo.DotRecoverFullLowerAction
namespace LogicUnity.CrossRepo.DotRecoverFullLimitSeed
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient DotRecoverFullLowerAction
variable {K α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- This includes the bottom cut and all nonzero limit cuts.
It is expressed purely in the underlying well-order. -/
def LimitLike (t : α) : Prop := ∀ x<t,∃ y,x<y∧y<t

variable (S : ClosedAction K α)

theorem lower_limit (a : K) {t : α} (T : LimitLike t) :
    LimitLike (lowerImage S.act a t) := by
  intro x X
  have L : pre S.act a x<t := by
    by_contra! N
    exact X.not_ge ((lower_iff S.act a t x).mpr N)
  obtain ⟨y,Y,Z⟩:=T _ L
  refine ⟨lowerImage S.act a y,?_ ,(lower_strict S.act a) Z⟩
  by_contra! N
  exact Y.not_ge ((lower_iff S.act a y x).mp N)

/-- Taking lower images twice changes no limit cut. In
particular the continuous-lower action is its own lower action
on every image of a limit seed. -/
theorem lower_idempotent_at_limit (a : K) {t : α} (T : LimitLike t) :
    lowerImage S.lower.act a t=lowerImage S.act a t := by
  apply le_antisymm
  · apply (lower_spec S.lower.act a t _).mpr
    intro x X
    exact lower_strict S.act a X
  · by_contra! N
    let v := lowerImage S.lower.act a t
    have L : pre S.act a v<t := by
      by_contra! Z
      exact N.not_ge ((lower_iff S.act a t v).mpr Z)
    obtain ⟨x,X,Y⟩:=T _ L
    have H := (lower_spec S.lower.act a t v).mp le_rfl x Y
    change lowerImage S.act a x<v at H
    exact X.not_ge ((lower_iff S.act a x v).mp H.le)

/-- Strict comparison of two weak compiler thresholds is
exactly a comparison with a lower-image action. This is
obtained by adjunction and the application transport law. -/
theorem pull_lt_iff (a b c d : K) (x : α) :
    pull S.act a b x<pull S.act c d x ↔
      S.act.act c (S.act.act b x)<lowerImage S.act (S.act.app c a) (S.act.act d x) := by
  have L : pull S.act a b x<pre S.act c (S.act.act d x) ↔
      S.act.act c (pull S.act a b x)<S.act.act d x := by
    simpa only [not_le] using (not_congr (pre_iff S.act c (S.act.act d x) (pull S.act a b x)))
  have R : pre S.act (S.act.app c a) (S.act.act c (S.act.act b x))<S.act.act d x ↔
      S.act.act c (S.act.act b x)<lowerImage S.act (S.act.app c a) (S.act.act d x) := by
    simpa only [not_le] using
      (not_congr (lower_iff S.act (S.act.app c a) (S.act.act d x) (S.act.act c (S.act.act b x)))).symm
  change pull S.act a b x<pre S.act c (S.act.act d x)↔_
  rw [L]
  unfold pull
  rw [S.transports]
  exact R

/-- On the lower action, at a limit seed, threshold comparison
reduces to an ORDINARY comparison of two code compositions at
that one seed. There is no further lower action hidden here. -/
theorem lower_pull_lt (a b c d : K) {x : α} (X : LimitLike x) :
    pull S.lower.act a b x<pull S.lower.act c d x ↔
      S.lower.act.act (S.comp c b) x<
        S.lower.act.act (S.comp (S.act.app c a) d) x := by
  rw [pull_lt_iff S.lower]
  have L : LimitLike (S.lower.act.act d x) := lower_limit S d X
  change S.lower.act.act c (S.lower.act.act b x) < lowerImage S.lower.act (S.act.app c a) (S.lower.act.act d x) ↔ _
  rw [lower_idempotent_at_limit S (S.act.app c a) L]
  change S.lower.act.act c (S.lower.act.act b x)<S.lower.act.act (S.act.app c a) (S.lower.act.act d x) ↔
    S.lower.act.act (S.lower.comp c b) x<S.lower.act.act (S.lower.comp (S.act.app c a) d) x
  rw [S.lower.composition,S.lower.composition]

#print axioms lower_limit
#print axioms lower_idempotent_at_limit
#print axioms pull_lt_iff
#print axioms lower_pull_lt
end LogicUnity.CrossRepo.DotRecoverFullLimitSeed
