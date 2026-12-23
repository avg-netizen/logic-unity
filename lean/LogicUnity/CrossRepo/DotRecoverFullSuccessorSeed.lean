import LogicUnity.CrossRepo.DotRecoverFullLimitSeed
import LogicUnity.CrossRepo.DotRecoverFullLowerAge
namespace LogicUnity.CrossRepo.DotRecoverFullSuccessorSeed
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient
open DotRecoverFullLowerAction DotRecoverFullLimitSeed DotRecoverFullLowerAge
variable {K α : Type*} [LinearOrder α] [WellFoundedLT α]
variable (S : ClosedAction K α)

/-- Compare weak thresholds in the continuous lower action on
a successor seed. If the original point and all its code images
are continuity points of every code, this comparison reduces
to an ordinary code comparison on the original point.

This avoids requiring an uncountable-cofinality seed: a successor
already has the large-cut (no countable approach) property. -/
theorem successor_pull_lt (next : α→α)
    (N : ∀ x y,x<y↔next x≤y) (Rise : ∀ x,x<next x) (Mono : StrictMono next)
    (x : α) (H : ∀ b c,lowerImage S.act b (S.act.act c x)=S.act.act b (S.act.act c x))
    (a b c d : K) :
    pull S.lower.act a b (next x)<pull S.lower.act c d (next x) ↔
      S.act.act (S.comp c b) x<S.act.act (S.comp (S.act.app c a) d) x := by
  rw [pull_lt_iff S.lower]
  change lowerImage S.act c (lowerImage S.act b (next x)) <
      lowerImage S.lower.act (S.act.app c a) (lowerImage S.act d (next x)) ↔ _
  rw [lower_successor S next N Rise b x,lower_successor S next N Rise d x,
    lower_successor S next N Rise c (S.act.act b x),
    lower_successor S.lower next N Rise (S.act.app c a) (S.act.act d x)]
  change next (S.act.act c (S.act.act b x))<
      next (lowerImage S.act (S.act.app c a) (S.act.act d x)) ↔ _
  rw [H,Mono.lt_iff_lt,S.composition,S.composition]

#print axioms successor_pull_lt
end LogicUnity.CrossRepo.DotRecoverFullSuccessorSeed
