import LogicUnity.CrossRepo.DotRecoverFullLowerAction
namespace LogicUnity.CrossRepo.DotRecoverFullLowerAge
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient DotRecoverFullLowerAction
variable {K α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- Elementary transport of lower images, the other identity
in Jech's simple-ordinal calculus. -/
def TransportsLower (A : Action K α) : Prop :=
  ∀ a b x,A.act a (lowerImage A b x)=lowerImage A (A.app a b) (A.act a x)

variable (S : ClosedAction K α)

/-- If a code fixes every predecessor and the cut itself, its
lower image fixes that cut. -/
theorem lower_fixes (a : K) (x : α)
    (H : ∀ y≤x,S.act.act a y=y) : lowerImage S.act a x=x := by
  apply le_antisymm
  · apply (lower_spec _ _ _ _).mpr
    intro y L
    rw [H y L.le]
    exact L
  · by_contra! N
    have K := (lower_spec S.act a x _).mp le_rfl _ N
    rw [H _ N.le] at K
    exact lt_irrefl _ K

/-- For a left factor high enough to fix the ORIGINAL input
under the transformed code, the actual action on its lower
image agrees with the exact lower-image quotient action.
This uses two algebraic transport identities and avoids an
unverified continuity argument. -/
theorem lift_at (T : TransportsLower S.act) (a b : K) (x : α)
    (H : ∀ y≤x,S.act.act (S.act.app a b) y=y) :
    S.act.act (S.act.app a b) (lowerImage S.act a x)=
      lowerImage S.act a (lowerImage S.act b x) := by
  have P := H x le_rfl
  have Q := lower_fixes S (S.act.app a b) x H
  rw [T (S.act.app a b) a x,P]
  have E₁ := lower_braid S.act S.comp S.composition (S.act.app a b) a x
  rw [Q] at E₁
  exact E₁.trans (lower_braid S.act S.comp S.composition a b x)

/-- All finite lower-image graph/order patterns can be carried
to an actual left-applied action, once the high-factor
condition is established. The result includes all negative
edges, since it proves equivalences. -/
theorem lower_to_applied (T : TransportsLower S.act) {ι : Type*}
    (x : ι→α) (W : K→Prop) (a : K)
    (H : ∀ b,W b→∀ i y,y≤x i→S.act.act (S.act.app a b) y=y) :
    ∃ y : ι→α,(∀ i j,x i<x j↔y i<y j) ∧
      ∀ b,W b→∀ i j,lowerImage S.act b (x i)=x j ↔
        S.act.act (S.act.app a b) (y i)=y j := by
  refine ⟨fun i=>lowerImage S.act a (x i),fun i j=>(lower_strict S.act a).lt_iff_lt.symm,?_⟩
  intro b B i j
  rw [lift_at S T a b (x i) (H b B i),(lower_strict S.act a).injective.eq_iff]

/-- The original action embeds into the lower action by taking
successors. This holds in any well-ordered domain with ordinary
successors, irrespective of discontinuities of the original
maps. Hence the lower action does NOT erase original age
complexity. -/
theorem lower_successor (next : α→α)
    (N : ∀ x y,x<y↔next x≤y) (Rise : ∀ x,x<next x)
    (a : K) (x : α) :
    lowerImage S.act a (next x)=next (S.act.act a x) := by
  apply le_antisymm
  · apply (lower_spec _ _ _ _).mpr
    intro y L
    have H : y≤x := le_of_not_gt (fun G=>L.not_ge ((N x y).mp G))
    exact ((S.act.strict a).monotone H).trans_lt (Rise _)
  · apply (N _ _).mp
    exact (lower_spec _ _ _ _).mp le_rfl x (Rise x)

theorem original_to_lower (next : α→α) (N : ∀ x y,x<y↔next x≤y)
    (Rise : ∀ x,x<next x) (F : StrictMono next) {ι : Type*} (x : ι→α) :
    (∀ i j,x i<x j↔next (x i)<next (x j)) ∧
      ∀ a i j,S.act.act a (x i)=x j↔lowerImage S.act a (next (x i))=next (x j) := by
  refine ⟨fun i j=>F.lt_iff_lt.symm,?_⟩
  intro a i j
  rw [lower_successor S next N Rise a (x i),F.injective.eq_iff]

#print axioms lift_at
#print axioms lower_to_applied
#print axioms original_to_lower
end LogicUnity.CrossRepo.DotRecoverFullLowerAge
