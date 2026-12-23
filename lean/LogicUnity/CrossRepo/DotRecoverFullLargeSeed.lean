import LogicUnity.CrossRepo.DotRecoverFullLimitSeed
import Mathlib.Data.Set.Countable
namespace LogicUnity.CrossRepo.DotRecoverFullLargeSeed
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient
open DotRecoverFullLowerAction DotRecoverFullLimitSeed
variable {K α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- No countable set strictly below this cut can approach it
cofinally. Immediate successors satisfy this as well as
ordinals of uncountable cofinality. Bottom does not. -/
def LargeCut (t : α) : Prop :=
  ∀ X : Set α,X.Countable→(∀ x∈X,x<t)→∃ u<t,∀ x∈X,x≤u

theorem not_limit_has_prev {t : α} (H : ¬LimitLike t) :
    ∃ p<t,∀ x<t,x≤p := by
  unfold LimitLike at H
  push_neg at H
  obtain ⟨p,P,H⟩:=H
  exact ⟨p,P,fun x X=>le_of_not_gt (fun L=>X.not_ge (H x L))⟩

theorem large_of_prev {t p : α} (P : p<t) (H : ∀ x<t,x≤p) : LargeCut t :=
  fun _ _ L=>⟨p,P,fun x X=>H x (L x X)⟩

variable (S : ClosedAction K α)

/-- Lower-image maps preserve non-countable-approach cuts,
including successor cuts. This uses only their adjunction and
strictness. -/
theorem lower_large (a : K) {t : α} (H : LargeCut t) : LargeCut (lowerImage S.act a t) := by
  classical
  by_cases T : LimitLike t
  · intro X XC L
    have P : ∀ z∈X,pre S.act a z<t := by
      intro z Z
      exact lt_of_not_ge (fun G=>(L z Z).not_ge ((lower_iff S.act a t z).mpr G))
    obtain ⟨u,U,B⟩:=H (pre S.act a '' X) (XC.image _) (by
      rintro y ⟨z,Z,rfl⟩;exact P z Z)
    obtain ⟨v,V,Tv⟩:=T u U
    refine ⟨lowerImage S.act a v,lower_strict S.act a Tv,fun z Z=>?_⟩
    have K := B (pre S.act a z) ⟨z,Z,rfl⟩
    exact (lt_of_not_ge (fun E=>(K.trans_lt V).not_ge ((lower_iff S.act a v z).mp E))).le
  · obtain ⟨p,P,B⟩:=not_limit_has_prev T
    apply large_of_prev (p:=S.act.act a p)
    · exact (lower_spec S.act a t _).mp le_rfl p P
    · intro x X
      by_contra! N
      have E : lowerImage S.act a t≤x := (lower_spec S.act a t x).mpr
        (fun y Y=>((S.act.strict a).monotone (B y Y)).trans_lt N)
      exact X.not_ge E

/-- Weak inverse thresholds of the lower action also preserve
these large cuts. The only possible discontinuity creates a
successor threshold, which is itself a large cut. -/
theorem lower_pre_large (a : K) {t : α} (H : LargeCut t) :
    LargeCut (pre S.lower.act a t) := by
  classical
  let y := pre S.lower.act a t
  by_cases L : LimitLike y
  · have Eq : lowerImage S.act a y=t := by
      apply le_antisymm _ (ceiling_ge _ _ _)
      by_contra! N
      have G : pre S.act a t<y := lt_of_not_ge (fun K=>N.not_ge ((lower_iff S.act a y t).mpr K))
      obtain ⟨v,V,W⟩:=L _ G
      have U : t<lowerImage S.act a v := lt_of_not_ge (fun E=>V.not_ge ((lower_iff S.act a v t).mp E))
      have E : y≤v := (pre_iff S.lower.act a t v).mpr U.le
      exact W.not_ge E
    intro X XC W
    have H0 : ∀ z∈(lowerImage S.act a '' X),z<t := by
      rintro z ⟨w,W',rfl⟩
      rw [←Eq]
      exact lower_strict S.act a (W w W')
    obtain ⟨u,U,B⟩:=H _ (XC.image _) H0
    have V : pre S.lower.act a u<y := by
      have G : pre S.act a u<y := lt_of_not_ge (fun E=>U.not_ge (Eq.symm.trans_le ((lower_iff S.act a y u).mpr E)))
      obtain ⟨v,V,Z⟩:=L _ G
      have K : u<lowerImage S.act a v := lt_of_not_ge (fun E=>V.not_ge (by exact (lower_iff S.act a v u).mp E))
      exact ((pre_iff S.lower.act a u v).mpr K.le).trans_lt Z
    refine ⟨pre S.lower.act a u,V,fun w W'=>?_⟩
    have E := B (lowerImage S.act a w) ⟨w,W',rfl⟩
    have F : pre S.lower.act a (lowerImage S.act a w)≤pre S.lower.act a u :=
      ceiling_mono _ _ (lower_strict S.act a).monotone E
    change pre S.lower.act a (S.lower.act.act a w)≤pre S.lower.act a u at F
    rwa [pre_act] at F
  · obtain ⟨p,P,B⟩:=not_limit_has_prev L
    exact large_of_prev P B

theorem lower_pull_large (a b : K) {t : α} (H : LargeCut t) :
    LargeCut (pull S.lower.act a b t) :=
  lower_pre_large S a (lower_large S b H)

#print axioms lower_large
#print axioms lower_pre_large
#print axioms lower_pull_large
end LogicUnity.CrossRepo.DotRecoverFullLargeSeed
