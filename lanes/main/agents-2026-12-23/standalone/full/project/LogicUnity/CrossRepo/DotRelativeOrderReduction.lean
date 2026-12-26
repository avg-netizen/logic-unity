-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeOrderReduction; 43 of 87 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativePullExpands
import LogicUnity.CrossRepo.DotRelativeUpExpand

/-! # DotRelativeOrderReduction

2 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeOrderReduction:
`chart_order_reduction`.
-/

namespace LogicUnity.CrossRepo.DotRelativeOrderReduction

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel1_le rel2_le rel2_le_rel1 rel2_spec)

open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight

open RelativeKappaWallRecurrence RelativeRowTwoLaws RelativeRowTwoSkeleton RelativeRowTwoReach

open RelativeOrderReductionChart RelativeOrderReductionExpand DotRelativeLocalCompletion

open DotRelativeFirstProject DotRelativePullExpands DotRelativeUpProject DotRelativeUpExpand

theorem chart_second_column {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (S : BlockStart ρ (relKappa ρ α) L ν M)
    (a0 : 0<a) (ab : a<b) (bM : rchart ρ α ν b≤M) (H : RelBelowAgreement ρ α ν b) :
    rel2 α a b ↔ rel2 ρ (rchart ρ α ν a) (rchart ρ α ν b) := by
  constructor
  · intro r
    have h := rel2_le_rel1 r
    have data := rel2_spec.1 r
    refine rel2_spec.2 ⟨(rchart_strictMono C.hk C.ap ab).le,
      relative_up_expands C S a0 ab bM H h data.2.1,?_⟩
    exact (relative_chart_linked_both C W S a0 ab bM H h).1 data.2.2
  · intro r
    have h := chart_first_project C W S a0 ab bM H (rel2_le_rel1 r)
    have data := rel2_spec.1 r
    exact rel2_spec.2 ⟨ab.le,relative_up_projects C W S a0 ab bM H r,
      (relative_chart_linked_both C W S a0 ab bM H h).2 data.2.2⟩

/-- Carlson's order reduction between two arbitrary relative rows.
The only extra ordinal supply is actual finitely witnessed earlier
walls. Neither the target's equality to a pure structure nor A=C is
used. -/
theorem chart_order_reduction {ρ α ν L M : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (S : BlockStart ρ (relKappa ρ α) L ν M) :
    ∀ {a b : O},0<a → rchart ρ α ν b≤M →
      (rel1 α a b ↔ rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b)) ∧
      (rel2 α a b ↔ rel2 ρ (rchart ρ α ν a) (rchart ρ α ν b)) := by
  let l := rchart ρ α ν
  have m : StrictMono l := rchart_strictMono C.hk C.ap
  suffices T : ∀ b a : O, 0<a → l b≤M →
      (rel1 α a b ↔ rel1 ρ (l a) (l b)) ∧ (rel2 α a b ↔ rel2 ρ (l a) (l b)) from
    fun {a b}=>T b a
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a a0 bM
    rcases lt_trichotomy a b with lt|eq|gt
    · have H : RelBelowAgreement ρ α ν b :=
        fun x y x0 _ yb=>ih y yb x x0 ((m yb).le.trans bM)
      exact ⟨⟨chart_first_expand C S a0 lt bM H,chart_first_project C W S a0 lt bM H⟩,
        chart_second_column C W S a0 lt bM H⟩
    · subst b
      exact ⟨iff_of_true (rel1_refl _ _) (rel1_refl _ _),iff_of_true (rel2_refl _ _) (rel2_refl _ _)⟩
    · exact ⟨iff_of_false (fun h=>gt.not_ge (rel1_le h)) (fun h=>(m gt).not_ge (rel1_le h)),
        iff_of_false (fun h=>gt.not_ge (rel2_le h)) (fun h=>(m gt).not_ge (rel2_le h))⟩

end LogicUnity.CrossRepo.DotRelativeOrderReduction
