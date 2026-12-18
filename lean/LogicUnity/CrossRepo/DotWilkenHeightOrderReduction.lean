import LogicUnity.CrossRepo.DotWilkenHeightUpBack
import LogicUnity.CrossRepo.DotWilkenHeightUpForward

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 rel1_spec rel2_spec rel1_refl rel1_le rel2_le)
open RnCarlsonRow2Recurrence
open RnSerialCalibration (rows_refl rows_le)
open Alexander313.Carlson (coreBound)

theorem chart_second_column {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b) :
    rel2 α a b ↔ rows 2 (liftChart rows α (nuVal rows α ξ) a)
      (liftChart rows α (nuVal rows α ξ) b) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  constructor
  · intro r
    obtain ⟨_,up,down⟩ := rel2_spec.1 r
    have dN := (chart_linked_column hR aa ep ξμ pa ab bJ bc H).1 down
    exact (RnCoreConverse313.clauses hR bc _).2.2 (DotWilkenHeightPure.second_pure_iff.2
      ⟨(m ab).le,relative_up_expands hR aa ep ξμ pa ab bJ bc H (DotAnswerCoreWall.rel2_le_rel1 r) up,
        nativePull_iff.1 dN⟩)
  · intro r
    have dN := (DotWilkenHeightPure.second_pure_iff.1 ((RnCoreConverse313.clauses hR bc _).2.1 r)).2.2
    exact rel2_spec.2 ⟨ab.le,native_up_projects hR aa ep ξμ pa ab bJ bc H r,
      (chart_linked_column hR aa ep ξμ pa ab bJ bc H).2 (nativePull_iff.2 dN)⟩

theorem chart_order_reduction {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α) :
    ∀ {a b : O}, 0<a → liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ →
      liftChart rows α (nuVal rows α ξ) b<coreBound →
      (rel1 α a b ↔ rows 1 (liftChart rows α (nuVal rows α ξ) a)
        (liftChart rows α (nuVal rows α ξ) b)) ∧
      (rel2 α a b ↔ rows 2 (liftChart rows α (nuVal rows α ξ) a)
        (liftChart rows α (nuVal rows α ξ) b)) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  suffices T : ∀ b a : O, 0<a → l b∈blockJ rows α ξ → l b<coreBound →
      (rel1 α a b ↔ rows 1 (l a) (l b)) ∧ (rel2 α a b ↔ rows 2 (l a) (l b)) from
    fun {a b} => T b a
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    intro a pa bJ bc
    rcases lt_trichotomy a b with lt|eq|gt
    · have H : BelowAgreement rows α v b := by
        have step (x y : O) (p : 0<x) (hy : y<b) :=
          ih y hy x p ⟨chart_base_le rows α v y,(m hy).le.trans bJ.2⟩ ((m hy).trans bc)
        exact ⟨fun x y p _ hy=>(step x y p hy).1,fun x y p _ hy=>(step x y p hy).2⟩
      exact ⟨chart_first_column hR aa ep ξμ pa lt bJ bc H,
        chart_second_column hR aa ep ξμ pa lt bJ bc H⟩
    · subst b
      exact ⟨iff_of_true (rel1_refl _ _) (rows_refl hR (by decide) (by decide) _),
        iff_of_true (rel2_refl _ _) (rows_refl hR (by decide) (by decide) _)⟩
    · exact ⟨iff_of_false (fun h=>gt.not_ge (rel1_le h))
        (fun h=>(m gt).not_ge (rows_le hR (by decide) h)),
        iff_of_false (fun h=>gt.not_ge (rel2_le h))
        (fun h=>(m gt).not_ge (rows_le hR (by decide) h))⟩

set_option pp.fullNames true in
#print axioms chart_second_column
set_option pp.fullNames true in
#print axioms chart_order_reduction
end LogicUnity.CrossRepo.DotWilkenHeight
