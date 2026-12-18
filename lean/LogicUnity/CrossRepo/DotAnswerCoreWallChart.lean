import LogicUnity.CrossRepo.DotAnswerCoreWallGeometry
import LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
import R1Calculator

/-! The actual relative model verifies the one-block instances of Carlson
2016 Part II, Theorem 3.3. The input is any pure-R₂ epsilon-indexed component,
not a numerical experiment. A second block is not obtained by ordinal scaling. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnKappaIndex (Min1 Laws)
open RnKappaRecursion
open Proofs.N61 (canonicalAnswer)
open RnCarlsonRecurrence (AddIndecomp smallInterval_recurrence addIndecomp_opow_omega)
open RnCarlsonRow2Recurrence
open RnSerialCalibration (rows2_rows1 rows_refl)

theorem admissible_epsilon {α : O} (hε : (ω : O)^α=α) :
    1 < α ∧ AddIndecomp α := by
  refine ⟨?_,hε ▸ addIndecomp_opow_omega α⟩
  by_contra h
  have h₁ : α ≤ 1 := le_of_not_gt h
  rcases eq_zero_or_pos α with rfl|p
  · simp at hε
  · have e : α=1 := h₁.antisymm (Order.one_le_iff_pos.mpr p)
    subst α
    rw [Ordinal.opow_one] at hε
    exact Ordinal.one_lt_omega0.ne hε.symm

noncomputable abbrev A : O := canonicalAnswer 2

section Native

variable {rows : Rows}

noncomputable def chart (rows : Rows) (α base x : O) : O := base + kappaVal rows x

theorem chart_strict {α base x y : O} (hR : presents (· ≤ 2) false rows)
    (hy : y < A) (h : x < y) :
    chart rows α base x < chart rows α base y :=
  (add_lt_add_iff_left _).mpr (kappaVal_strictMono hR h hy)

theorem relative_rows_eq_on_first_chart {α base x y : O}
    (hR : presents (· ≤ 2) false rows) (hα : α<A) (hε : (ω : O)^α=α)
    (hbase : kappaVal rows α ∣ base)
    (hx : 0<x) (hxy : x≤y) (hy : y≤α) :
    (rel1 α x y ↔ rows 1 (chart rows α base x) (chart rows α base y)) ∧
    (rel2 α x y ↔ rows 2 (chart rows α base x) (chart rows α base y)) := by
  obtain ⟨α1,αi⟩ := admissible_epsilon hε
  have αp := zero_lt_one.trans α1
  have ha : α < α * ω := by
    nth_rw 1 [←mul_one α]
    exact (mul_lt_mul_iff_right₀ αp).mpr Ordinal.one_lt_omega0
  rcases hxy.lt_or_eq with lt|rfl
  · have hxA : x<A := (lt.trans_le hy).trans hα
    have hyA : y<A := hy.trans_lt hα
    have hr : ¬ rel1 α x y :=
      no_proper_rel1_below_first_limit αp (lt.trans_le hy |>.trans ha) lt
    obtain ⟨q,rfl⟩ := hbase
    have ky : kappaVal rows y ≤ kappaVal rows α :=
      by
        rcases hy.lt_or_eq with h|rfl
        · exact (kappaVal_strictMono hR h hα).le
        · exact le_rfl
    have klt : kappaVal rows x < kappaVal rows y := kappaVal_strictMono hR lt hyA
    have kx : 0 < kappaVal rows x := by
      rw [← kappaVal_zero hR]
      exact kappaVal_strictMono hR hx hxA
    have bar := smallInterval_recurrence hR α1 hα αi q _ _ kx klt.le ky
    have ns : ¬ rows 1 (chart rows α (kappaVal rows α*q) x)
        (chart rows α (kappaVal rows α*q) y) :=
      fun h => (kappaVal_spec hR hyA).1 _ klt (bar.1.mp h)
    exact ⟨iff_of_false hr ns,
      iff_of_false (fun h=>hr (rel2_le_rel1 h)) (fun h=>ns (rows2_rows1 hR h))⟩
  · have hrel2 : rel2 α x x := by
      refine rel2_spec.mpr ⟨le_rfl,fun _ _ _ _ _ _ _ h=>h,?_⟩
      intro X Y _ hy cl
      have hY : Y=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
        (hy _ h).2.not_ge (hy _ h).1
      subst Y
      refine ⟨id,⟨⟨cl,⟨fun _ _ _ _ h=>h,fun _ _ _ _ _ _=>Iff.rfl⟩,?_⟩,
        fun _ _=>rfl⟩,?_⟩
      · intro z hz t ht; exact ⟨id,id⟩
      · simp
    exact ⟨iff_of_true (rel1_refl _ _) (rows_refl (k:=1) hR (by decide) (by decide) _),
      iff_of_true hrel2 (rows_refl (k:=2) hR (by decide) (by decide) _)⟩

/-- In an actual nonfinal `ν` band with zero or successor index the right
endpoint is exactly one full `κ` away, so the first chart is the whole
reduced interval. No hypothesized relative rows occur. -/
theorem short_nu_width {α ξ : O} (hR : presents (· ≤ 2) false rows)
    (hα : α<A) (hε : (ω : O)^α=α)
    (hs : ξ=0 ∨ ∃ η, ξ=η+1) (hξ : ξ<muVal rows α) :
    nuVal rows α (ξ+1) = nuVal rows α ξ + kappaVal rows α := by
  obtain ⟨α1,αi⟩ := admissible_epsilon hε
  rw [nuVal_succ_eq_lh2_add_kappa hR α1 hα αi hξ]
  rcases hs with rfl|⟨η,rfl⟩
  · rw [lh2_nuVal_zero hR α1 hα αi,nuVal_zero hR α1 hα αi]
  · rw [lh2_nuVal_succ_eq_self hR α1 hα αi ((lt_add_one η).trans hξ)]

theorem short_nu_chart_end {α ξ : O} (hR : presents (· ≤ 2) false rows)
    (hα : α<A) (hε : (ω : O)^α=α)
    (hs : ξ=0 ∨ ∃ η, ξ=η+1) (hξ : ξ<muVal rows α) :
    chart rows α (nuVal rows α ξ) α = nuVal rows α (ξ+1) :=
  (short_nu_width hR hα hε hs hξ).symm

theorem short_nu_chart_rows {α ξ x y : O}
    (hR : presents (· ≤ 2) false rows) (hα : α<A) (hε : (ω : O)^α=α)
    (hξ : ξ ≤ muVal rows α) (hx : 0<x) (hxy : x≤y) (hy : y≤α) :
    (rel1 α x y ↔ rows 1 (chart rows α (nuVal rows α ξ) x) (chart rows α (nuVal rows α ξ) y)) ∧
    (rel2 α x y ↔ rows 2 (chart rows α (nuVal rows α ξ) x) (chart rows α (nuVal rows α ξ) y)) := by
  obtain ⟨α1,αi⟩ := admissible_epsilon hε
  exact relative_rows_eq_on_first_chart hR hα hε
    (nuVal_mem_nuSet hR α1 hα αi hξ).2.1 hx hxy hy

end Native

open R1Calculator R1Calculator.PureR1

/-- The numerical end below epsilon zero agrees with the checked pure
calculator. In contrast, multiplying by any base greater than one puts
the image of that endpoint *past* the first relative component. -/
private def checkO1 : NONote := ⟨ONote.oadd .zero 1 .zero,by decide⟩
private def checkO2 : NONote := ⟨ONote.oadd .zero 2 .zero,by decide⟩
private def checkW : NONote := ⟨ONote.oadd checkO1.val 1 .zero,by decide⟩
private def checkW1 : NONote := ⟨ONote.oadd checkO1.val 1 checkO1.val,by decide⟩
private def checkW2 : NONote := ⟨ONote.oadd checkO1.val 1 checkO2.val,by decide⟩

theorem calculator_omega_endpoint :
    endpoint checkW.val = checkW1.val ∧ intervalCheck checkW checkW1 = true ∧
      intervalCheck checkW checkW2 = false := by decide

theorem scaled_first_chart_contrast (ρ : O) (hρ : 1<ρ) :
    rel1 1 ω (ω+1) ∧ ¬ rel1 ρ (ρ*ω) (ρ*(ω+1)) := by
  exact ⟨by simpa using first_limit_rel1_succ (ρ:=(1:O)) zero_lt_one,
    scale_divisible_omega_fails hρ⟩

#print axioms relative_rows_eq_on_first_chart
#print axioms short_nu_chart_end
#print axioms short_nu_chart_rows
#print axioms calculator_omega_endpoint
#print axioms scaled_first_chart_contrast
end LogicUnity.CrossRepo.DotAnswerCoreWall
