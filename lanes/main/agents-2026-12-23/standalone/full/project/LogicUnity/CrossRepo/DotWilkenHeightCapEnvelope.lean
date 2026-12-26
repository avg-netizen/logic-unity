-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightCapEnvelope; 84 of 133 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightTerminalRank

/-! # DotWilkenHeightCapEnvelope

5 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`exponent_le_terminalCap_succ`, `nu_positions_bounded_by_terminal_cap`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnCarlsonRecurrence (exists_add_opow_last)

open RnKappaIndex (IsLh Min1)

theorem earlier_powerCap_le_terminalCap {rows : Rows} (hR : presents (·≤2) false rows)
    {α γ η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η=muVal rows α) (g : γ<η) :
    powerCap rows α γ≤terminalCap rows α η := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have gt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_eq h
  have z := nu_width_strict_power_terminal hR aa ep g h
  let v := nuVal rows α ((ω:O)^η)
  have vL := (nuVal_mem_nuSet hR a1 aa ai h.le).1.2
  apply (chart_adjunction hR aa ep vL).1
  change liftChart rows α v (α*powerWidthIdx rows α γ)≤lhVal α
  rw [←add_zero (α*powerWidthIdx rows α γ),lift_mul_add a0,kappaVal_zero hR,add_zero,
    powerWidthIdx_mul hR aa ep gt]
  exact Order.le_of_lt_succ (((add_lt_add_iff_left v).2 z).trans_eq
    (Ordinal.add_sub_cancel_of_le (vL.trans (lt_add_one _).le)))

theorem relativeIndex_le_lift (α b : O) : relativeIndex α b≤Ordinal.lift.{1} b := by
  let emb : (· < · : MinBelow α b → MinBelow α b → Prop) ↪r
      (· < · : Set.Iio b → Set.Iio b → Prop) :=
    { toFun := fun x=>⟨x.val,x.2.1⟩
      inj' := fun _ _ h=>Subtype.ext (congrArg (fun z : Set.Iio b => z.val) h)
      map_rel_iff' := Iff.rfl }
  exact emb.ordinal_type_le.trans_eq (Ordinal.type_lt_Iio b)

theorem exponent_le_terminalCap_succ {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η=muVal rows α) :
    η≤terminalCap rows α η+1 := by
  obtain ⟨γ,_,ηg,lo,_⟩ := terminal_rank_window hR aa ep h
  have ⟨a1,_⟩ := admissible_epsilon ep
  have G := (Ordinal.lift_le.1 (lo.trans ((relativeIndex_le_lift _ _).trans
    (Ordinal.lift_le.2 (rel1_le (relRoot_reaches _ _)))))) 
  have gmul : γ≤α*γ := by
    calc γ=1*γ := (one_mul _).symm
         _≤α*γ := mul_le_mul_left a1.le _
  have gg : γ≤terminalCap rows α η := gmul.trans G
  exact ηg.trans (Order.succ_mono gg)

theorem all_widths_bounded_by_terminal_cap {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η=muVal rows α) :
    ∀ ξ<muVal rows α, nuWidth rows α ξ≤kappaVal rows α*(terminalCap rows α η+1) := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal rows α
  let b := terminalCap rows α η
  intro ξ nt
  rcases eq_zero_or_pos ξ with rfl|p
  · have e : nuWidth rows α 0=k := by
      rw [nuWidth,nuVal_succ_eq_lh2_add_kappa hR a1 aa ai nt,
        lh2_nuVal_zero hR a1 aa ai,nuVal_zero hR a1 aa ai,Ordinal.add_sub_cancel]
    rw [e,←mul_one k]
    exact mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one b))) k
  · obtain ⟨ζ,γ,eq,pξ⟩ := exists_add_opow_last ξ p
    have pnt := pξ.trans_lt nt
    have g := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (pnt.trans_eq h.symm)
    have d : powerWidthIdx rows α γ≤b := by
      calc
        powerWidthIdx rows α γ = 1*powerWidthIdx rows α γ := (one_mul _).symm
        _ ≤ powerCap rows α γ := mul_le_mul_left a1.le _
        _ ≤ b := earlier_powerCap_le_terminalCap hR aa ep h g
    have nt' : ζ+(ω:O)^γ<muVal rows α := eq ▸ nt
    rw [eq,nuWidth_shift hR aa ep (Ordinal.opow_pos _ Ordinal.omega0_pos) nt',
      ←powerWidthIdx_mul hR aa ep pnt]
    exact mul_le_mul_right (d.trans (lt_add_one b).le) _

theorem nu_positions_bounded_by_terminal_cap {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η=muVal rows α) :
    ∀ ξ≤muVal rows α, nuVal rows α ξ≤kappaVal rows α+
      (kappaVal rows α*(terminalCap rows α η+1))*ξ := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal rows α
  let w := k*(terminalCap rows α η+1)
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro _
    simp [nuVal_zero hR a1 aa ai]
  | add_one j ih =>
    intro jμ
    have nt := (lt_add_one j).trans_le jμ
    rw [←nuWidth_endpoint hR aa ep nt]
    change nuVal rows α j+nuWidth rows α j≤k+w*(j+1)
    rw [mul_add_one,←add_assoc]
    exact add_le_add (ih nt.le) (all_widths_bounded_by_terminal_cap hR aa ep h j nt)
  | limit j lim ih =>
    intro jμ
    rw [nuVal_isLimit_eq_iSup hR a1 aa ai lim jμ]
    exact Ordinal.iSup_le fun q =>
      (ih q.1 q.2 (q.2.le.trans jμ)).trans
        ((add_le_add_iff_left _).2 (mul_le_mul_right q.2.le _))

end LogicUnity.CrossRepo.DotWilkenHeight
