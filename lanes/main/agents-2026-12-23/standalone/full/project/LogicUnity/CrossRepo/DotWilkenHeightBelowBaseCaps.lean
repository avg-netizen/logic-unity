-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightBelowBaseCaps; 85 of 103 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightCellClassifier
import LogicUnity.CrossRepo.DotWilkenHeightSparseBarrier

/-! # DotWilkenHeightBelowBaseCaps

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`powerCap_below_base`, `limit_cut_through_base`, `terminal_cap_below_base`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (IsLh Min1 Wall)

private theorem last_of_component_unique {ρ c e f : O}
    (R:IsLh (rel1 ρ) c e) (S:IsLh (rel1 ρ) c f) : e=f :=
  (S.2 R.1).antisymm (R.2 S.1)

private theorem eps_add_mul_residue {α η r : O} (ep:(ω:O)^α=α) (rα:r<α) :
    α*η+r+α=α*(η+1) := by
  rw [add_assoc,mul_add_one]
  have p : IsPrincipal (·+·) α := ep ▸ Ordinal.isPrincipal_add_omega0_opow α
  rw [p.add_eq_right rα]

private theorem below_base_cut_of_older {rows : Rows}
    {α η : O} (ep : (ω:O)^α=α) (lim : Order.IsSuccLimit η)
    (older : ∀ γ<η, powerCap rows α γ=α*(γ+1)) :
    limitPowerCut rows α η=α*η := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  let f := fun g : Set.Iio η => powerWidthIdx rows α g.val
  have F (g : Set.Iio η) : f g=g.val+1 := (mul_left_cancel₀ ap.ne') (older g.val g.2)
  unfold limitPowerCut
  congr 1
  change (⨆ g,f g)=η
  refine le_antisymm (Ordinal.iSup_le fun g=>(F g).trans_le (lim.add_one_lt g.2).le) ?_
  apply le_of_forall_lt
  intro x xl
  let g : Set.Iio η := ⟨x,xl⟩
  exact ((lt_add_one x).trans_eq (F g).symm).trans_le (Ordinal.le_iSup f g)

theorem powerCap_below_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (ha : η<α)
    (nt : (ω:O)^η<muVal rows α) :
    powerCap rows α η=α*(η+1) := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  induction η using Ordinal.limitRecOn with
  | zero =>
    have W := finite_power_width_law hR aa ep 0 (by simpa only [Nat.cast_zero] using nt)
    simp only [Nat.cast_zero] at W
    unfold powerCap powerWidthIdx
    rw [W,Ordinal.mul_div_cancel _ kp.ne']
  | add_one n ih =>
    have old := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one n)).trans nt
    rw [powerCap_succ hR aa ep nt,ih ((lt_add_one n).trans ha) old,←mul_add_one]
  | limit n lim ih =>
    have N := below_base_cut_of_older ep lim (rows:=rows) fun γ g => ih γ g (g.trans ha)
      (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans nt)
    obtain ⟨r,rα,E,M⟩ := relative_cell_classifier_eps ep ha (pos_iff_ne_zero.2 lim.ne_bot)
    have root : relRoot α (α*n)=α*n := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
    obtain ⟨e,_,R,_,_,out⟩ := native_power_limit_cap hR aa ep lim nt
    rw [N,root] at R
    have eE := last_of_component_unique R E
    have no : ¬∃ j,e=α*(j+1) := by
      rintro ⟨j,J⟩
      have eq := eE.symm.trans J
      have lo : n≤j+1 := (mul_le_mul_iff_right₀ a0).1 (le_self_add.trans_eq eq)
      have hi : j+1<n+1 := (mul_lt_mul_iff_right₀ a0).1 (by
        rw [←J,eE,mul_add_one]
        exact (add_lt_add_iff_left _).2 rα)
      have en := lo.antisymm (Order.le_of_lt_succ hi)
      exact (lim.add_one_lt ((lt_add_one j).trans_eq en.symm)).ne en.symm
    rw [out no,eE,eps_add_mul_residue ep rα]

theorem limit_cut_through_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (lim : Order.IsSuccLimit η) (h : η≤α)
    (nt : (ω:O)^η≤muVal rows α) : limitPowerCut rows α η=α*η :=
  below_base_cut_of_older ep lim (rows:=rows) fun _ g=>
    powerCap_below_base hR aa ep (g.trans_le h)
      (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_le nt)

theorem terminal_cap_below_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (ha : η<α)
    (term : (ω:O)^η=muVal rows α) : terminalCap rows α η<α*(η+1) := by
  induction η using Ordinal.limitRecOn with
  | zero =>
    exfalso
    exact Ordinal.one_lt_omega0.not_ge ((omega0_le_muVal hR aa ep).trans_eq (term.symm.trans (Ordinal.opow_zero _)))
  | add_one n _ =>
    have old := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one n)).trans_eq term
    obtain ⟨d,da,eq⟩ := terminal_succ_cap hR aa ep term
    rw [eq,powerCap_below_base hR aa ep ((lt_add_one n).trans ha) old]
    exact ((add_lt_add_iff_left _).2 da).trans_eq (mul_add_one _ _).symm
  | limit n lim _ =>
    have ce := limit_cut_through_base hR aa ep lim ha.le term.le
    obtain ⟨e,R,_,_,U⟩ := terminal_finite_tail_cut_bounds hR aa ep lim 0 (by
      rw [Nat.cast_zero,add_zero]; exact term)
    obtain ⟨r,rα,E,_⟩ := relative_cell_classifier_eps ep ha (pos_iff_ne_zero.2 lim.ne_bot)
    rw [ce] at R
    have er := last_of_component_unique R E
    simp only [Nat.cast_zero,add_zero,zero_add,mul_one,er,eps_add_mul_residue ep rα] at U
    exact U

end LogicUnity.CrossRepo.DotWilkenHeight
