-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightLimitCalibration; 119 of 139 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightGridExclusion
import LogicUnity.CrossRepo.DotWilkenHeightLimitWall

/-! # DotWilkenHeightLimitCalibration

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`powerWidthIdx`, `powerCap`, `limitPowerCut`, `powerWidthIdx_mul`, `powerCap_image`, `powerCap_strict`,
`limitPowerCut_bounds`, `native_power_limit_cap`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (IsLh Min1)

noncomputable def powerWidthIdx (rows : Rows) (α η : O) : O :=
  nuWidth rows α ((ω:O)^η) / kappaVal rows α

noncomputable def powerCap (rows : Rows) (α η : O) : O :=
  α * powerWidthIdx rows α η

noncomputable def limitPowerCut (rows : Rows) (α η : O) : O :=
  α * (⨆ g : Set.Iio η, powerWidthIdx rows α g.val)

theorem powerWidthIdx_mul {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η<muVal rows α) :
    kappaVal rows α * powerWidthIdx rows α η = nuWidth rows α ((ω:O)^η) := by
  obtain ⟨j,J⟩ := nuWidth_grid hR aa ep h
  unfold powerWidthIdx
  rw [J,Ordinal.mul_div_cancel _ (zero_lt_one.trans (native_kappa_gt_one hR aa ep)).ne']

theorem powerCap_image {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η<muVal rows α) :
    liftChart rows α (nuVal rows α ((ω:O)^η)) (powerCap rows α η)=nuVal rows α ((ω:O)^η+1) := by
  unfold powerCap
  rw [←add_zero (α * powerWidthIdx rows α η),
    lift_mul_add (zero_lt_one.trans (admissible_epsilon ep).1), kappaVal_zero hR,add_zero,
    powerWidthIdx_mul hR aa ep h,nuWidth_endpoint hR aa ep h]

theorem powerCap_strict {rows : Rows} (hR : presents (·≤2) false rows)
    {α γ η : O} (aa : α<A) (ep : (ω:O)^α=α) (g : γ<η) (h : (ω:O)^η<muVal rows α) :
    powerCap rows α γ < powerCap rows α η := by
  have hg := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans h
  have lt := nu_width_strict_power_nonterminal hR aa ep g h
  rw [←powerWidthIdx_mul hR aa ep hg,←powerWidthIdx_mul hR aa ep h] at lt
  exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans (admissible_epsilon ep).1)).2
    ((mul_lt_mul_iff_right₀ (zero_lt_one.trans (native_kappa_gt_one hR aa ep))).1 lt)

theorem limitPowerCut_bounds {rows : Rows} (hR : presents (·≤2) false rows)
    {α γ η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit η) (g : γ<η) (h : (ω:O)^η≤muVal rows α) :
    powerCap rows α γ < limitPowerCut rows α η := by
  have j := lim.add_one_lt g
  have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 j).trans_le h
  exact (powerCap_strict hR aa ep (lt_add_one γ) nt).trans_le
    ((mul_le_mul_iff_right₀ (zero_lt_one.trans (admissible_epsilon ep).1)).2
      (Ordinal.le_iSup (fun k : Set.Iio η=>powerWidthIdx rows α k.val) ⟨γ+1,j⟩))

theorem native_power_limit_cap {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit η) (h : (ω:O)^η<muVal rows α) :
    let c := limitPowerCut rows α η
    ∃ e, c≤e ∧ IsLh (rel1 α) (relRoot α c) e ∧
      (∀ z≤e, ¬rel1 α z (e+1)) ∧
      ((∃ j, e=α*(j+1)) → powerCap rows α η=e) ∧
      ((¬∃ j, e=α*(j+1)) → powerCap rows α η=e+α) := by
  let c := limitPowerCut rows α η
  let q := (ω:O)^η
  let v := nuVal rows α q
  let k := kappaVal rows α
  let l := liftChart rows α v
  let V := nuVal rows α (q+1)
  let b := powerCap rows α η
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have P := powerCap_image hR aa ep h
  have m := chart_strictMono (v:=v) hR aa ep
  have vd := (nuVal_mem_nuSet hR a1 aa ai h.le).2.1
  have cut : 0<c ∧ α∣c ∧ l c∈blockJBar rows α q ∧
      ∀ γ<η, v+nuWidth rows α ((ω:O)^γ)≤l c :=
    power_limit_grid_cut_exact hR aa ep (pos_iff_ne_zero.2 lim.ne_bot) h.le
  obtain ⟨e,ce,reach,wall,lo,up,ex⟩ := power_component_grid_bracket_at hR aa ep h cut.1 cut.2.2.1 cut.2.2.2
  refine ⟨e,ce,reach,wall,?_,?_⟩
  · rintro ⟨j,J⟩
    apply m.injective
    change l b=l e
    apply le_antisymm _ (lo.trans_eq P.symm)
    by_contra! lt
    have E : l e=v+k*(j+1) := by
      rw [J]
      change liftChart rows α v (α*(j+1))=_
      rw [←add_zero (α*(j+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
    have bar : l e∈blockJBar rows α q := by
      unfold blockJBar
      rw [if_pos h]
      exact ⟨chart_base_le ..,lt.trans_eq P⟩
    have R := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai h.le).2
      ⟨bar,E.symm ▸ dvd_add vd (dvd_mul_right _ _)⟩
    have older (γ : O) (gq : (ω:O)^γ<q) : nuWidth rows α ((ω:O)^γ)<k*(j+1) := by
      have g := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 gq
      have step := ((limitPowerCut_bounds hR aa ep lim g h.le).trans_le ce).trans_eq J
      rw [powerCap] at step
      exact (powerWidthIdx_mul hR aa ep (gq.trans h)).symm ▸
        ((mul_lt_mul_iff_right₀ kp).2 ((mul_lt_mul_iff_right₀ ap).1 step))
    exact power_wall_no_interior_successor_grid hR aa ep h.le
      (fun z _ hz=>by rw [←J]; exact wall z (hz.trans_eq J.symm)) older (E ▸ R)
  · intro no
    have one : e%α≠0 ∨ Order.IsSuccLimit (e/α) := by
      by_cases er : e%α=0
      · right
        have d := div_add_mod e α
        rw [er,add_zero] at d
        refine Order.isSuccLimit_iff_of_orderBot.2 ⟨?_,?_⟩
        · intro z
          change e/α=0 at z
          rw [z,mul_zero] at d
          exact (cut.1.trans_le ce).ne' d.symm
        · intro j jt
          have je : j+1 = e/α := le_antisymm (Order.add_one_le_of_lt jt.1)
            (not_lt.mp fun gg=>jt.2 (lt_add_one j) gg)
          exact no ⟨j,d.symm.trans (congrArg (α*·) je.symm)⟩
      · exact Or.inl er
    have ea : e+α=α*(e/α+1) := by
      calc
        e+α = (α*(e/α)+e%α)+α := congrArg (·+α) (div_add_mod e α).symm
        _ = α*(e/α)+α := by
          rw [add_assoc]
          congr 1
          have mm := Ordinal.mod_lt e ap.ne'
          rw [←ep] at mm ⊢
          exact (Ordinal.isPrincipal_add_omega0_opow α).add_eq_right mm
        _ = _ := (mul_add_one _ _).symm
    apply m.injective
    change l b=l (e+α)
    change l b=V at P
    rw [P,ea]
    change nuVal rows α ((ω:O)^η+1)=_
    rw [ex one]
    change _=liftChart rows α v (α*(e/α+1))
    rw [←add_zero (α*(e/α+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]

end LogicUnity.CrossRepo.DotWilkenHeight
