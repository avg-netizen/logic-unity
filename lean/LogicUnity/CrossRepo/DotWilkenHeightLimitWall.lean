import LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents
import LogicUnity.CrossRepo.DotWilkenHeightGeneralWallBound
import LogicUnity.CrossRepo.DotWilkenHeightTerminalGrowth
import LogicUnity.CrossRepo.DotWilkenHeightPowerGrowth
namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one grid_mono on_grid)
open RnCarlsonRow2Recurrence RnKappaRecursion
open RnKappaIndex (IsLh)

theorem relative_component_last_wall {ρ c cap : O} (rp : 0<ρ) (c0 : 0<c)
    (cle : c≤cap)
    (closed : ∀ a,0<a → a≤cap → ∀ y,rel1 ρ a y → y≤cap) :
    ∃ e, c≤e ∧ e≤cap ∧ IsLh (rel1 ρ) (relRoot ρ c) e ∧
      ∀ a≤e, ¬rel1 ρ a (e+1) := by
  let r := relRoot ρ c
  let S := {z : O | rel1 ρ r z}
  have rpos := relRoot_pos rp c0
  have rle : r≤c := rel1_le (relRoot_reaches ρ c)
  have hS : c∈S := relRoot_reaches ρ c
  have Sne : S.Nonempty := ⟨c,hS⟩
  have bd : BddAbove S := ⟨cap,fun y hy=>closed r rpos (rle.trans cle) y hy⟩
  let e := sSup S
  have ce : c≤e := le_csSup bd hS
  have ec : e≤cap := csSup_le Sne (fun y hy=>closed r rpos (rle.trans cle) y hy)
  have maxE : ∀ y∈S,y≤e := fun y hy=>le_csSup bd hy
  have rE : rel1 ρ r e := by
    by_cases h : e∈S
    · exact h
    have cE : c<e := ce.lt_of_ne fun p=>h (p ▸ hS)
    have below (z : O) (ze : z<e) : ∃ x∈S,z<x ∧ x<e := by
      obtain ⟨x,mx,lt⟩ : ∃ x∈S,z<x := by
        by_contra! no
        exact ze.not_ge (csSup_le Sne no)
      exact ⟨x,mx,lt,(maxE x mx).lt_of_ne fun z=>h (z ▸ mx)⟩
    have lim : Order.IsSuccLimit e := by
      refine Order.isSuccLimit_iff_of_orderBot.2 ⟨(c0.trans cE).ne',?_⟩
      intro x hx
      obtain ⟨z,_,a,b⟩ := below x hx.1
      exact hx.2 a b
    apply relative_first_limit lim (rle.trans_lt cE)
    intro y yr ye
    obtain ⟨x,hx,xy,xe⟩ := below y ye
    exact relative_first_between yr xy.le hx
  refine ⟨e,ce,ec,⟨rE,maxE⟩,?_⟩
  intro a ae rr
  have ar := relative_first_between ae (lt_add_one e).le rr
  have R : relRoot ρ e=r := by
    have A := relRoot_eq_of_first rp rE
    have B := relRoot_eq_of_first rp (relRoot_reaches ρ c)
    exact A.symm.trans B
  have ra : r≤a := R ▸ relRoot_le ar
  have toA := relative_first_between ra ae rE
  exact (lt_add_one e).not_ge (maxE _ (relative_first_trans rp toA rr))

/-- The supremum of the earlier power widths has a chart lift inside
the larger power block, including in the terminal block. This does
not yet identify the index of the relative component containing it. -/
theorem power_limit_grid_cut_exact {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (epos : 0<η)
    (top : (ω:O)^η≤muVal rows α) :
    let c := α*(⨆ g : Set.Iio η, nuWidth rows α ((ω:O)^g.val)/kappaVal rows α)
    0<c ∧ α∣c ∧ liftChart rows α (nuVal rows α ((ω:O)^η)) c∈blockJBar rows α ((ω:O)^η) ∧
      ∀ γ : O, γ<η →
        nuVal rows α ((ω:O)^η)+nuWidth rows α ((ω:O)^γ)
          ≤liftChart rows α (nuVal rows α ((ω:O)^η)) c := by
  classical
  let q := (ω:O)^η
  let v := nuVal rows α q
  let k := kappaVal rows α
  let l := liftChart rows α v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have hv := nuVal_mem_nuSet hR a1 aa ai top
  let d (g : Set.Iio η) : O := nuWidth rows α ((ω:O)^g.val)/k
  have Gμ (g : Set.Iio η) : (ω:O)^g.val<muVal rows α :=
    ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g.2).trans_le top
  have D (g : Set.Iio η) : k*d g=nuWidth rows α ((ω:O)^g.val) := by
    obtain ⟨i,e⟩ := nuWidth_grid hR aa ep (Gμ g)
    change k*(nuWidth rows α ((ω:O)^g.val)/k)=_
    rw [e,Ordinal.mul_div_cancel _ kp.ne']
  let δ := ⨆ g : Set.Iio η,d g
  let c := α*δ
  have g0 : (⟨0,epos⟩ : Set.Iio η)∈(Set.univ : Set (Set.Iio η)) := Set.mem_univ _
  have positive : 0<d ⟨0,epos⟩ := by
    let z : Set.Iio η := ⟨0,epos⟩
    obtain ⟨i,eq⟩ := nuWidth_grid hR aa ep (Gμ z)
    have de : 0<nuWidth rows α ((ω:O)^z.val) :=
      eq ▸ mul_pos kp (zero_le.trans_lt (lt_add_one i))
    exact pos_iff_ne_zero.mpr fun h=>by
      rw [←D z,h,mul_zero] at de
      exact de.false
  have δp : 0<δ := positive.trans_le (Ordinal.le_iSup d ⟨0,epos⟩)
  have cl : l c=v+k*δ := by
    change liftChart rows α v (α*δ)=_
    rw [←add_zero (α*δ),lift_mul_add ap,kappaVal_zero hR,add_zero]
  refine ⟨mul_pos ap δp,dvd_mul_right _ _,?_,?_⟩
  · unfold blockJBar
    split_ifs with nt
    · obtain ⟨j,J⟩ := nuWidth_grid hR aa ep nt
      have bj : δ≤j := Ordinal.iSup_le fun g => by
        have h := nu_width_strict_power_nonterminal hR aa ep g.2 nt
        have lt : k*d g<k*(j+1) := (D g).trans_lt (h.trans_eq J)
        exact Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ kp).1 lt)
      have cmp : v+k*δ<v+nuWidth rows α q := by
        rw [J]
        exact (grid_mono kp v) (bj.trans_lt (lt_add_one j))
      exact ⟨chart_base_le ..,cl.trans_lt (cmp.trans_eq (nuWidth_endpoint hR aa ep nt))⟩
    · have term : q=muVal rows α := le_antisymm top (not_lt.mp nt)
      have reach (g : Set.Iio η) : v+k*d g≤lhVal α := by
        have h := nu_width_strict_power_terminal hR aa ep g.2 term
        have t : v+nuWidth rows α ((ω:O)^g.val)<lhVal α+1 := by
          exact ((add_lt_add_iff_left v).2 h).trans_eq (Ordinal.add_sub_cancel_of_le
            (hv.1.2.trans (lt_add_one _).le))
        exact (congrArg (v+·) (D g)).trans_le (Order.le_of_lt_succ t)
      have st : δ≤slot v k (lhVal α) := Ordinal.iSup_le fun g => by
        have hi := dvd_le_pin kp hv.2.1 (dvd_add hv.2.1 (dvd_mul_right _ _))
          (show v≤v+k*d g from le_self_add) (reach g)
        exact (grid_mono kp v).le_iff_le.mp hi
      exact ⟨chart_base_le ..,cl.trans_le (((grid_mono kp v).monotone st).trans (pin_le hv.1.2))⟩
  · intro γ γη
    change v+nuWidth rows α ((ω:O)^γ)≤l c
    rw [cl,←D ⟨γ,γη⟩]
    exact (grid_mono kp v).monotone (Ordinal.le_iSup d ⟨γ,γη⟩)

theorem power_limit_grid_cut {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (epos : 0<η)
    (top : (ω:O)^η≤muVal rows α) :
    ∃ c, 0<c ∧ α∣c ∧ liftChart rows α (nuVal rows α ((ω:O)^η)) c∈blockJBar rows α ((ω:O)^η) ∧
      ∀ γ : O, γ<η →
        nuVal rows α ((ω:O)^η)+nuWidth rows α ((ω:O)^γ)
          ≤liftChart rows α (nuVal rows α ((ω:O)^η)) c := by
  let c := α*(⨆ g : Set.Iio η, nuWidth rows α ((ω:O)^g.val)/kappaVal rows α)
  exact ⟨c,power_limit_grid_cut_exact hR aa ep epos top⟩

/-- The larger power's boundary is trapped at the grid cell of the last
point of one actual relative component. If the component ends off the
grid, its next grid point is exactly the native boundary. -/
theorem power_component_grid_bracket_at {rows : Rows} (hR : presents (·≤2) false rows)
    {α η c : O} (aa : α<A) (ep : (ω:O)^α=α)
    (top : (ω:O)^η<muVal rows α)
    (cp : 0<c)
    (inB : liftChart rows α (nuVal rows α ((ω:O)^η)) c∈blockJBar rows α ((ω:O)^η))
    (grow : ∀ γ : O, γ<η → nuVal rows α ((ω:O)^η)+nuWidth rows α ((ω:O)^γ)
      ≤liftChart rows α (nuVal rows α ((ω:O)^η)) c) :
    ∃ e, c≤e ∧ IsLh (rel1 α) (relRoot α c) e ∧
      (∀ z≤e, ¬rel1 α z (e+1)) ∧
      liftChart rows α (nuVal rows α ((ω:O)^η)) e≤nuVal rows α ((ω:O)^η+1) ∧
      nuVal rows α ((ω:O)^η+1)≤nuVal rows α ((ω:O)^η)+kappaVal rows α*(e/α+1) ∧
      (e%α≠0 ∨ Order.IsSuccLimit (e/α) →
        nuVal rows α ((ω:O)^η+1)=nuVal rows α ((ω:O)^η)+kappaVal rows α*(e/α+1)) := by
  classical
  let q := (ω:O)^η
  let v := nuVal rows α q
  let V := nuVal rows α (q+1)
  let k := kappaVal rows α
  let l := liftChart rows α v
  let M := lh2 rows v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have m := chart_strictMono (v:=v) hR aa ep
  have S := nuVal_le_lh2_le_lhVal hR a1 aa ai top.le
  have vd := (nuVal_mem_nuSet hR a1 aa ai top.le).2.1
  obtain ⟨j,dj⟩ := nuWidth_grid hR aa ep top
  let cap := α*(j+1)
  have capE : l cap=V := by
    change l cap=nuVal rows α (q+1)
    rw [←nuWidth_endpoint hR aa ep top]
    change liftChart rows α v (α*(j+1))=v+nuWidth rows α q
    rw [←add_zero (α*(j+1)),lift_mul_add ap,kappaVal_zero hR,add_zero,dj]
  have cLt : l c<V := by
    unfold blockJBar at inB
    rw [if_pos top] at inB
    exact inB.2
  have cle : c≤cap := m.le_iff_le.mp (cLt.le.trans_eq capE.symm)
  obtain ⟨e,ce,ec,reach,wall⟩ :=
    relative_component_last_wall ap cp cle (fun a p le y r=>
      nonterminal_chart_bounds_relative_component hR aa ep top p le capE r)
  have gl (γ : O) (gt : (ω:O)^γ < (ω:O)^η) :
      v+nuWidth rows α ((ω:O)^γ)≤l e :=
    (grow γ ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 gt)).trans (m.monotone ce)
  have no := power_wall_no_extra_cell hR aa ep top.le (cp.trans_le ce) (fun z _=>wall z) gl
  let t := v+k*(e/α+1)
  have tM : M<t := by
    by_contra! h
    have z : t∈blockJ rows α q := ⟨le_self_add,h⟩
    exact no ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai top.le).2
      ⟨z,dvd_add vd (dvd_mul_right _ _)⟩)
  obtain ⟨i,ei⟩ := on_grid kp vd S.2.2 S.1
  have il : i≤e/α := Order.le_of_lt_succ ((grid_mono kp v).lt_iff_lt.mp (ei.symm.trans_lt tM))
  have Ve : V=M+k := nuVal_succ_eq_lh2_add_kappa hR a1 aa ai top
  have ei' : M=v+k*i := ei
  have Vle : V≤t := by
    rw [Ve,ei',add_assoc,←mul_add_one]
    exact (grid_mono kp v).monotone (Order.succ_mono il)
  have lo : l e≤V := (m.monotone ec).trans_eq capE
  refine ⟨e,ce,reach,wall,lo,Vle,?_⟩
  intro hr
  have VG : V=v+k*(i+1) := Ve.trans (by rw [ei',add_assoc,←mul_add_one])
  have floorL : v+k*(e/α)≤l e := le_self_add
  have iSucc : e/α < i+1 := by
    rcases hr with er|lim
    · have r : 0<e%α := pos_iff_ne_zero.mpr er
      have kr := (zero_le (a:=kappaVal rows 0)).trans_lt
        (kappaVal_strictMono hR r ((Ordinal.mod_lt e ap.ne').trans aa))
      have strict : v+k*(e/α)<l e := by
        change _ < (v+k*(e/α))+kappaVal rows (e%α)
        exact lt_add_of_pos_right _ kr
      exact (grid_mono kp v).lt_iff_lt.mp ((strict.trans_le lo).trans_eq VG)
    · have le := (grid_mono kp v).le_iff_le.mp ((floorL.trans lo).trans_eq VG)
      rcases le.lt_or_eq with lt|eq
      · exact lt
      · exact False.elim ((lim.add_one_lt ((lt_add_one i).trans_eq eq.symm)).ne eq.symm)
  have hi : e / α + 1 ≤ i + 1 := Order.succ_le_of_lt iSucc
  exact le_antisymm Vle ((grid_mono kp v).monotone hi |>.trans_eq VG.symm)

theorem power_component_grid_bracket {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (pos : 0<η)
    (top : (ω:O)^η<muVal rows α) :
    ∃ c e, 0<c ∧ c≤e ∧ IsLh (rel1 α) (relRoot α c) e ∧
      liftChart rows α (nuVal rows α ((ω:O)^η)) e≤nuVal rows α ((ω:O)^η+1) ∧
      nuVal rows α ((ω:O)^η+1)≤nuVal rows α ((ω:O)^η)+kappaVal rows α*(e/α+1) ∧
      (e%α≠0 ∨ Order.IsSuccLimit (e/α) →
        nuVal rows α ((ω:O)^η+1)=nuVal rows α ((ω:O)^η)+kappaVal rows α*(e/α+1)) := by
  obtain ⟨c,cp,_,inB,grow⟩ := power_limit_grid_cut hR aa ep pos top.le
  obtain ⟨e,ce,reach,_,lo,up,exactUp⟩ := power_component_grid_bracket_at hR aa ep top cp inB grow
  exact ⟨c,e,cp,ce,reach,lo,up,exactUp⟩

theorem terminal_power_component_cell_at {rows : Rows} (hR : presents (·≤2) false rows)
    {α η c : O} (aa : α<A) (ep : (ω:O)^α=α)
    (top : (ω:O)^η=muVal rows α)
    (cp : 0<c)
    (inB : liftChart rows α (nuVal rows α ((ω:O)^η)) c∈blockJBar rows α ((ω:O)^η))
    (grow : ∀ γ : O, γ<η → nuVal rows α ((ω:O)^η)+nuWidth rows α ((ω:O)^γ)
      ≤liftChart rows α (nuVal rows α ((ω:O)^η)) c) :
    ∃ e, c≤e ∧ IsLh (rel1 α) (relRoot α c) e ∧
      (∀ z≤e, ¬rel1 α z (e+1)) ∧
      e≤lowerChart rows α (nuVal rows α ((ω:O)^η)) (lhVal α) ∧
      liftChart rows α (nuVal rows α ((ω:O)^η)) e≤lhVal α ∧
      lhVal α<nuVal rows α ((ω:O)^η)+kappaVal rows α*(e/α+1) := by
  classical
  let q := (ω:O)^η
  let v := nuVal rows α q
  let k := kappaVal rows α
  let l := liftChart rows α v
  let L := lhVal α
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have m := chart_strictMono (v:=v) hR aa ep
  have vS := nuVal_mem_nuSet hR a1 aa ai top.le
  have vL : v≤L := vS.1.2
  let cap := lowerChart rows α v L
  have cLe : l c≤L := by
    unfold blockJBar at inB
    rw [if_neg (not_lt_of_ge top.ge)] at inB
    exact inB.2
  have cle : c≤cap := (chart_adjunction hR aa ep vL).1 cLe
  have capEq : cap=lowerChart rows α (nuVal rows α (muVal rows α)) (lhVal α) := by
    change lowerChart rows α (nuVal rows α q) (lhVal α)=_
    have eqQ : q=muVal rows α := top
    rw [eqQ]
  obtain ⟨e,ce,ec,reach,wall⟩ :=
    relative_component_last_wall ap cp cle (fun a p le y r=>
      (terminal_chart_bounds_relative_component hR aa ep p (le.trans_eq capEq) r).trans_eq capEq.symm)
  have gl (γ : O) (gt : (ω:O)^γ < (ω:O)^η) :
      v+nuWidth rows α ((ω:O)^γ)≤l e :=
    (grow γ ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 gt)).trans (m.monotone ce)
  have no := power_wall_no_extra_cell hR aa ep top.le (cp.trans_le ce) (fun z _=>wall z) gl
  refine ⟨e,ce,reach,wall,ec,(chart_adjunction hR aa ep vL).2 ec,?_⟩
  by_contra! big
  let t := v+k*(e/α+1)
  have tz : t∈blockJBar rows α q := by
    unfold blockJBar
    rw [if_neg (not_lt_of_ge top.ge)]
    exact ⟨le_self_add,big⟩
  exact no ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai top.le).2
    ⟨tz,dvd_add vS.2.1 (dvd_mul_right _ _)⟩)

theorem terminal_power_component_cell {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (pos : 0<η)
    (top : (ω:O)^η=muVal rows α) :
    ∃ c e, 0<c ∧ c≤e ∧ IsLh (rel1 α) (relRoot α c) e ∧
      liftChart rows α (nuVal rows α ((ω:O)^η)) e≤lhVal α ∧
      lhVal α<nuVal rows α ((ω:O)^η)+kappaVal rows α*(e/α+1) := by
  obtain ⟨c,cp,_,inB,grow⟩ := power_limit_grid_cut hR aa ep pos top.le
  obtain ⟨e,ce,reach,_,_,lo,up⟩ := terminal_power_component_cell_at hR aa ep top cp inB grow
  exact ⟨c,e,cp,ce,reach,lo,up⟩

set_option pp.fullNames true in
#print axioms relative_component_last_wall
set_option pp.fullNames true in
#print axioms power_limit_grid_cut
set_option pp.fullNames true in
#print axioms power_component_grid_bracket
set_option pp.fullNames true in
#print axioms terminal_power_component_cell
end LogicUnity.CrossRepo.DotWilkenHeight
