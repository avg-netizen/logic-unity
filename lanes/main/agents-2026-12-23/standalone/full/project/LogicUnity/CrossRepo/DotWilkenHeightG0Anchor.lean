-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightG0Anchor; 181 of 203 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightSelfExceedingAnchor
import LogicUnity.CrossRepo.HeightThetaGammaZero
import LogicUnity.CrossRepo.RnSharpGammaZero

/-! # DotWilkenHeightG0Anchor

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`mu_self_exceeds_to_mul_omega`, `nuVal_at_self_exceeding_mul_omega`, `first_self_exceeding_G0_diagram`,
`gamma0_le_of_first_self_exceeding`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (IsLh Min1)

theorem mu_self_exceeds_to_mul_omega {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : α<muVal rows α) : α*ω≤muVal rows α := by
  obtain ⟨η,_,E⟩ := muVal_exists_opow hR aa ep
  have g := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
    (ep.trans_lt (nt.trans_eq E))
  calc
    α*ω = (ω:O)^(α+1) := by rw [Ordinal.opow_add_one,ep]
    _ ≤ (ω:O)^η := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (Order.add_one_le_of_lt g)
    _ = _ := E.symm

private theorem mul_omega_cofinal (a : O) (p : 0<a) :
    ∀ x<a*ω, ∃ n : ℕ, x<a*(n:O) := by
  intro x X
  have d := (Ordinal.lt_mul_iff_div_lt p.ne').1 X
  have dl := Ordinal.isSuccLimit_omega0.add_one_lt d
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 dl
  exact ⟨n,(Ordinal.lt_mul_iff_div_lt p.ne').2 ((lt_add_one (x/a)).trans_eq N)⟩

theorem nuVal_at_self_exceeding_mul_omega {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : α<muVal rows α) :
    nuVal rows α (α*ω)=(kappaVal rows α*α)*ω := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have top := mu_self_exceeds_to_mul_omega hR aa ep nt
  let k := kappaVal rows α
  let v := k*α
  let m := lh2 rows (nuVal rows α α)
  have vp : 0<v := mul_pos kp ap
  have E : nuVal rows α α=v := nuVal_at_base_of_mu_ge_base hR aa ep nt.le
  have mlo : v≤m := E ▸ (nuVal_le_lh2_le_lhVal hR a1 aa ai nt.le).1
  have mhi : m≤v*3 := by
    have Z := powerCap_image hR aa ep (ep.trans_lt nt)
    rw [powerCap_at_base hR aa ep nt,ep] at Z
    rw [←add_zero (α*(α+1)),lift_mul_add ap,kappaVal_zero hR,add_zero,E,mul_add_one,
      ←add_assoc,nuVal_succ_eq_lh2_add_kappa hR a1 aa ai nt] at Z
    have kv : k≤v := by
      change k≤k*α
      nth_rw 1 [←mul_one k]
      exact mul_le_mul_right a1.le _
    calc m ≤ m+k := le_self_add
         _ = v+v+k := Z.symm
         _ ≤ v+v+v := (add_le_add_iff_left _).2 kv
         _ = v*3 := by
           have three : (3:O)=1+1+1 := by norm_num
           rw [three,mul_add,mul_add,mul_one]
  have nat_lt (n : ℕ) : α*(n:O)<α*ω :=
    (mul_lt_mul_iff_right₀ ap).2 (Ordinal.natCast_lt_omega0 n)
  have addα (n : ℕ) : (α+1)+α*((n+1:ℕ):O)=α*((n+1+1:ℕ):O) := by
    have one : 1+α=α := ai.2 1 a1
    have F : (↑(n+1):O)=1+(n:O) := by exact_mod_cast (Nat.add_comm n 1)
    have F2 : (↑(n+1+1):O)=1+((n+1:ℕ):O) := by exact_mod_cast (Nat.add_comm (n+1) 1)
    rw [F2,F]
    simp only [mul_add,mul_one]
    rw [add_assoc,←add_assoc 1,one]
  have bounds (n : ℕ) :
      v*((n+1:ℕ):O)≤nuVal rows α (α*((n+1:ℕ):O)) ∧
        nuVal rows α (α*((n+1:ℕ):O))≤v*(3*((n+1:ℕ):O)) := by
    induction n with
    | zero =>
      simp only [Nat.reduceAdd,Nat.cast_one,mul_one,E]
      exact ⟨le_rfl,by nth_rw 1 [←mul_one v]; exact mul_le_mul_right (le_trans one_le_two (by norm_num : (2:O)≤3)) _⟩
    | succ n ih =>
      have S := nuVal_add_succ hR a1 aa ai nt ((nat_lt (n+1)).le.trans top)
      rw [addα n] at S
      change nuVal rows α (α*((n+1+1:ℕ):O))=m+nuVal rows α (α*((n+1:ℕ):O)) at S
      rw [S]
      have F : ((n+1+1:ℕ):O)=1+((n+1:ℕ):O) := by
        exact_mod_cast (Nat.add_comm (n+1) 1)
      simp only [F,mul_add,mul_one]
      exact ⟨add_le_add mlo ih.1,add_le_add mhi ih.2⟩
  have L : Order.IsSuccLimit (α*ω) := by
    rw [show α*ω=(ω:O)^(α+1) by rw [Ordinal.opow_add_one,ep]]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (zero_le.trans_lt (lt_add_one α)).ne'
  rw [nuVal_isLimit_eq_iSup hR a1 aa ai L top]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    obtain ⟨n,nx⟩ := mul_omega_cofinal α ap x.val x.2
    have nx' := nx.trans_le (mul_le_mul_right (show (n:O)≤((n+1:ℕ):O) by exact_mod_cast Nat.le_succ n) α)
    have le := (nuVal_le_nuVal_iff hR a1 aa ai (x.2.le.trans top) ((nat_lt (n+1)).le.trans top)).2 nx'.le
    have Z : 3*((n+1:ℕ):O)<ω := by
      have z := Ordinal.natCast_lt_omega0 (3*(n+1))
      simpa only [Ordinal.natCast_mul,Nat.cast_ofNat] using z
    exact (le.trans (bounds n).2).trans (mul_le_mul_right Z.le v)
  · apply le_of_forall_lt
    intro x xv
    obtain ⟨n,N⟩ := mul_omega_cofinal v vp x xv
    have nx := N.trans_le (mul_le_mul_right (show (n:O)≤((n+1:ℕ):O) by exact_mod_cast Nat.le_succ n) v)
    let j : Set.Iio (α*ω) := ⟨α*((n+1:ℕ):O),nat_lt (n+1)⟩
    exact (nx.trans_le (bounds n).1).trans_le (Ordinal.le_iSup (fun z : Set.Iio (α*ω)=>nuVal rows α z.val) j)

theorem native_G0_at_self_exceeding_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : α<muVal rows α) :
    let v := (kappaVal rows α*α)*ω
    let w := v+kappaVal rows α*α
    let d := v+kappaVal rows α*(α+1)
    v<w ∧ w<d ∧ rows 2 v w ∧ rows 1 w d ∧ rows 2 v d := by
  let q := α*ω
  let k := kappaVal rows α
  let v := (k*α)*ω
  let w := v+k*α
  let d := v+k*(α+1)
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have qle := mu_self_exceeds_to_mul_omega hR aa ep nt
  have VE : nuVal rows α q=v := nuVal_at_self_exceeding_mul_omega hR aa ep nt
  have Q : (ω:O)^(α+1)=q := by rw [Ordinal.opow_add_one,ep]
  have atPower := powerCap_at_base hR aa ep nt
  have wid : nuWidth rows α ((ω:O)^α)=k*(α+1) := by
    have eq : powerWidthIdx rows α α=α+1 := mul_left_cancel₀ ap.ne' atPower
    rw [←powerWidthIdx_mul hR aa ep (ep.trans_lt nt),eq]
  have vd := (nuVal_mem_nuSet hR a1 aa ai qle).2.1
  rw [VE] at vd
  have vw : v<w := lt_add_of_pos_right _ (mul_pos kp ap)
  have wd : w<d := (add_lt_add_iff_left v).2 ((mul_lt_mul_iff_right₀ kp).2 (lt_add_one α))
  have Dbar : d∈blockJBar rows α q := by
    unfold blockJBar
    split_ifs with non
    · have non' : (ω:O)^(α+1)<muVal rows α := Q.trans_lt non
      have widlt := nu_width_strict_power_nonterminal hR aa ep (lt_add_one α) non'
      rw [wid,Q] at widlt
      have z := ((add_lt_add_iff_left v).2 widlt).trans_eq (VE ▸ nuWidth_endpoint hR aa ep non)
      exact ⟨VE.symm ▸ le_self_add,z⟩
    · have term : (ω:O)^(α+1)=muVal rows α := Q.trans (qle.antisymm (not_lt.1 non))
      have width := nu_width_strict_power_terminal hR aa ep (lt_add_one α) term
      rw [wid,Q,VE] at width
      have vL := (nuVal_mem_nuSet hR a1 aa ai qle).1.2
      rw [VE] at vL
      have edge := ((add_lt_add_iff_left v).2 width).trans_eq
        (Ordinal.add_sub_cancel_of_le (vL.trans (lt_add_one _).le))
      exact ⟨VE.symm ▸ le_self_add,Order.le_of_lt_succ edge⟩
  have Wbar := bar_down Dbar (VE.symm ▸ vw.le) wd.le
  have Rw := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai qle).2 ⟨Wbar,dvd_add vd (dvd_mul_right _ _)⟩
  have Rd := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai qle).2 ⟨Dbar,dvd_add vd (dvd_mul_right _ _)⟩
  have Lw : liftChart rows α (nuVal rows α q) (α*α)=w := by
    rw [VE,←add_zero (α*α),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have Ld : liftChart rows α (nuVal rows α q) (α*(α+1))=d := by
    rw [VE,←add_zero (α*(α+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have dC := bar_inside_core hR aa ep qle Dbar
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow ap
  have ⟨_,R,_⟩ := relative_first_crossing_cell lim
  rw [ep] at R
  have RB : liftChart rows α (nuVal rows α q) (α*(α+1))∈blockJBar rows α q := Ld.symm ▸ Dbar
  have e := (chart_order_reduction_bar hR aa ep qle (mul_pos ap ap) RB (Ld.trans_lt dC)).1
  have S : rel1 α (α*α) (α*(α+1)) := by rw [mul_add_one]; exact R.1
  have RR := e.1 S
  rw [Lw,Ld] at RR
  rw [VE] at Rw Rd
  exact ⟨vw,wd,Rw,RR,Rd⟩

theorem first_self_exceeding_G0_diagram {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : α<muVal rows α)
    (early : ∀ β<α, (ω:O)^β=β → muVal rows β≤β) :
    let v := α*α*ω
    let w := α*α*(ω+1)
    let d := w+α
    v<w ∧ w<d ∧ rows 2 v w ∧ rows 1 w d ∧ rows 2 v d := by
  have K := first_self_exceeding_kappa_fixed hR aa ep early
  have R := native_G0_at_self_exceeding_base hR aa ep nt
  simp only [K,mul_add_one,add_assoc] at R ⊢
  simpa only [←mul_add,←mul_assoc,mul_add_one,add_assoc] using R

theorem gamma0_le_of_first_self_exceeding {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : α<muVal rows α)
    (early : ∀ β<α, (ω:O)^β=β → muVal rows β≤β) :
    (Γ₀ : O)≤α := by
  obtain ⟨ab,bd,r,s,t⟩ := first_self_exceeding_G0_diagram hR aa ep nt early
  have lo := RnSharpGammaZero.g0_sharp_top_gamma0_sq hR ab bd r s t
  by_contra! ag
  have epG := RnGammaZero.omega0_opow_gamma0
  have mG : IsPrincipal (·*·) (Γ₀:O) := by
    have E : (ω:O)^((ω:O)^Γ₀)=Γ₀ := (congrArg (fun x : O=>ω^x) epG).trans epG
    exact E ▸ Ordinal.isPrincipal_mul_omega0_opow_opow Γ₀
  have aG : IsPrincipal (·+·) (Γ₀:O) := epG ▸ Ordinal.isPrincipal_add_omega0_opow Γ₀
  have ow := HeightThetaGammaZero.omega0_lt_gamma0_local
  have high := aG (mG (mG ag ag) (aG ow (one_lt_omega0.trans ow))) ag
  have low : (Γ₀:O)≤(Γ₀:O)^((2:O))*(ω+1)+Γ₀ := by
    have g1 : (1:O)<Γ₀ := one_lt_omega0.trans ow
    have sq : Γ₀≤(Γ₀:O)^((2:O)) := by
      rw [←one_add_one_eq_two,Ordinal.opow_add_one,Ordinal.opow_one]
      calc Γ₀ = (Γ₀:O)*1 := (mul_one _).symm
           _ ≤ _ := mul_le_mul_right g1.le _
    exact sq.trans (by rw [mul_add_one]; exact le_add_self.trans le_self_add)
  exact high.not_ge (low.trans lo)

end LogicUnity.CrossRepo.DotWilkenHeight
