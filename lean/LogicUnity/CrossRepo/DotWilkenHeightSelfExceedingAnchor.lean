import LogicUnity.CrossRepo.DotWilkenHeightAtBase

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one tower answer_add_closed)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnCarlsonRecurrence (exists_add_opow_last nat_lt_canonicalAnswer_two)

private theorem epsilon_closures {α : O} (ep : (ω:O)^α=α) :
    IsPrincipal (·+·) α ∧ IsPrincipal (·*·) α := by
  refine ⟨ep ▸ Ordinal.isPrincipal_add_omega0_opow α,?_⟩
  have E : (ω:O)^((ω:O)^α)=α := (congrArg (fun x : O => ω^x) ep).trans ep
  exact E ▸ Ordinal.isPrincipal_mul_omega0_opow_opow α

theorem nuWidth_below_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (xα : ξ<α)
    (nt : ξ<muVal rows α) : nuWidth rows α ξ≤kappaVal rows α*(ξ+1) := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  rcases eq_zero_or_pos ξ with rfl|xp
  · rw [nuWidth,nuVal_succ_eq_lh2_add_kappa hR a1 aa ai nt,
      lh2_nuVal_zero hR a1 aa ai,nuVal_zero hR a1 aa ai,Ordinal.add_sub_cancel,zero_add,mul_one]
  · obtain ⟨ζ,γ,E,Py⟩ := exists_add_opow_last ξ xp
    have pt := Py.trans_lt nt
    have gy := (Ordinal.right_le_opow γ Ordinal.one_lt_omega0).trans Py
    have D := powerCap_below_base hR aa ep (gy.trans_lt xα) pt
    have I : powerWidthIdx rows α γ=γ+1 := mul_left_cancel₀ p.ne' D
    have N : ζ+(ω:O)^γ<muVal rows α := E ▸ nt
    rw [E,nuWidth_shift hR aa ep (Ordinal.opow_pos _ Ordinal.omega0_pos) N,
      ←powerWidthIdx_mul hR aa ep pt,I,←E]
    exact mul_le_mul_right (Order.succ_mono gy) _

theorem nuVal_at_base_of_mu_ge_base {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (h : α≤muVal rows α) :
    nuVal rows α α=kappaVal rows α*α := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow p
  have ⟨pa,pm⟩ := epsilon_closures ep
  let k := kappaVal rows α
  have bnd (s : O) (sa:s<α) : ∀ ξ≤s, nuVal rows α ξ≤k+(k*(s+1))*ξ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero => intro _; simp [k,nuVal_zero hR a1 aa ai]
    | add_one j ih =>
      intro js
      have jα := ((lt_add_one j).trans_le js).trans sa
      have jμ := jα.trans_le h
      rw [←nuWidth_endpoint hR aa ep jμ,mul_add_one,←add_assoc]
      exact add_le_add (ih ((lt_add_one j).le.trans js))
        ((nuWidth_below_base hR aa ep jα jμ).trans
          (mul_le_mul_right (Order.succ_mono ((lt_add_one j).le.trans js)) k))
    | limit j jl ih =>
      intro js
      rw [nuVal_isLimit_eq_iSup hR a1 aa ai jl ((js.trans sa.le).trans h)]
      exact Ordinal.iSup_le fun g => (ih _ g.2 (g.2.le.trans js)).trans
        ((add_le_add_iff_left _).2 (mul_le_mul_right g.2.le _))
  have lower : ∀ x≤α, k*x≤nuVal rows α x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro xa
      by_contra! bad
      obtain ⟨y,Y⟩ := (nuVal_mem_nuSet hR a1 aa ai (xa.trans h)).2.1
      have yx := (mul_lt_mul_iff_right₀ kp).1 (Y.symm.trans_lt bad)
      have L := ih y yx (yx.le.trans xa)
      have S := (nuVal_lt_nuVal_iff hR a1 aa ai (yx.le.trans (xa.trans h)) (xa.trans h)).2 yx
      exact (L.trans_lt S).ne Y.symm
  apply le_antisymm _ (lower α le_rfl)
  rw [nuVal_isLimit_eq_iSup hR a1 aa ai lim h]
  apply Ordinal.iSup_le
  intro g
  have C : 1+(g.1+1)*g.1<α := pa a1 (pm (lim.add_one_lt g.2) g.2)
  have E : k+(k*(g.1+1))*g.1=k*(1+(g.1+1)*g.1) := by
    conv_rhs => rw [mul_add,mul_one,←mul_assoc]
  exact ((bnd g.1 g.2 g.1 le_rfl).trans_eq E).trans
    (mul_le_mul_right C.le k)

theorem first_self_exceeding_kappa_fixed {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α)
    (early : ∀ β<α, (ω:O)^β=β → muVal rows β≤β) :
    kappaVal rows α=α := by
  have a1 := (admissible_epsilon ep).1
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_lt_one.trans a1)
  have ⟨pa,pm⟩ := epsilon_closures ep
  have Pow {x : O} (xt:x<α) : (ω:O)^x<α :=
    ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 xt).trans_eq ep
  apply (RnAnswerCoreReduction.kappaVal_eq_self_iff hR lim aa).2
  intro s sa
  let M := s*s
  have Ma : M<α := pm sa sa
  have B (β : O) (bs:β≤s) (eb:(ω:O)^β=β) (η : O) (H:(ω:O)^η=muVal rows β) :
      terminalCap rows β η<M :=
    (terminal_cap_lt_base_square hR (bs.trans_lt (sa.trans aa)) eb (early β (bs.trans_lt sa) eb) H).trans_le
      (mul_le_mul' bs bs)
  have E := initial_terminal_caps_envelope hR (sa.trans aa) B s le_rfl
  have C : (ω:O)^(M+1)+s+1<α := pa (pa (Pow (pa Ma a1)) sa) a1
  exact E.trans (Pow (Pow C))

theorem first_self_exceeding_explicit_diagram {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : α<muVal rows α)
    (early : ∀ β<α, (ω:O)^β=β → muVal rows β≤β) :
    let a := α*α
    rows 2 a (a+a) ∧ rows 1 (a+a) (a+a+α) ∧ ¬rows 2 (a+a) (a+a+α) := by
  have ka := first_self_exceeding_kappa_fixed hR aa ep early
  have na := nuVal_at_base_of_mu_ge_base hR aa ep nt.le
  rw [ka] at na
  obtain ⟨_,_,r,s,t⟩ := first_self_exceeding_native_diagram hR aa ep nt
  have N := powerCap_image hR aa ep (ep.trans_lt nt)
  rw [powerCap_at_base hR aa ep nt,ep,
    ←add_zero (α*(α+1)),lift_mul_add (zero_lt_one.trans (admissible_epsilon ep).1),kappaVal_zero hR,
    add_zero,ka,na,mul_add_one,←add_assoc] at N
  rw [ka,na] at r s t
  rw [←N] at s t
  exact ⟨r,s,t⟩

#print axioms nuVal_at_base_of_mu_ge_base
#print axioms first_self_exceeding_kappa_fixed
#print axioms first_self_exceeding_explicit_diagram
end LogicUnity.CrossRepo.DotWilkenHeight
