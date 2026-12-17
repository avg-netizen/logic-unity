import LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture

namespace LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W22Witness (theta0_data low_theta_eq_opow)
open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture
noncomputable section

private abbrev O := Ordinal.{0}
private abbrev L := stdLadder
private abbrev F : O := veblen 2 0

private theorem fFix : (ε_ F)=F := veblen_veblen_of_lt (o₁ := 1) (o₂ := 2) (by norm_num) 0
private theorem fEps : IsEps F := by
  change ω^F=F
  conv_lhs => rw [← fFix]
  rw [omega0_opow_epsilon,fFix]

private theorem eps_index {x : O} (h : IsEps x) : ∃ i, x=ε_ i := by
  have m : x ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    rw [Order.lt_one_iff.mp hb,veblen_zero_apply]
    exact h
  obtain ⟨i,e⟩ := m
  exact ⟨i,e.symm⟩

private theorem least_fix {x : O} (e : IsEps x) (h : ε_ x=x) : F≤ x := by
  have m : x ∈ Set.range (veblen 2) := by
    rw [mem_range_veblen (by norm_num : (2:O)≠0)]
    intro b b2
    have b1 : b≤1 := by
      apply Order.lt_add_one_iff.1
      simpa [show (1:O)+1=2 by norm_num] using b2
    rcases b1.eq_or_lt with rfl|lt
    · exact h
    · rw [Order.lt_one_iff.mp lt,veblen_zero_apply]
      exact e
  obtain ⟨i,rfl⟩ := m
  exact (veblen_right_strictMono 2).monotone zero_le

private theorem omega1_t : TLim stdΩ 1 (stdΩ 1) := by
  rw [← thetaLim_zero L 1]
  exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))

private theorem band_dom {a : O} (h : a<stdΩ 1) :
    stdΩ 1+a< thetaLimSup stdΩ 1 :=
  dom_add L omega1_t h (L.principal 2 (L.lt_succ 1) (h.trans (L.lt_succ 1)))

private theorem band_E {a : O} (h : a<stdΩ 1) : IsEps (thetaLim stdΩ 0 (stdΩ 1+a)) :=
  ((thetaLim_epsilon_iff L (band_dom h)).2 le_self_add).1

private theorem Dlow : D<stdΩ 1 := thetaLim_lt L bigArg_dom

private theorem band_arg_lt {a : O} (h : a<D) : a<thetaLim stdΩ 0 (stdΩ 1+a) := by
  have ha : a<stdΩ 1 := h.trans Dlow
  have T1 : TLim stdΩ 0 (stdΩ 1) := by
    rw [← thetaLim_zero L 1]
    exact .high (by decide) (L.pos 3) (.lowΩ (L.pos 0))
  have T2 : TLim stdΩ 0 a := (TLim_zero_iff_lt_oneInf L ha).2
    (h.trans (infOp_one ▸ D_inside))
  have T := (theta0_data L (band_dom ha) (.add T1 T2)).1
  have ht := argE_lt_self L T
  unfold argE at ht
  rw [arg0_thetaLim L (band_dom ha),(lvl_split0 L (dvd_refl _) ha).2] at ht
  exact ht

private theorem band_star {a : O} (h : a<stdΩ 1) : starLim stdΩ 0 (stdΩ 1+a) ≤ a := by
  have g := starLim_add_low L omega1_t h
  rw [starLim_Omega1 L,zero_max] at g
  exact g

private theorem band_mono {a b : O} (o : a<b) (h : b<D) :
    thetaLim stdΩ 0 (stdΩ 1+a)<thetaLim stdΩ 0 (stdΩ 1+b) :=
  thetaLim_lt_of_lt L (band_dom (o.trans (h.trans Dlow))) (band_dom (h.trans Dlow))
    ((add_lt_add_iff_left _).2 o)
    ((band_star (o.trans (h.trans Dlow))).trans_lt (o.trans (band_arg_lt h)))

private theorem band_lower (a : O) (h : a<D) : ε_ a≤thetaLim stdΩ 0 (stdΩ 1+a) := by
  revert h
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    intro ha
    obtain ⟨i,eq⟩ := eps_index (band_E (ha.trans Dlow))
    rw [eq]
    apply (veblen_le_veblen_iff_right).2
    by_contra! o
    exact ((ih i o (o.trans ha)).trans_lt (band_mono o ha)).not_ge eq.le

theorem band_below_D {a : O} (h : a< D) : thetaLim stdΩ 0 (stdΩ 1+a)< D := by
  have aa : a<stdΩ 1 := h.trans Dlow
  exact thetaLim_lt_of_lt L (band_dom aa) bigArg_dom ((add_lt_add_iff_left _).2 aa)
    ((band_star aa).trans_lt h)

theorem D_epsilon_fixed : ε_ D=D := by
  refine le_antisymm ?_ ((isNormal_veblen 1).strictMono.le_apply)
  by_contra! h
  obtain ⟨a,ha,hh⟩ := ((isNormal_veblen 1).lt_iff_exists_lt (isSuccLimit_of_eps D_eps)).1 h
  exact hh.not_ge ((band_lower a ha).trans (band_below_D ha).le)

theorem F_le_D : F≤ D := least_fix D_eps D_epsilon_fixed

private theorem F_low : F<stdΩ 1 := F_le_D.trans_lt Dlow

private theorem index_lt_epsilon {a : O} (ha : a< F) : a<ε_ a := by
  have le : a≤ε_ a := (isNormal_veblen 1).strictMono.le_apply
  rcases le.eq_or_lt with e|e
  · exact (ha.not_ge (least_fix (e.symm ▸ omega0_opow_epsilon a) e.symm)).elim
  · exact e

private theorem band_exact_below_F (a : O) (ha : a< F) :
    thetaLim stdΩ 0 (stdΩ 1+a)=ε_ a := by
  revert ha
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    intro ha
    let e : O := ε_ a
    have eF : e< F := ((veblen_right_strictMono 1) ha).trans_eq fFix
    have estdΩ := eF.trans F_low
    have alo := ha.trans F_low
    have aE := index_lt_epsilon ha
    have e1 := one_lt_of_eps (omega0_opow_epsilon a)
    have eE := omega0_opow_epsilon a
    obtain ⟨n,hn,hd⟩ := lt_thetaLimSup_iff.1 (band_dom alo)
    have eq : ∀ ξ≤stdΩ 1+a, thetaLim stdΩ 0 ξ=theta stdΩ n 0 ξ := by
      intro ξ hξ
      exact thetaLim_eq L hn (hξ.trans_lt hd)
    have h0 : stdΩ 0=1 := rfl
    have cand : Candidate stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1+a) e := by
      refine ⟨estdΩ,?_,?_⟩
      · intro x hx
        induction hx with
        | lowΩ h => exact fun _ => h.trans (h0 ▸ e1)
        | lowβ h => exact fun _ => h
        | add _ _ ih1 ih2 =>
          exact fun hxstdΩ => principal_of_eps eE (ih1 (le_self_add.trans_lt hxstdΩ))
            (ih2 (le_add_self.trans_lt hxstdΩ))
        | @high k ξ hk hkn _ _ _ =>
          exact fun h => (h.not_ge ((L.strictMono.monotone (by omega)).trans
            (Omega_le_theta hkn L))).elim
        | @self ξ hξ _ hs =>
          intro _
          rw [← eq ξ hξ.le]
          by_cases ξstdΩ : ξ<stdΩ 1
          · rw [low_theta_eq_opow L 0 ξ ξstdΩ]
            have hl : log ω (stdΩ 0)< e := (log_le_self _ _).trans_lt (h0 ▸ e1)
            have xe := hs ξstdΩ
            have ex : expoT (log ω (stdΩ 0)) ξ< e := by
              by_cases t : EpsTail (ω ^ log ω (stdΩ 0)) ξ
              · rw [expoT_of_tail t,← Order.succ_eq_add_one]
                exact (isSuccLimit_of_eps eE).succ_lt xe
              · rw [expoT_of_not_tail t]
                exact principal_of_eps eE hl xe
            exact ((opow_lt_opow_iff_right one_lt_omega0).2 ex).trans_eq eE
          · have rr := Ordinal.add_sub_cancel_of_le (le_of_not_gt ξstdΩ)
            have dd : ξ-stdΩ 1< a := by rw [← add_lt_add_iff_left (stdΩ 1),rr]; exact hξ
            rw [← rr,ih _ dd (dd.trans ha)]
            exact (veblen_right_strictMono 1) dd
      · have hz : Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1+a) e (theta stdΩ n 1 0) :=
          Hull.high (by decide) hn (L.pos 3) (Hull.lowΩ (L.pos 0))
        rw [theta_zero hn L] at hz
        exact Hull.add hz (Hull.lowβ aE)
    exact le_antisymm ((eq _ le_rfl).trans_le (theta_le_of_candidate (by omega) cand)) (band_lower a (ha.trans_le F_le_D))

private theorem residue_add {q d x y : O} (dq : d≤ q) (q0 : 0< q)
    (qP : IsPrincipal (· + ·) q) (dP : IsPrincipal (· + ·) d)
    (hx : x%q< d) (hy : y%q< d) : (x+y)%q< d := by
  by_cases b : y< q
  · have hy' : y< d := by simpa [mod_eq_of_lt b] using hy
    have hl : x%q+y< d := dP hx hy'
    rw [← div_add_mod x q,add_assoc,mul_add_mod_self,mod_eq_of_lt (hl.trans_le dq)]
    exact hl
  · have ny : y/q≠0 := by
      intro z
      have e := div_add_mod y q
      rw [z,mul_zero,zero_add] at e
      exact b (e ▸ mod_lt y q0.ne')
    have ng : x%q< q := mod_lt x q0.ne'
    have abs := principal_add_mul_absorb qP ng ny
    have eq : x+y=q*(x/q+y/q)+y%q := by
      conv_lhs => rw [← div_add_mod x q,← div_add_mod y q]
      rw [← add_assoc,add_assoc (q*(x/q)),abs,← mul_add]
    rw [eq,mul_add_mod_self,mod_eq_of_lt (mod_lt y q0.ne')]
    exact hy

theorem D_eq_phi20 : D=veblen 2 0 := by
  change D=F
  refine le_antisymm ?_ F_le_D
  obtain ⟨n,hn,hd⟩ := lt_thetaLimSup_iff.1 bigArg_dom
  have E : ∀ ξ≤ bigArg, thetaLim stdΩ 0 ξ=theta stdΩ n 0 ξ := fun ξ hξ =>
    thetaLim_eq L hn (hξ.trans_lt hd)
  have h0 : stdΩ 0=1 := rfl
  have fp : IsPrincipal (· + ·) F := principal_of_eps fEps
  have f1 : (1:O)< F := one_lt_of_eps fEps
  have fh : ∀ x, Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) bigArg F x → x % stdΩ 1< F := by
    intro x hx
    induction hx with
    | lowΩ h =>
      have e := h.trans (h0 ▸ f1)
      rwa [mod_eq_of_lt (e.trans F_low)]
    | lowβ h =>
      rwa [mod_eq_of_lt (h.trans F_low)]
    | add _ _ ih1 ih2 =>
      exact residue_add F_low.le (L.pos 1) (L.principal 1) fp ih1 ih2
    | @high k ξ hk hkn _ _ _ =>
      have le : stdΩ 1≤theta stdΩ n k ξ :=
        (L.strictMono.monotone (show 1≤k by omega)).trans (Omega_le_theta hkn L)
      have div : stdΩ 1 ∣ theta stdΩ n k ξ := principal_dvd_of_le
        (L.principal 1) (L.pos 1).ne' (theta_principal hkn L) ((L.pos 1).trans_le le).ne' le
      rw [mod_eq_zero_of_dvd div]
      exact zero_lt_one.trans f1
    | @self ξ hξ _ ih =>
      have val : thetaLim stdΩ 0 ξ< F := by
        by_cases ξstdΩ : ξ<stdΩ 1
        · rw [low_theta_eq_opow L 0 ξ ξstdΩ]
          have ll : log ω (stdΩ 0)< F := (log_le_self _ _).trans_lt (h0 ▸ f1)
          have xf : ξ< F := by rw [mod_eq_of_lt ξstdΩ] at ih; exact ih
          have ex : expoT (log ω (stdΩ 0)) ξ< F := by
            by_cases t : EpsTail (ω ^ log ω (stdΩ 0)) ξ
            · rw [expoT_of_tail t,← Order.succ_eq_add_one]
              exact (isSuccLimit_of_eps fEps).succ_lt xf
            · rw [expoT_of_not_tail t]
              exact fp ll xf
          exact ((opow_lt_opow_iff_right one_lt_omega0).2 ex).trans_eq fEps
        · have rr := Ordinal.add_sub_cancel_of_le (le_of_not_gt ξstdΩ)
          have u : ξ-stdΩ 1<stdΩ 1 := by rw [← add_lt_add_iff_left (stdΩ 1),rr]; exact hξ
          have e : ξ%stdΩ 1=ξ-stdΩ 1 := by
            conv_lhs => rw [← rr]
            exact (lvl_split0 L (dvd_refl _) u).2
          have lo : ξ-stdΩ 1< F := e ▸ ih
          rw [← rr,band_exact_below_F _ lo]
          exact ((veblen_right_strictMono 1) lo).trans_eq fFix
      rw [← E ξ hξ.le,mod_eq_of_lt (val.trans F_low)]
      exact val
  have cand : Candidate stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) bigArg F := by
    refine ⟨F_low,fun x h hx => ?_,?_⟩
    · have ff := fh x h; rwa [mod_eq_of_lt hx] at ff
    · have hz : Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) bigArg F (theta stdΩ n 1 0) :=
        Hull.high (by decide) hn (L.pos 3) (Hull.lowΩ (L.pos 0))
      rw [theta_zero hn L] at hz
      exact Hull.add hz hz
  exact (E _ le_rfl).trans_le (theta_le_of_candidate (by omega) cand)

theorem full_first_epsilon_band (a : O) (ha : a< veblen 2 0) :
    thetaLim stdΩ 0 (stdΩ 1+a)=ε_ a := band_exact_below_F a ha

theorem q2_source_principal_ts :
    tsExt (veblen 2 0*w2)=[veblen 2 0,w2] := by rw [← D_eq_phi20]; exact D_omega2_tsExt

theorem q2_exact_local_constants :
    muBase 1 (veblen 2 0)=w2 ∧
    lambdaOp stdΩ (baseΩ (veblen 2 0)) (veblen 2 0)=veblen 2 0+veblen 2 0 ∧
    chiExt (baseΩ (veblen 2 0)) w2=0 ∧
    rhoExt (baseΩ (veblen 2 0)) w2=veblen 2 0+veblen 2 0 := by
  rw [← D_eq_phi20]
  have ⟨c,r⟩ := chi_rho_at_mu
  rw [mu_D] at c r
  exact ⟨mu_D,lambda_D,c,r⟩

end
end LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand

open LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand
#print axioms band_below_D
#print axioms D_epsilon_fixed
#print axioms D_eq_phi20
#print axioms full_first_epsilon_band
#print axioms q2_source_principal_ts
#print axioms q2_exact_local_constants
