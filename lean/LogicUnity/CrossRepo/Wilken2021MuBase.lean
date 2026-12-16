import LogicUnity.CrossRepo.Wilken2021Cof
import LogicUnity.CrossRepo.Wilken2021Mu
import LogicUnity.CrossRepo.Wilken2021MuLambda

open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω A B G : ℕ → Ordinal.{0}} {x y : Ordinal.{0}} {n : ℕ}

private theorem btSub {s t : Ordinal.{0}} {j : ℕ} (L : Ladder A) (M : Ladder B) (h : BT A B n x y)
    (b : BT A B j s t) (l : s ≤ x) : ∃ k, BT A B k (x - s) (y - t) := by
  have H := BT.tsub L h
  obtain ⟨k,z,hz⟩ := BT.recon L M (x - s) (by
    intro e he
    have s := summand_add_right (a := s) he
    rw [Ordinal.add_sub_cancel_of_le l] at s
    apply BT.total_summand L M H.1 e s
    intro q hq
    obtain ⟨r,hr,u,_⟩ := ParMem.of_summand L s hq
    exact u.trans_lt (H.2 r hr))
  obtain ⟨_,t⟩ := BT.add_dom L M _ b hz
  rw [Ordinal.add_sub_cancel_of_le l] at t
  have eq := BT.unique L M h t
  rw [eq, Ordinal.add_sub_cancel]
  exact ⟨k,hz⟩

theorem BT.powerAll (L : Ladder A) (M : Ladder B) (a : ω ^ A 0 = A 0)
    (b : ω ^ B 0 = B 0) (h : BT A B n x y) (u : ω ^ x < A 1) :
    ∃ k, BT A B k (ω ^ x) (ω ^ y) := by
  rcases lt_trichotomy x (A 0) with l|l|l
  · have r := ((BT.facts L M h).2.2.1 0).mp l
    have e := (BT.facts L M h).2.2.2.1 l
    subst y
    exact ⟨0,.par (((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_eq a)
      (((opow_lt_opow_iff_right one_lt_omega0).mpr r).trans_eq b)⟩
  · have e := (BT.eq_iff L M h (BT.Omega0 L M)).mp l
    rw [l,e,a,b]
    exact ⟨_,BT.Omega0 L M⟩
  have low := a.symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr l)
  rcases (right_le_opow x one_lt_omega0).eq_or_lt with e|e
  · have t := BT.log_comm L M a b h (principal_of_eps e.symm) (e ▸ u)
    obtain ⟨k,t⟩ := t
    have f : log ω x = x := by simpa only [e.symm] using log_opow one_lt_omega0 x
    rw [f] at t
    have g := BT.unique L M t h
    obtain ⟨z,hz⟩ := principal_eq_opow ((BT.facts L M h).2.2.2.2.2.mp (principal_of_eps e.symm))
      (ne_of_gt ((BT.lt_iff L M (BT.zero L M) h).mp ((L.pos 0).trans l)))
    have ez : log ω y = z := hz ▸ log_opow one_lt_omega0 z
    rw [← ez, g] at hz
    rw [← e,hz]
    exact ⟨_,h⟩
  exact (lemma_2_51_comm L M a b h e low u).1

private theorem factor {p t : Ordinal.{0}} (a : ω ^ t = t)
    (hp : IsPrincipal (· + ·) p) (l : t ≤ p) : p = t * ω ^ (log ω p - t) := by
  obtain ⟨e,rfl⟩ := principal_eq_opow hp (ne_of_gt (omega0_pos.trans_le ((omega0_le_of_opow_self a).trans l)))
  have w : t ≤ e := (opow_le_opow_iff_right one_lt_omega0).mp (a.trans_le l)
  rw [log_opow one_lt_omega0]
  exact (show ω ^ t * ω ^ (e - t) = ω ^ e by rw [← opow_add, Ordinal.add_sub_cancel_of_le w]) |>.symm.trans (by rw [a])

private theorem divSmall {p t : Ordinal.{0}} (x : Ordinal.{0}) (ht : IsPrincipal (· + ·) t)
    (l : p < t) : (x + p) / t = x / t := by
  have h := l.trans_le le_rfl
  have nz := (bot_le.trans_lt h).ne'
  calc
    _ = (t * (x / t) + (x % t + p)) / t := by rw [← add_assoc, div_add_mod]
    _ = _ := by rw [mul_add_div _ nz, div_eq_zero_of_lt (ht (mod_lt x nz) l), add_zero]

private theorem divBig {p t : Ordinal.{0}} (x : Ordinal.{0}) (a : ω ^ t = t)
    (hp : IsPrincipal (· + ·) p) (l : t ≤ p) : (x + p) / t = x / t + p / t := by
  have nz := (omega0_pos.trans_le (omega0_le_of_opow_self a)).ne'
  calc
    _ = (t * (x / t) + (x % t + p)) / t := by rw [← add_assoc, div_add_mod]
    _ = _ := by rw [hp.add_eq_right ((mod_lt x nz).trans_le l), mul_add_div _ nz]

private theorem btDivP {r t : Ordinal.{0}} {j : ℕ} (L : Ladder A) (M : Ladder B) (a : ω ^ A 0 = A 0)
    (b : ω ^ B 0 = B 0) (c : BT A B j r t) (ar : ω ^ r = r) (bt : ω ^ t = t)
    (h : BT A B n x y) (u : x < A 1)
    (p : IsPrincipal (· + ·) x) (l : r ≤ x) : ∃ k, BT A B k (x / r) (y / t) := by
  have hr := omega0_pos.trans_le (omega0_le_of_opow_self ar)
  have ht := omega0_pos.trans_le (omega0_le_of_opow_self bt)
  have f := factor ar p l
  have g := factor bt ((BT.facts L M h).2.2.2.2.2.mp p) ((BT.le_iff L M c h).mp l)
  obtain ⟨_,s⟩ := BT.log_comm L M a b h p u
  have w : r ≤ log ω x := (opow_le_opow_iff_right one_lt_omega0).mp (by
    rw [ar]; obtain ⟨e,rfl⟩ := principal_eq_opow p (hr.trans_le l).ne'
    rw [log_opow one_lt_omega0]; exact l)
  obtain ⟨_,s'⟩ := btSub L M s c w
  have v := (opow_le_opow_right omega0_pos (Ordinal.sub_le_self (log ω x) r)).trans
    (opow_log_le_self ω (hr.trans_le l).ne')
  obtain ⟨k,z⟩ := BT.powerAll L M a b s' (v.trans_lt u)
  rw [f,g,mul_div_cancel _ hr.ne',mul_div_cancel _ ht.ne']
  exact ⟨k,z⟩

theorem BT.divEps {r t : Ordinal.{0}} {j : ℕ} (L : Ladder A) (M : Ladder B) (a : ω ^ A 0 = A 0)
    (b : ω ^ B 0 = B 0) (c : BT A B j r t) (ar : ω ^ r = r) (bt : ω ^ t = t) (lo : A 0 ≤ r)
    (h : BT A B n x y) (u : x < A 1) : ∃ k, BT A B k (x / r) (y / t) := by
  have small : ∀ {i x y}, BT A B i x y → x < r → ∃ k, BT A B k (x / r) (y / t) := by
    intro i x y s l
    rw [div_eq_zero_of_lt l,div_eq_zero_of_lt ((BT.lt_iff L M s c).mp l)]
    exact ⟨_,BT.zero L M⟩
  induction h with
  | par l s => exact small (.par l s) (l.trans_le lo)
  | @theta i k z w d s _ =>
    rcases lt_or_ge (thetaLim A k z) r with l|l
    · exact small (.theta d s) l
    exact btDivP L M a b c ar bt (.theta d s) u (thetaLim_principal L _ _) l
  | @add _ _ z p z' p' w hp hn hd hz h s e ih ip =>
    obtain ⟨_,j⟩ := ih (le_self_add.trans_lt u)
    rcases lt_or_ge p r with l|l
    · rw [divSmall z (principal_of_eps ar) l,divSmall z' (principal_of_eps bt) ((BT.lt_iff L M s c).mp l)]
      exact ⟨_,j⟩
    rw [divBig z ar hp l, divBig z' bt ((BT.facts L M s).2.2.2.2.2.mp hp) ((BT.le_iff L M c s).mp l)]
    obtain ⟨_,q⟩ := ip (le_add_self.trans_lt u)
    exact BT.add_dom L M _ j q

theorem BT.divBase (L : Ladder A) (M : Ladder B) (a : ω ^ A 0 = A 0)
    (b : ω ^ B 0 = B 0) (h : BT A B n x y) (u : x < A 1) :
    ∃ k, BT A B k (x / A 0) (y / B 0) :=
  BT.divEps L M a b (BT.Omega0 L M) a b le_rfl h u

private theorem limFull {p : Ordinal.{0}} (hp : IsPrincipal (· + ·) p)
    (l : ω ≤ p) (d : p ∣ x) : limPart x = x := by
  have w : ω ∣ p := by
    obtain ⟨e,rfl⟩ := principal_eq_opow hp (omega0_pos.trans_le l).ne'
    have v : 1 ≤ e := (opow_le_opow_iff_right one_lt_omega0).mp (by simpa using l)
    exact ⟨ω ^ (e - 1), by simpa only [opow_add,opow_one] using congrArg (fun r : Ordinal.{0} => ω ^ r) (Ordinal.add_sub_cancel_of_le v).symm⟩
  obtain ⟨r,rfl⟩ := w.trans d
  unfold limPart
  rw [mul_div_cancel _ omega0_pos.ne']

private theorem btLim (L : Ladder A) (M : Ladder B) (a : ω ^ A 0 = A 0)
    (b : ω ^ B 0 = B 0) (h : BT A B n x y) : ∃ k, BT A B k (limPart x) (limPart y) := by
  have oa := omega0_le_of_opow_self a
  have ob := omega0_le_of_opow_self b
  induction h with
  | par l r => exact ⟨_,.par ((mul_div_le _ _).trans_lt l) ((mul_div_le _ _).trans_lt r)⟩
  | @theta i k z z' d t _ =>
    have l := oa.trans ((L.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_thetaLim L k z))
    have r := ob.trans ((M.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_thetaLim M k z'))
    rw [limFull (thetaLim_principal L _ _) l (dvd_refl _),limFull (thetaLim_principal M _ _) r (dvd_refl _)]
    exact ⟨_,.theta d t⟩
  | @add i j z p z' p' w hp hn hd hz t s e ih _ =>
    rcases lt_or_ge p ω with l|l
    · have r := (BT.facts L M s).2.2.2.1 (l.trans_le oa)
      unfold limPart
      rw [divSmall z isPrincipal_add_omega0 l,divSmall z' isPrincipal_add_omega0 (r.trans_lt l)]
      exact ih
    have r : ω ≤ p' := by
      by_contra! v
      have eq := BT.unique M L (BT.flip L M s) (.par (v.trans_le ob) (v.trans_le oa))
      exact l.not_gt (eq.trans_lt v)
    rw [limFull hp l (dvd_add hd (dvd_refl _)),limFull ((BT.facts L M s).2.2.2.2.2.mp hp) r (dvd_add e (dvd_refl _))]
    exact ⟨_,.add w hp hn hd hz t s e⟩

private noncomputable def liftMu (A : ℕ → Ordinal.{0}) (x : Ordinal.{0}) :=
  ω ^ (x / A 0 + (chi A (limPart (x / A 0)) : Ordinal.{0}))

private theorem btLift (L : Ladder A) (M : Ladder B) (a : ω ^ A 0 = A 0)
    (b : ω ^ B 0 = B 0) (h : BT A B n x y) (u : x < A 1) (v : liftMu A x < A 1) :
    ∃ k, BT A B k (liftMu A x) (liftMu B y) := by
  obtain ⟨_,t⟩ := BT.divBase L M a b h u
  obtain ⟨_,r⟩ := btLim L M a b t
  unfold liftMu
  rw [BT.chi_eq L M a b r]
  have q := natCast_lt_omega0.{0} (chi A (limPart (x / A 0)))
  obtain ⟨_,j⟩ := BT.add_dom L M _ t (.par (q.trans_le (omega0_le_of_opow_self a)) (q.trans_le (omega0_le_of_opow_self b)))
  exact BT.powerAll L M a b j v

private theorem liftMono (L : Ladder A) (h : x ≤ y) : liftMu A x ≤ liftMu A y := by
  have d := (Ordinal.mul_le_iff_le_div (L.pos 0).ne').mp ((mul_div_le x (A 0)).trans h)
  unfold liftMu
  apply opow_le_opow_right omega0_pos
  rcases d.eq_or_lt with e|e
  · rw [e]
  have w := Order.succ_le_of_lt e
  rw [Order.succ_eq_add_one] at w
  exact (add_le_add_right (show (chi A (limPart (x / A 0)) : Ordinal.{0}) ≤ 1 by
    exact_mod_cast chi_le_one _) _).trans (w.trans le_self_add)

private theorem small (L : Ladder Ω) (t : IsTheta0 Ω x) : x < oneInf Ω :=
  (TLim_zero_iff_lt_oneInf L t.2.2.2).mp t.1

private theorem lambdaSmall (L : Ladder Ω) (M : Ladder A) (e : A 0 = x)
    (t : IsTheta0 Ω x) (d : argD Ω x ≠ 0) : lambdaOp Ω A x < A 1 := by
  rw [lambdaOp_of_eps d]
  exact M.principal 1 (iotaT_argD_bounds L M e t (eps_of_argD_ne_zero L t d).2 d).2
    (((zetaDeg_le_argE x).trans_lt (argE_lt_self L t)).trans (e ▸ M.lt_succ 0))

private theorem liftEq (L : Ladder Ω) (M : Ladder A) (e : A 0 = x)
    (t : IsTheta0 Ω x) (d : argD Ω x ≠ 0) : muOp Ω A x = liftMu A (lambdaOp Ω A x) := by
  unfold liftMu
  rw [e,muOp_from_lambda L M e t d]

private theorem iotaWitness (L : Ladder Ω) (M : Ladder A) (e : A 0 = x)
    (t : IsTheta0 Ω x) : ∃ k, IT Ω A k (argD Ω x) (iotaT Ω A (argD Ω x)) := by
  subst x
  obtain ⟨k,_,i⟩ := IT.total L M (small L t) t.2.2.1 (argD_mem_TRestr L t)
  rw [iotaT_eq L M (small L t) i]
  exact ⟨k,i⟩

private theorem lambdaMem (L : Ladder Ω) (M : Ladder A) (e : A 0 = x)
    (t : IsTheta0 Ω x) (d : argD Ω x ≠ 0) : TLim A 0 (lambdaOp Ω A x) := by
  subst x
  obtain ⟨_,i⟩ := iotaWitness L M rfl t
  have z := (zetaDeg_le_argE (Ω := Ω) (A 0)).trans_lt (argE_lt_self L t)
  obtain ⟨_,s⟩ := IT.add_dom L M (small L t) _ i (.par z)
  rw [lambdaOp_of_eps d]
  exact (IT.facts L M (small L t) s).2.1

theorem lemma_3_10 (L : Ladder Ω) (M : Ladder A) (e : A 0 = x) (N : Ladder G) (f : G 0 = y)
    (t : IsTheta0 Ω x) (d : argD Ω x ≠ 0) (g : IsTheta0 Ω y) (c : argD Ω y ≠ 0)
    (lo : bar Ω x < y) (hi : y < x) :
    baseT G A (muOp Ω G y) ≤ muOp Ω A x := by
  subst x y
  obtain ⟨_,z,s⟩ := BT.surj M N hi.le (lambdaMem L N rfl g c)
  have h := BT.flip M N s
  have w := bar_lambda_eps_lt L M rfl N rfl t lo hi g.2.1
  rw [baseT_eq N M h] at w
  have v := (lemma_3_7_bounds L N rfl g c).2.trans (oneInf_lt N)
  rw [liftEq L N rfl g c] at v
  obtain ⟨_,b⟩ := btLift N M (eps_of_argD_ne_zero L g c).1 (eps_of_argD_ne_zero L t d).1 h
    (lambdaSmall L N rfl g c) v
  rw [liftEq L N rfl g c,liftEq L M rfl t d,baseT_eq N M b]
  exact liftMono M w.le

theorem muOp_raise_mem (L : Ladder Ω) (M : Ladder A) (e : A 0 = x) (N : Ladder G) (f : G 0 = y)
    (g : IsTheta0 Ω y) (c : argD Ω y ≠ 0) (hi : y ≤ x) :
    ∃ k, BT G A k (muOp Ω G y) (baseT G A (muOp Ω G y)) := by
  subst x y
  have l := (lemma_3_7_bounds L N rfl g c).2
  obtain ⟨_,_,s⟩ := BT.surj M N hi ((TLim_zero_iff_lt_oneInf N (l.trans (oneInf_lt N))).mpr l)
  have h := BT.flip M N s
  rw [baseT_eq N M h]
  exact ⟨_,h⟩

#print axioms BT.powerAll
#print axioms BT.divEps
#print axioms BT.divBase
#print axioms lemma_3_10
#print axioms muOp_raise_mem
end LogicUnity.CrossRepo.Wilken2021
