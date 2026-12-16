import LogicUnity.CrossRepo.Wilken2021ChiBase
import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import LogicUnity.CrossRepo.Wilken2021Trans

/-! Probing the low collapse interval and dividing an IT graph by the first cardinal. -/
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
variable {Ω A : ℕ → Ordinal.{0}} {x y : Ordinal.{0}} {n : ℕ}

theorem mu_eps_succ (L : Ladder Ω) (m : ℕ) : ω ^ Ω (m+1) = Ω (m+1) := by
  apply opow_eq_self_of_closed (L.isSuccLimit m)
  have h := isPrincipal_opow_ord (L.aleph0_lt m).le
  rw [L.card_ord] at h
  exact fun _ hx => h (omega0_lt_Omega_succ L) hx

theorem mu_mul_closed (h : ω ^ x = x) : IsPrincipal (· * ·) x := by
  simpa only [h] using isPrincipal_mul_omega0_opow_opow x

private theorem lowMono (L : Ladder Ω) {m : ℕ} (h : x < y) (hy : y < Ω (m+1)) :
    thetaLim Ω m x < thetaLim Ω m y := by
  obtain ⟨k,hk,hky⟩ := lt_thetaLimSup_iff.mp (hy.trans (Omega_lt_thetaLimSup L m))
  rw [thetaLim_eq L hk (h.trans hky), thetaLim_eq L hk hky]
  exact theta_strictMono_low (by omega) L h hy

private theorem lowPower (L : Ladder Ω) {m : ℕ} (e : ω ^ Ω m = Ω m)
    (hx : x < Ω m * ω) : thetaLim Ω m x = ω ^ (Ω m + x) := by
  have bound := mu_mul_closed (mu_eps_succ L m) (L.lt_succ m) (omega0_lt_Omega_succ L)
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have xl := hx.trans bound
    have xd := xl.trans (Omega_lt_thetaLimSup L m)
    have lo := Omega_le_thetaLim L m x
    have tp := thetaLim_principal L m x
    obtain ⟨b,hb⟩ := principal_eq_opow tp (thetaLim_pos L m x).ne'
    have ble : Ω m ≤ b := (opow_le_opow_iff_right one_lt_omega0).mp (by rw [e,hb]; exact lo)
    apply le_antisymm
    · by_contra! h
      have ht : thetaLim Ω m x < thetaLimSup Ω m := by
        have w := (one_lt_of_opow_self e).trans (L.lt_succ m)
        obtain ⟨k,hk,h1⟩ := lt_thetaLimSup_iff.mp (w.trans (Omega_lt_thetaLimSup L m))
        have hw : Ω m * ω < thetaLimSup Ω m := by
          rw [← theta_one (show m < k by omega) L, ← thetaLim_eq L hk h1]
          exact (TLim_iff_lt L (thetaLim_lt L (w.trans (Omega_lt_thetaLimSup L m)))).mp
            (.high le_rfl (w.trans (L.lt_succ _)) (.lowΩ (one_lt_of_opow_self e)))
        exact (TLim_iff_lt L (thetaLim_lt L xd)).mp (.high le_rfl (xl.trans (L.lt_succ _))
          ((TLim_iff_lt L xl).mpr (hx.trans hw)))
      have hp := isPrincipal_add_omega0_opow (Ω m + x)
      have hl : Ω m ≤ ω ^ (Ω m + x) := e.ge.trans (opow_le_opow_right omega0_pos le_self_add)
      obtain ⟨a,⟨ad,_,ha⟩,_⟩ := TLim_principal_unique L
        ((TLim_iff_lt L (h.trans (thetaLim_lt L xd))).mpr (h.trans ht)) hp hl (h.trans (thetaLim_lt L xd))
      have al : a < Ω (m+1) := by
        by_contra! g
        obtain ⟨f,g'⟩ := (thetaLim_epsilon_iff L ad).mpr g
        rw [← ha] at f g'
        have r := (opow_le_opow_iff_right one_lt_omega0).mp f.le
        exact (not_lt_of_ge r) (principal_of_eps f g' (hx.trans (mu_mul_closed f g'
          ((omega0_le_of_opow_self e).trans_lt g'))))
      have ax : a < x := by
        rcases lt_trichotomy a x with u|u|u
        · exact u
        · rw [ha,u] at h; exact (lt_irrefl _ h).elim
        · rw [ha] at h; exact (not_lt_of_ge (lowMono L u al).le h).elim
      rw [ih a ax (ax.trans hx)] at ha
      exact (ne_of_gt ((opow_lt_opow_iff_right one_lt_omega0).mpr (add_lt_add_right ax (Ω m)))) ha
    · rw [← hb]
      apply opow_le_opow_right omega0_pos
      by_contra! lt
      have r : b - Ω m < x := (add_lt_add_iff_left (Ω m)).mp (by rw [Ordinal.add_sub_cancel_of_le ble]; exact lt)
      have u := lowMono L r xl
      rw [ih _ r (r.trans hx), Ordinal.add_sub_cancel_of_le ble,hb] at u
      exact lt_irrefl _ u
private theorem mw (e : ω ^ x = x) : x < x * ω := by
  simpa using mul_lt_mul_of_pos_left one_lt_omega0 ((zero_lt_one.trans (one_lt_of_opow_self e)))

private theorem absorbs (e : ω ^ x = x) (h : x * ω ≤ y) : x + y = y := by
  have p := isPrincipal_add_omega0_opow (x+1)
  rw [opow_add, e, opow_one] at p
  calc
    x + y = x + (x * ω + (y - x * ω)) := by rw [Ordinal.add_sub_cancel_of_le h]
    _ = y := by rw [← add_assoc,p.add_eq_right (mw e),Ordinal.add_sub_cancel_of_le h]

private theorem highPower (L : Ladder Ω) {m : ℕ} (e : ω ^ Ω m = Ω m)
    (d : x < thetaLimSup Ω (m+1)) (h : Ω m * ω ≤ x) :
    Ω m * thetaLim Ω m x = thetaLim Ω m x := by
  obtain ⟨b,hb⟩ := principal_eq_opow (thetaLim_principal L m x) (thetaLim_pos L m x).ne'
  have g : Ω m * ω ≤ b := by
    rcases lt_or_ge x (Ω (m+1)) with l|l
    · exact h.trans ((opow_le_opow_iff_right one_lt_omega0).mp (hb.symm ▸ opow_le_thetaLim L l))
    obtain ⟨f,u⟩ := (thetaLim_epsilon_iff L d).mpr l
    have v := mu_mul_closed f u ((omega0_le_of_opow_self e).trans_lt u)
    exact v.le.trans ((opow_le_opow_iff_right one_lt_omega0).mp (f.trans hb.symm).le)
  have z := congrArg (fun a : Ordinal.{0} => ω ^ a) (absorbs e g)
  simpa only [opow_add,e,hb] using z

variable (L : Ladder Ω) (M : Ladder A) (hi : A 0 < oneInf Ω) (lo : Ω 0 ≤ A 0) (ea : ω ^ A 0 = A 0)
include L M hi lo in
private theorem rightIT {a b : Ordinal.{0}} (t : IT Ω A n (a+b) y) : ∃ k z, IT Ω A k b z := by
  have u := t.tsub L M hi
  apply IT.total L M hi lo
  exact ⟨TLim_of_summands_subset L u.1 (fun _ h => summand_add_right h),
    (starLim_le_of_summands L (TLim_mono L u.1 1 (by decide)) (fun _ h => summand_add_right h)).trans_lt u.2⟩

include L M in
private theorem itCard : IT Ω A 1 (Ω 1) (A 0) := by
  simpa only [thetaLim_zero L,thetaLim_zero M] using IT.theta (Ω := Ω) (k := 0)
    ((L.pos 2).trans (Omega_lt_thetaLimSup L 1)) (IT.zero M)

include L M ea in
private theorem itCardW : IT Ω A 1 (Ω 1 * ω) (A 0 * ω) := by
  have h := (one_lt_of_opow_self (mu_eps_succ L 0))
  have t := IT.theta (Ω := Ω) (k := 0) ((h.trans (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1))
    (IT.par (Ωα := A) (one_lt_of_opow_self ea))
  rw [lowPower L (mu_eps_succ L 0) (h.trans (mw (mu_eps_succ L 0))),
    lowPower M ea ((one_lt_of_opow_self ea).trans (mw ea)),opow_add,opow_add,opow_one,
    mu_eps_succ L 0,ea] at t
  exact t

include L M hi lo ea in
private theorem itLowPow (t : IT Ω A n x y) (h : x < Ω 1 * ω) : ∃ k, IT Ω A k (ω ^ x) (ω ^ y) := by
  rcases lt_or_ge x (Ω 1) with l|l
  · have r := (t.facts L M hi).2.2.2
    rw [r.1 (r.2.1 l)]
    exact ⟨_,.par (((opow_lt_opow_iff_right one_lt_omega0).mpr (r.2.1 l)).trans_eq ea)⟩
  obtain ⟨a,ha⟩ := exists_add_of_le l
  subst x
  obtain ⟨_,b,u⟩ := rightIT L M hi lo t
  obtain ⟨_,v⟩ := IT.add_dom L M hi _ (itCard L M) u
  rw [t.unique L M hi v]
  have p := (le_add_self.trans_lt h : a < Ω 1 * ω)
  have q := (IT.lt_iff L M hi u (itCardW L M ea)).mp p
  rw [← lowPower L (mu_eps_succ L 0) p, ← lowPower M ea q]
  exact ⟨_,.theta ((p.trans (mu_mul_closed (mu_eps_succ L 1) (L.lt_succ 1)
    (omega0_lt_Omega_succ L))).trans (Omega_lt_thetaLimSup L 1)) u⟩

private theorem dvdLast {a p d : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (ep : p ≠ 0)
    (hd : IsPrincipal (· + ·) d) (ed : d ≠ 0) (h : d ∣ a+p) : d ∣ p := by
  apply principal_dvd_of_le hd ed hp ep
  by_contra! l
  have r := hd (Ordinal.mod_lt a ed) l
  have z := Ordinal.mod_eq_zero_of_dvd h
  rw [← Ordinal.div_add_mod a d,add_assoc,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt r] at z
  exact ep (le_antisymm (z ▸ (le_add_self : p ≤ a % d + p)) bot_le)

include L M hi lo ea in
theorem IT.divideOmega (t : IT Ω A n x y) (d : Ω 1 ∣ x) :
    ∃ k q r, IT Ω A k q r ∧ x = Ω 1 * q ∧ y = A 0 * r := by
  induction t with
  | @par x h =>
    by_cases z : x = 0
    · exact ⟨_,_,_,IT.zero M,by simp [z],by simp [z]⟩
    exact ((Ordinal.le_of_dvd z d).not_gt (h.trans (hi.trans_le (oneInf_lt L).le))).elim
  | add _ hp ep dv _ _ _ _ ia ip =>
    have v := dvdLast hp ep (L.principal 1) (L.pos 1).ne' d
    obtain ⟨_,_,_,ta,ha,ha'⟩ := ia (dvd_trans v dv)
    obtain ⟨_,_,_,tp,hp,hp'⟩ := ip v
    obtain ⟨_,tu⟩ := IT.add_dom L M hi _ ta tp
    exact ⟨_,_,_,tu,by rw [mul_add,ha,hp],by rw [mul_add,ha',hp']⟩
  | @theta n k x y dx t _ =>
    have dy := IT.dom L M hi t dx
    cases k with
    | zero =>
      rcases lt_or_ge x (Ω 1 * ω) with h|h
      · have g := (IT.lt_iff L M hi t (itCardW L M ea)).mp h
        obtain ⟨_,u⟩ := itLowPow L M hi lo ea t h
        exact ⟨_,_,_,u,by rw [lowPower L (mu_eps_succ L 0) h,opow_add,mu_eps_succ L 0],
          by rw [lowPower M ea g,opow_add,ea]⟩
      have g := (IT.le_iff L M hi (itCardW L M ea) t).mp h
      exact ⟨_,_,_,IT.theta dx t,(highPower L (mu_eps_succ L 0) dx h).symm,
        (highPower M ea dy g).symm⟩
    | succ k =>
      have f : ∀ {a b c : Ordinal.{0}}, ω ^ a = a → ω ^ c = c → IsPrincipal (· + ·) b → a * ω < c → c ≤ b → b = a*b := by
        intro a b u e eu hb h g
        obtain ⟨c,hc⟩ := principal_eq_opow hb ((zero_lt_one.trans (one_lt_of_opow_self eu)).trans_le g).ne'
        have v : a * ω ≤ c := h.le.trans ((opow_le_opow_iff_right one_lt_omega0).mp (by rw [eu,hc]; exact g))
        have z := congrArg (fun b : Ordinal.{0} => ω ^ b) (absorbs e v)
        simpa only [opow_add,e,hc] using z.symm
      exact ⟨_,_,_,IT.theta dx t, f (mu_eps_succ L 0) (mu_eps_succ L 1) (thetaLim_principal L _ _)
        (mu_mul_closed (mu_eps_succ L 1) (L.lt_succ 1) (omega0_lt_Omega_succ L))
          ((L.strictMono.monotone (by omega : 2 ≤ k+1+1)).trans (Omega_le_thetaLim L _ _)),
        f ea (mu_eps_succ M 0) (thetaLim_principal M _ _) (mu_mul_closed (mu_eps_succ M 0) (M.lt_succ 0)
          (omega0_lt_Omega_succ M)) ((M.strictMono.monotone (by omega : 1 ≤ k+1)).trans (Omega_le_thetaLim M _ _))⟩

#print axioms IT.divideOmega
#print axioms mu_eps_succ
#print axioms mu_mul_closed
