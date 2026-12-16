import LogicUnity.CrossRepo.Wilken2021MuLaws

/-! A level-uniform test for the downward branch in the indicator walk. -/
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
variable {Ω A : ℕ → Ordinal.{0}} {i k n : ℕ} {x y D E : Ordinal.{0}}
variable (L : Ladder Ω) (M : Ladder A)
include L

private theorem tailBelow (hx : x < Ω (i+1)) (d : D+x < thetaLimSup Ω (i+1)) :
    x < thetaLim Ω i (D+x) := by
  have s := starLim_le_of_summands L ((lt_thetaLimSup_iff_TLim L).mp d).1
    (a := x) (fun _ h => summand_add_right h)
  have t := s.trans_lt (starLim_lt_thetaLim L d)
  have r : thetaLim Ω i x ≤ thetaLim Ω i (D+x) := by
    rcases lt_or_eq_of_le (show x ≤ D+x from le_add_self) with l|l
    · exact (thetaLim_lt_of_lt L (l.trans d) d l t).le
    · exact le_of_eq (congrArg _ l)
  exact lt_of_le_of_ne (((right_le_opow x one_lt_omega0).trans (opow_le_thetaLim L hx)).trans r)
    (fun e => t.ne ((congrArg (starLim Ω i) e).trans (starLim_thetaLim L d)))

private theorem starPrefix (hd : Ω (i+1) ∣ D) (hx : x < Ω (i+1)) (d : D+x < thetaLimSup Ω (i+1)) :
    starLim Ω i D < thetaLim Ω i (D+x) := by
  have v : ∀ e, Summand e D → Summand e (D+x) := fun _ h => summand_add_left h
    (hx.trans (lt_of_dvd_summand (L.principal _) (L.pos _).ne' hd h))
  exact (starLim_le_of_summands L ((lt_thetaLimSup_iff_TLim L).mp d).1 v).trans_lt (starLim_lt_thetaLim L d)

private theorem supTest (hd : Ω (i+1) ∣ D) (hx : x < Ω (i+1)) (d : D+x < thetaLimSup Ω (i+1))
    (tx : TLim Ω i x) (h1 : 1 < x) : IsSupPtAt Ω i D x ↔
    thetaLim Ω i D < x ∧ ∃ z, z < thetaLimSup Ω (i+1) ∧ x = thetaLim Ω i z ∧ D+x < z := by
  have dd := (show D ≤ D+x from le_self_add).trans_lt d
  have td := ((lt_thetaLimSup_iff_TLim L).mp dd).1
  constructor
  · intro h
    have p : IsPrincipal (· + ·) x := by
      intro a b ha hb
      let u := max a b
      have ux := max_lt ha hb
      have t := tailBelow L (ux.trans hx) ((add_lt_add_right ux D).trans d)
      exact (thetaLim_principal L _ _ ((le_max_left _ _).trans_lt t) ((le_max_right _ _).trans_lt t)).trans_le (h u ux)
    have step : ∀ r < x, thetaLim Ω i (D+r) < x := by
      intro r hr
      have s := p hr h1
      have q := (add_lt_add_right s D).trans d
      have u := (starLim_add_le L td (TLim.lowΩ (hr.trans hx))).trans_lt
        (max_lt (starPrefix L hd (s.trans hx) q) ((starLim_le_self L (.lowΩ (hr.trans hx)) (hr.trans hx)).trans_lt
          ((lt_add_of_pos_right _ zero_lt_one).trans (tailBelow L (s.trans hx) q))))
      exact (thetaLim_lt_of_lt L ((add_lt_add_right hr D).trans d) q
        (add_lt_add_right (lt_add_of_pos_right _ zero_lt_one) D) u).trans_le (h _ s)
    have g : thetaLim Ω i D < x := by simpa using step 0 (zero_lt_one.trans h1)
    obtain ⟨z,⟨zd,_,hz⟩,_⟩ := TLim_principal_unique L tx p ((Omega_le_thetaLim L i D).trans g.le) hx
    refine ⟨g,z,zd,hz,?_⟩
    have w := (starLim_lt_thetaLim L zd).trans_eq hz.symm
    have above : ∀ r < x, z > D+r ∨ starLim Ω i z ≥ thetaLim Ω i (D+r) := by
      intro r hr
      exact ((thetaLim_lt_thetaLim_iff L ((add_lt_add_right hr D).trans d) zd).mp
        ((step r hr).trans_eq hz)).imp_left And.left
    have az : D ≤ z := by
      rcases above _ w with l|l
      · exact le_self_add.trans l.le
      · exact (l.not_gt (tailBelow L (w.trans hx) ((add_lt_add_right w D).trans d))).elim
    by_contra! u
    obtain ⟨r,rfl⟩ := exists_add_of_le az
    have rx := (add_le_add_iff_left D).mp u
    rcases lt_or_eq_of_le rx with l|l
    · exact (step r l).ne hz.symm
    · subst r; exact (tailBelow L hx d).ne hz
  · rintro ⟨l,z,zd,hz,g⟩ r hr
    have s := (starLim_add_le L td (.lowΩ (hr.trans hx))).trans_lt
      (max_lt ((starLim_lt_thetaLim L dd).trans l) ((starLim_le_self L (.lowΩ (hr.trans hx)) (hr.trans hx)).trans_lt hr))
    exact ((thetaLim_lt_of_lt L ((add_lt_add_right hr D).trans d) zd ((add_lt_add_right hr D).trans g)
      (s.trans_eq hz)).trans_eq hz.symm).le

variable (hi : A 0 < oneInf Ω) (ea : ω ^ A 0 = A 0)
include M hi
private theorem cutIT (i : ℕ) (h : IT Ω A n x y) :
    (∃ k, IT Ω A k (lvl Ω (i+1) x) (lvl A i y)) ∧
    (∃ k, IT Ω A k (x % Ω (i+2)) (y % A (i+1))) := by
  have small : ∀ {a b j}, IT Ω A j a b → a < Ω (i+2) →
      (∃ k, IT Ω A k (lvl Ω (i+1) a) (lvl A i b)) ∧
      (∃ k, IT Ω A k (a % Ω (i+2)) (b % A (i+1))) := by
    intro a b j t l
    have r := ((t.facts L M hi).2.2.1 (i+1)).mp l
    simp only [lvl,Ordinal.div_eq_zero_of_lt l,Ordinal.div_eq_zero_of_lt r,mul_zero,
      Ordinal.mod_eq_of_lt l,Ordinal.mod_eq_of_lt r]
    exact ⟨⟨_,IT.zero M⟩,_,t⟩
  have big : ∀ {a b j}, IT Ω A j a b → Ω (i+2) ∣ a → A (i+1) ∣ b →
      (∃ k, IT Ω A k (lvl Ω (i+1) a) (lvl A i b)) ∧
      (∃ k, IT Ω A k (a % Ω (i+2)) (b % A (i+1))) := by
    intro a b j t l r
    simp only [lvl,Ordinal.div_mul_cancel (L.pos _).ne' l,Ordinal.div_mul_cancel (M.pos _).ne' r,
      Ordinal.mod_eq_zero_of_dvd l,Ordinal.mod_eq_zero_of_dvd r]
    exact ⟨⟨_,t⟩,_,IT.zero M⟩
  have pr : ∀ {a b j}, IT Ω A j a b → IsPrincipal (· + ·) a → Ω (i+2) ≤ a → Ω (i+2) ∣ a ∧ A (i+1) ∣ b := by
    intro a b j t p l
    have g := (t.facts L M hi).2.2
    have r := le_of_not_gt (mt (g.1 (i+1)).mpr l.not_gt)
    exact ⟨principal_dvd_of_le (L.principal _) (L.pos _).ne' p ((L.pos _).trans_le l).ne' l,
      principal_dvd_of_le (M.principal _) (M.pos _).ne' (g.2.2.2.2.mp p) ((M.pos _).trans_le r).ne' r⟩
  induction h with
  | par l => exact small (.par l) (l.trans (hi.trans ((oneInf_lt L).trans_le (L.strictMono.monotone (by omega : 1 ≤ i+2)))))
  | theta d t _ =>
    have g := IT.theta d t
    rcases lt_or_ge _ (Ω (i+2)) with l|l
    · exact small g l
    have r := pr g (thetaLim_principal L _ _) l
    exact big g r.1 r.2
  | @add n m a p b q _ pp _ dv _ u v dv' ih _ =>
    rcases lt_or_ge p (Ω (i+2)) with l|l
    · have r := ((v.facts L M hi).2.2.1 (i+1)).mp l
      have s := lvl_split L (lvl_dvd (i+1) a) (L.principal _ (Ordinal.mod_lt a (L.pos _).ne') l)
      have w := lvl_split M (lvl_dvd i b) (M.principal _ (Ordinal.mod_lt b (M.pos _).ne') r)
      rw [← add_assoc,lvl_add_mod] at s w
      rw [s.1,w.1,s.2,w.2]
      obtain ⟨_,t⟩ := ih.2
      exact ⟨ih.1,IT.add_dom L M hi _ t v⟩
    obtain ⟨d,d'⟩ := pr v pp l
    obtain ⟨_,t⟩ := IT.add_dom L M hi _ u v
    exact big t (dvd_add' (dvd_trans d dv) d) (dvd_add' (dvd_trans d' dv') d')

include ea
private theorem logZeroIT (h : IT Ω A n x y) : logend x = 0 ↔ logend y = 0 := by
  induction h with
  | par => rfl
  | add _ _ ep _ _ _ v _ _ ih =>
    rw [logend_add ep, logend_add (mt (v.facts L M hi).2.2.2.2.2.1.mpr ep)]
    exact ih
  | @theta n k a b _ _ _ =>
    have g : 1 < thetaLim Ω (k+1) a := (one_lt_of_opow_self (mu_eps_succ L k)).trans_le (Omega_le_thetaLim L _ _)
    have r : 1 < thetaLim A k b := (one_lt_of_opow_self ea).trans_le
      ((M.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_thetaLim M _ _))
    rw [logend_eq_zero_iff_tEnd (thetaLim_pos L _ _).ne',logend_eq_zero_iff_tEnd (thetaLim_pos M _ _).ne',
      tEnd_of_principal (thetaLim_principal L _ _) (thetaLim_pos L _ _).ne',
      tEnd_of_principal (thetaLim_principal M _ _) (thetaLim_pos M _ _).ne']
    exact iff_of_false g.ne' r.ne'

private theorem supIT (t : IT Ω A n x y) (u : IT Ω A k D E) (dx : Ω (i+2) ∣ D) (dy : A (i+1) ∣ E)
    (l : x < Ω (i+2)) (d : D+x < thetaLimSup Ω (i+2)) (p : 1 < x) :
    IsSupPtAt Ω (i+1) D x ↔ IsSupPtAt A i E y := by
  have r := ((t.facts L M hi).2.2.1 (i+1)).mp l
  obtain ⟨_,a⟩ := IT.add_dom L M hi _ u t
  have b := IT.dom L M hi a d
  have f := t.facts L M hi
  have p' := (IT.lt_iff L M hi (IT.par (one_lt_of_opow_self ea)) t).mp p
  have j := IT.theta (show D < thetaLimSup Ω (i+2) from le_self_add.trans_lt d) u
  rw [supTest L dx l d (TLim_mono L f.1 _ (Nat.zero_le _)) p,
    supTest M dy r b (TLim_mono M f.2.1 _ (Nat.zero_le _)) p', IT.lt_iff L M hi j t]
  refine and_congr_right fun w => ?_
  constructor
  · rintro ⟨z,zd,hz,g⟩
    rw [hz] at t
    obtain ⟨_,_,v,hv⟩ := t.inv_theta L hi zd
    exact ⟨_,IT.dom L M hi v zd,hv,(IT.lt_iff L M hi a v).mp g⟩
  · rintro ⟨z,zd,hz,g⟩
    have pp := f.2.2.2.2.2.2.mpr (hz.symm ▸ thetaLim_principal M i z)
    have gl := (IT.lt_iff L M hi j t).mpr w
    obtain ⟨c,⟨cd,_,hc⟩,_⟩ := TLim_principal_unique L (TLim_mono L f.1 _ (Nat.zero_le _)) pp
      ((Omega_le_thetaLim L _ _).trans gl.le) l
    rw [hc] at t
    obtain ⟨_,_,v,hv⟩ := t.inv_theta L hi cd
    have eq := (thetaLim_inj M zd (IT.dom L M hi v cd) (hz.symm.trans hv)).2
    exact ⟨_,cd,hc,(IT.lt_iff L M hi a v).mpr (g.trans_eq eq)⟩

theorem IT.down_shift (h : IT Ω A n x y) (d : x < thetaLimSup Ω (i+2)) :
    ChiDown Ω (i+1) x ↔ ChiDown A i y := by
  obtain ⟨⟨_,u⟩,_,v⟩ := cutIT L M hi i h
  unfold ChiDown
  rw [← logZeroIT L M hi ea v]
  by_cases z : logend (x % Ω (i+2)) = 0
  · exact iff_of_true (.inr z) (.inr z)
  have p : 1 < x % Ω (i+2) := by
    rcases lt_or_ge 1 (x % Ω (i+2)) with l|l
    · exact l
    by_cases r : x % Ω (i+2) = 0
    · exact (z (logend_eq_zero_iff.mpr (.inl r))).elim
    have j := le_antisymm l (Order.one_le_iff_ne_zero.mpr r)
    exact (z (by rw [j]; simpa using logend_add_one 0)).elim
  rw [supIT L M hi ea v u (lvl_dvd _ _) (lvl_dvd _ _) (Ordinal.mod_lt _ (L.pos _).ne')
    (by rw [lvl_add_mod]; exact d) p]

private theorem walkIT (h : IT Ω A n x y) (g : A 0 < y) :
    ∃ k a, IT Ω A k a (chiStep A y) ∧ chi Ω x = chi Ω a := by
  cases h with
  | par l => exact (g.not_ge l.le).elim
  | @add n m a p b q _ pp ep _ en u v dv =>
    have eq := mt (v.facts L M hi).2.2.2.2.2.1.mpr ep
    have pq := (v.facts L M hi).2.2.2.2.2.2.mp pp
    have eb := mt (u.facts L M hi).2.2.2.2.2.1.mpr en
    have nb : ¬ IsPrincipal (· + ·) (b+q) := by
      intro j
      have r := j (lt_add_of_pos_right b (pos_of_ne_zero eq))
        ((Ordinal.le_of_dvd eb dv).trans_lt (lt_add_of_pos_right b (pos_of_ne_zero eq)))
      exact lt_irrefl _ r
    rw [chiStep_of_not_principal g nb,tEnd_add _ eq,tEnd_of_principal pq eq]
    exact ⟨_,_,v,chi_add L _ ep⟩
  | @theta n k a b d t =>
    have u := IT.dom L M hi t d
    have l := (L.strictMono (Nat.zero_lt_succ k)).trans_le (Omega_le_thetaLim L _ a)
    have p := thetaLim_principal M k b
    by_cases j : ChiDown Ω (k+1) a
    · have r := (t.down_shift L M hi ea d).mp j
      have w : ChiDown A (thArg A (thetaLim A k b)).1 (thArg A (thetaLim A k b)).2 := by
        rw [thArg_thetaLim M u]; exact r
      rw [chiStep_down g p w,thArg_thetaLim M u]
      obtain ⟨_,v⟩ := (cutIT L M hi k t).1
      exact ⟨_,_,v,chi_thetaLim_down L d l j⟩
    · have r := mt (t.down_shift L M hi ea d).mpr j
      have w : ¬ ChiDown A (thArg A (thetaLim A k b)).1 (thArg A (thetaLim A k b)).2 := by
        rw [thArg_thetaLim M u]; exact r
      rw [chiStep_up g p w,thArg_thetaLim M u]
      exact ⟨_,_,t,chi_thetaLim_up L d l j⟩

private theorem hitIT (h : IT Ω A n x y) (j : (chiStep A)^[k] y = A 0) : chi Ω x = 0 := by
  have base : ∀ {b c m}, IT Ω A m b c → c = A 0 → chi Ω b = 0 := by
    intro b c m v he
    have q : IT Ω A 1 (thetaLim Ω 1 0) (A 0) := by
      rw [← thetaLim_zero M 0]
      exact .theta ((L.pos _).trans (Omega_lt_thetaLimSup L 1)) (IT.zero M)
    subst c
    rw [v.inj L M hi q]
    have r : ChiDown Ω 1 0 := by
      right; rw [Ordinal.zero_mod]; exact logend_eq_zero_iff.mpr (.inl rfl)
    rw [chi_thetaLim_down L ((L.pos _).trans (Omega_lt_thetaLimSup L 1))
      ((L.lt_succ 0).trans_le (Omega_le_thetaLim L _ _)) r]
    exact chi_of_lt (by simp [lvl,L.pos])
  induction k generalizing x y n with
  | zero => exact base h j
  | succ k ih =>
    rcases lt_trichotomy y (A 0) with l|l|l
    · have a := chi_of_lt l
      have b := chi_eq_one_iff.mpr (show ChiHits A y from ⟨_,j⟩)
      exact (zero_ne_one (a.symm.trans b)).elim
    · exact base h l
    · obtain ⟨_,_,v,w⟩ := walkIT L M hi ea h l
      rw [Function.iterate_succ_apply] at j
      exact w.trans (ih v j)

omit hi ea in
theorem lemma_3_5b (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) (h : TRestr Ω (A 0) x)
    (j : chi A (iotaT Ω A x) = 1) : chi Ω x = 0 := by
  have r := (TLim_zero_iff_lt_oneInf L t.2.2.2).mp t.1
  obtain ⟨_,_,v⟩ := IT.total L M r t.2.2.1 h
  rw [iotaT_eq L M r v] at j
  obtain ⟨_,w⟩ := chi_eq_one_iff.mp j
  exact hitIT L M r (eps_of_argD_ne_zero L t d).1 v w

#print axioms IT.down_shift
#print axioms lemma_3_5b

