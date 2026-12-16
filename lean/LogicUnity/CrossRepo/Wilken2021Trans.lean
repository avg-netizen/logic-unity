import LogicUnity.CrossRepo.Wilken2021Iota

namespace LogicUnity.CrossRepo.Wilken2021
open Ordinal Cardinal Set
variable {Ω A : ℕ → Ordinal.{0}} (L : Ladder Ω) (M : Ladder A)

private theorem hull_move (s : ∀ i, A (i+1) = Ω (i+1)) {n m : ℕ}
    (hm : 0 < m) {H g a b x} (h : Hull Ω n m H g a b x) : Hull A n m H g a b x := by
  induction h with
  | lowΩ h =>
    apply Hull.lowΩ
    cases m with
    | zero => omega
    | succ i => rwa [s]
  | lowβ h => exact Hull.lowβ h
  | add _ _ i j => exact Hull.add i j
  | @high k x hk hn hx _ ih => exact Hull.high hk hn (by rwa [s]) ih
  | self hx _ ih => exact Hull.self hx ih

private theorem highTheta (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (hm : 0 < m) :
    theta Ω n m = theta A n m := by
  rw [theta.eq_1, theta.eq_1 A]
  split
  · unfold collapseLevel
    congr 1
    funext a ih
    unfold collapseStep Candidate
    rw [s]
    have he : (fun k => if _ : m < k then theta Ω n k else fun _ => 0) =
        (fun k => if _ : m < k then theta A n k else fun _ => 0) := by
      funext k
      split
      · exact highTheta s n k (by omega)
      · rfl
    have hh : ∀ H g, Hull Ω n m H g = Hull A n m H g := by
      intro H g
      funext x y z
      exact propext ⟨hull_move s hm, hull_move (fun i => (s i).symm) hm⟩
    rw [he, hh]
  · rfl
termination_by n - m

private theorem highBig (s : ∀ i, A (i+1) = Ω (i+1)) (n k m : ℕ) (hm : 0 < m) :
    bigTheta Ω n k m = bigTheta A n k m := by
  rw [bigTheta.eq_1, bigTheta.eq_1 A, highTheta s n m hm]
  split
  · rw [highBig s n k (m+1) (by omega)]
  · rfl
termination_by n - m

private theorem highSup (s : ∀ i, A (i+1) = Ω (i+1)) (m : ℕ) :
    thetaLimSup Ω (m+1) = thetaLimSup A (m+1) := by
  unfold thetaLimSup thetaSup
  simp only [highBig s _ _ (m+1) (Nat.succ_pos m)]

private theorem highLim (s : ∀ i, A (i+1) = Ω (i+1)) (m : ℕ) :
    thetaLim Ω (m+1) = thetaLim A (m+1) := by
  funext x
  unfold thetaLim limIndex thetaSup
  simp only [highBig s _ _ (m+1+1) (Nat.succ_pos _), highTheta s _ (m+1) (Nat.succ_pos _)]

include L in
private theorem below {k : ℕ} {x b : Ordinal.{0}} (hx : TLim Ω (k+1) x)
    (hx' : x < Ω (k+1)) (hb : IsPrincipal (· + ·) b) (hk : Ω k ≤ b)
    (hs : starLim Ω k x < b) : x < b := by
  by_contra! h
  have hb0 := (L.pos k).trans_le hk
  have e := summand_principal hb (summand_log hb0.ne')
  have he : b ≤ ω ^ log ω x := e.ge.trans (opow_le_opow_right omega0_pos (log_mono_right ω h))
  have hp := summand_log (hb0.trans_le h).ne'
  have hsub : Sub Ω k (ω ^ log ω x) x := by
    rcases (summand_le hp).eq_or_lt with eq | lt
    · rw [eq]; exact .refl
    · exact .summand hp lt .refl
  exact hs.not_ge (he.trans ((starLim_isGreatest_P L hx).2 (Or.inr
    ⟨hsub, isPrincipal_add_omega0_opow _, hk.trans he, (summand_le hp).trans_lt hx'⟩)))

include L in
private theorem sub_move (s : ∀ i, A (i+1) = Ω (i+1)) {p x : Ordinal.{0}}
    (hp : IsPrincipal (· + ·) p) (hp0 : Ω 0 ≤ p) (hp1 : p < Ω 1) (h : Sub Ω 0 p x) :
    ∃ q, p ≤ q ∧ Sub A 0 q x ∧ IsPrincipal (· + ·) q ∧ q < Ω 1 := by
  induction h with
  | refl => exact ⟨_, le_rfl, .refl, hp, hp1⟩
  | summand he hlt _ ih =>
    obtain ⟨q, hq, hs, hP, h1⟩ := ih
    exact ⟨q, hq, .summand he hlt hs, hP, h1⟩
  | @app k z hk hz hs ih =>
    cases k with
    | zero =>
      have h1 := thetaLim_lt (k := 0) L hz
      have ht : TLim Ω 1 (thetaLim Ω 0 z) := .lowΩ h1
      have hle : p ≤ starLim Ω 0 (thetaLim Ω 0 z) := (starLim_isGreatest_P (m := 0) L ht).2
        (Or.inr ⟨.app hk hz hs, hp, hp0, hp1⟩)
      exact ⟨_, hle.trans (starLim_le_self L ht h1), .refl, thetaLim_principal L _ _, h1⟩
    | succ k =>
      obtain ⟨q, hq, ht, hP, h1⟩ := ih
      rw [highLim s, highSup s] at *
      exact ⟨q, hq, .app hk hz ht, hP, h1⟩

include L M in
private theorem star_move_aux (s : ∀ i, A (i+1) = Ω (i+1)) {x b : Ordinal.{0}}
    (hx : TLim Ω 1 x) (ha : TLim A 1 x) (hb : A 0 ≤ b) (hs : starLim A 0 x < b) :
    starLim Ω 0 x < b := by
  have h := (starLim_isGreatest_P (m := 0) L hx).1
  rcases h with h | ⟨h, hp, h0, h1⟩
  · exact h.trans_lt ((M.pos 0).trans_le hb)
  obtain ⟨q, hq, ht, hP, h1⟩ := sub_move L s hp h0 h1 h
  rcases lt_or_ge q (A 0) with hlt | hge
  · exact hq.trans_lt (hlt.trans_le hb)
  exact hq.trans_lt (((starLim_isGreatest_P (m := 0) M ha).2
    (Or.inr ⟨ht, hP, hge, by rwa [s 0]⟩)).trans_lt hs)

include L M in
private theorem star_move (s : ∀ i, A (i+1) = Ω (i+1)) {x b : Ordinal.{0}}
    (hx : x < thetaLimSup Ω 1) (hb : A 0 ≤ b) (hs : starLim A 0 x < b) :
    starLim Ω 0 x < b := by
  apply star_move_aux L M s ((dom0_iff L).1 hx).1 _ hb hs
  rw [highSup s 0] at hx
  exact ((dom0_iff M).1 hx).1

include L in
private theorem theta_le_test {x b : Ordinal.{0}} (hd : x < thetaLimSup Ω 1)
    (ht : TLim Ω 0 x) (hp : IsPrincipal (· + ·) b) (hb : Ω 0 ≤ b)
    (hs : starLim Ω 0 x < b)
    (hc : ∀ z < x, TLim Ω 0 z → starLim Ω 0 z < b → thetaLim Ω 0 z < b) :
    thetaLim Ω 0 x ≤ b := by
  by_contra! h
  have h1 := thetaLim_lt (k := 0) L hd
  have hI := (TLim_zero_iff_lt_oneInf L h1).1 (.high le_rfl ((dom0_iff L).1 hd).2 ht)
  have hbT : IsTheta0 Ω b := ⟨(TLim_zero_iff_lt_oneInf L (h.trans h1)).2 (h.trans hI), hp, hb,
    h.trans h1⟩
  obtain ⟨hz, hzT, e⟩ := hbT.spec L
  have hz' := starLim_lt_thetaLim (m := 0) L hz
  rw [e] at hz'
  rw [← e] at h
  rcases (thetaLim_lt_thetaLim_iff (m := 0) L hz hd).1 h with hh | hh
  · exact (hc _ hh.1 hzT hz').ne e
  · exact hs.not_ge (e.ge.trans hh)

private noncomputable def push (Ω : ℕ → Ordinal.{0}) (a x : Ordinal.{0}) :=
  lvl Ω 0 x + (a + x % Ω 1)

include L in
private theorem push_lt {a x y : Ordinal.{0}} (ha : a < Ω 1) (h : lvl Ω 0 x < lvl Ω 0 y) :
    push Ω a x < lvl Ω 0 y := by
  have hdiv : x / Ω 1 < y / Ω 1 := by
    by_contra! e
    exact h.not_ge (mul_le_mul_right e _)
  exact (add_lt_add_right (L.principal 1 ha (mod_lt x (L.pos 1).ne')) (lvl Ω 0 x)).trans_le
    (by unfold lvl; rw [← Ordinal.mul_succ]; exact mul_le_mul_right (Order.succ_le_of_lt hdiv) _)

include L in
private theorem push_mono {a : Ordinal.{0}} (ha : a < Ω 1) : StrictMono (push Ω a) := by
  intro x y h
  rcases (lvl_mono (Ω := Ω) (m := 0) h.le).eq_or_lt with e | lt
  · have hr : x % Ω 1 < y % Ω 1 := by
      apply (add_lt_add_iff_left (lvl Ω 0 y)).mp
      rw [← e, lvl_add_mod, e, lvl_add_mod]; exact h
    unfold push
    rw [e]
    exact add_lt_add_right (add_lt_add_right hr _) _
  · exact (push_lt L ha lt).trans_le le_self_add

include L in
private theorem push_dom {a x : Ordinal.{0}} (ha : a < Ω 1) (hd : x < thetaLimSup Ω 1) :
    push Ω a x < thetaLimSup Ω 1 := by
  obtain ⟨ht, hx⟩ := (dom0_iff L).1 hd
  have hr := L.principal 1 ha (mod_lt x (L.pos 1).ne')
  have hl : TLim Ω 1 (lvl Ω 0 x) := TLim_one_lvl L (lvl_dvd 0 _) (mod_lt x (L.pos 1).ne')
    (by rwa [lvl_add_mod0])
  exact dom_add L hl hr (L.principal 2 ((Ordinal.mul_div_le _ _).trans_lt hx)
    (hr.trans (L.lt_succ 1)))

include L in
private theorem push_star {a x b : Ordinal.{0}} (hd : x < thetaLimSup Ω 1)
    (hp : IsPrincipal (· + ·) b) (hb : b < Ω 1) (h : Ω 0 ≤ b) (ha : a < b)
    (hs : starLim Ω 0 x < b) : starLim Ω 0 (push Ω a x) < b := by
  have ht := ((dom0_iff L).1 hd).1
  have hr := mod_lt x (L.pos 1).ne'
  have hl : TLim Ω 1 (lvl Ω 0 x) := TLim_one_lvl L (lvl_dvd 0 _) hr (by rwa [lvl_add_mod0])
  have hrem : x % Ω 1 < b := by
    apply below (k := 0) L (.lowΩ hr) hr hp h
    exact (starLim_le_of_summands L ht fun e he => by
      rw [← lvl_add_mod0 (Ω := Ω) x]; exact summand_add_right he).trans_lt hs
  have hlow := hp ha hrem
  exact (starLim_add_le (m := 0) L hl (.lowΩ (hlow.trans hb))).trans_lt
    (max_lt ((starLim_lvl_le L ht).trans_lt hs)
      ((starLim_le_self L (.lowΩ (hlow.trans hb)) (hlow.trans hb)).trans_lt hlow))

include L M in
private theorem push_bound (s : ∀ i, A (i+1) = Ω (i+1)) {a : Ordinal.{0}}
    (ha : a < Ω 1) (hbase : A 0 ≤ Ω 0 ∨ A 0 ≤ a) (x : Ordinal.{0})
    (hd : x < thetaLimSup Ω 1) (ht : TLim A 0 x) :
    thetaLim A 0 x ≤ thetaLim Ω 0 (push Ω a x) := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    have hpd := push_dom L ha hd
    have hpx := mod_lt_thetaLim0 L hpd
    unfold push at hpx
    rw [(lvl_split0 L (lvl_dvd 0 x) (L.principal 1 ha (mod_lt x (L.pos 1).ne'))).2] at hpx
    have hab := le_add_self.trans_lt hpx
    have hbase' := Omega_le_thetaLim L 0 (push Ω a x)
    have hdA := hd
    rw [highSup s 0] at hdA
    have hstar := starLim_lvl_le L ((dom0_iff L).1 hpd).1
    unfold push at hstar
    rw [(lvl_split0 L (lvl_dvd 0 x) (L.principal 1 ha (mod_lt x (L.pos 1).ne'))).1] at hstar
    have hx : starLim Ω 0 x < thetaLim Ω 0 (push Ω a x) := by
      have hr := mod_lt x (L.pos 1).ne'
      have hl : TLim Ω 1 (lvl Ω 0 x) := TLim_one_lvl L (lvl_dvd 0 _) hr
        (by rw [lvl_add_mod0]; exact ((dom0_iff L).1 hd).1)
      have hh := starLim_add_le (m := 0) L hl (.lowΩ hr)
      rw [lvl_add_mod0] at hh
      exact hh.trans_lt (max_lt (hstar.trans_lt (starLim_lt_thetaLim L hpd))
        ((starLim_le_self L (.lowΩ hr) hr).trans_lt hab))
    refine theta_le_test M hdA ht (thetaLim_principal L _ _)
      (hbase.elim (·.trans hbase') (fun h => h.trans (le_self_add.trans hpx.le)))
      (star_move M L (fun i => (s i).symm) hdA hbase' hx) ?_
    intro z hz hzt hs
    have hzd := hz.trans hd
    refine (ih z hz hzd hzt).trans_lt ((thetaLim_lt_thetaLim_iff (m := 0) L
      (push_dom L ha hzd) hpd).2 (.inl ⟨push_mono L ha hz, ?_⟩))
    exact push_star L hzd (thetaLim_principal L _ _) (thetaLim_lt L hpd) hbase'
      (le_self_add.trans_lt hpx) (star_move L M s hzd (hbase.elim (·.trans hbase')
        (fun h => h.trans (le_self_add.trans hpx.le))) hs)

include L in
private theorem keepTerm (s : ∀ i, A (i+1) = Ω (i+1)) {n x y} (h : IT Ω A n x y) :
    TLim A 0 x := by
  induction h with
  | par hp => exact .lowΩ hp
  | add _ _ _ _ _ _ _ _ i j => exact .add i j
  | @theta n k z w hd _ ih =>
    rw [highLim s]
    exact .high (Nat.zero_le _) (by rw [s]; exact hd.trans (thetaLimSup_lt L _)) ih

include L M in
private theorem delta_data (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0)) :
    TLim A 0 (argD Ω (A 0)) ∧ argD Ω (A 0) < thetaLimSup Ω 1 := by
  obtain ⟨_, _, h⟩ := IT.total L M ((TLim_zero_iff_lt_oneInf L ht.2.2.2).1 ht.1)
    ht.2.2.1 (argD_mem_TRestr L ht)
  exact ⟨keepTerm L s h, (Ordinal.mul_div_le _ _).trans_lt (ht.spec L).1⟩

include L M in
/-- The common upper ladder retains Δ itself, without lowering any index. -/
theorem alphaPlus_eq_thetaLim_alpha (s : ∀ i, A (i+1) = Ω (i+1)) {α : Ordinal.{0}}
    (e : A 0 = α) (ht : IsTheta0 Ω α) (hne : argD Ω α ≠ 0) :
    alphaPlus Ω α = thetaLim A 0 (argD Ω α) := by
  subst α
  let d := argD Ω (A 0)
  let b := thetaLim A 0 d
  have dv : Ω 1 ∣ d := lvl_dvd 0 _
  obtain ⟨dt, dd⟩ := delta_data L M s ht
  have da : d < thetaLimSup A 1 := by rw [← highSup s 0]; exact dd
  have ab : A 0 < b := by
    have h0 := lt_of_le_of_ne' zero_le hne
    have h := thetaLim_lt_thetaLim_iff (m := 0) M (h0.trans da) da
    have hs := starLim_le_self (m := 0) M (.lowΩ (M.pos 1)) (M.pos 1)
    have hh := h.2 (.inl ⟨h0, hs.trans_lt (thetaLim_pos M _ _)⟩)
    rwa [thetaLim_zero M] at hh
  have sb : starLim Ω 0 d < b := star_move L M s dd ab.le (starLim_lt_thetaLim M da)
  have hp := lt_alphaPlus L ht
  have ha := ht.2.2.2
  have sa := ht.2.2.1
  have hD : lvl Ω 0 d = d := by simpa using (lvl_split0 L dv (L.pos 1)).1
  have pushD : ∀ z < d, push Ω (A 0) z < d := by
    intro z hz
    have l : lvl Ω 0 z < lvl Ω 0 d := by rw [hD]; exact (Ordinal.mul_div_le _ _).trans_lt hz
    exact (push_lt L ha l).trans_eq hD
  apply le_antisymm
  · have he := argE_lt_self L ht
    have h1 : argE Ω (A 0) + 1 ≤ A 0 := Order.add_one_le_iff.mpr he
    have h1' := h1.trans_lt ha
    have h1t := (TLim_zero_iff_lt_oneInf L h1').2
      (h1.trans_lt ((TLim_zero_iff_lt_oneInf L ha).1 ht.1))
    have eq : arg0 Ω (A 0) + 1 = d + (argE Ω (A 0) + 1) := by
      rw [← add_assoc, show d + _ = _ from argD_add_argE _]
    have hdT := (argD_mem_TRestr L ht).1
    have hT : TLim Ω 0 (arg0 Ω (A 0) + 1) := by rw [eq]; exact .add hdT h1t
    refine theta_le_test L hp.2 hT (thetaLim_principal M _ _) (sa.trans ab.le) ?_ ?_
    · rw [eq]
      exact (starLim_add_le (m := 0) L (TLim_mono L hdT _ (by decide)) (.lowΩ h1')).trans_lt
        (max_lt sb ((starLim_le_self L (.lowΩ h1') h1').trans_lt (h1.trans_lt ab)))
    intro z hz hzt hs
    rcases lt_or_ge z d with h | h
    · have zd := h.trans da
      have hh := push_bound M L (fun i => (s i).symm) (M.pos 1) (.inl sa) z zd hzt
      unfold push at hh
      rw [zero_add, lvl_add_mod0] at hh
      exact hh.trans_lt ((thetaLim_lt_thetaLim_iff (m := 0) M zd da).2 (.inl
        ⟨h, star_move M L (fun i => (s i).symm) zd (sa.trans ab.le) hs⟩))
    · have hz' := Order.lt_add_one_iff.mp hz
      have hle : thetaLim Ω 0 z ≤ A 0 := by
        obtain ⟨hd, _, heq⟩ := ht.spec L
        rw [← heq]
        rcases hz'.eq_or_lt with he | hl
        · rw [he]
        have heq' : d + argE Ω (A 0) = arg0 Ω (A 0) := argD_add_argE _
        rw [← heq'] at hl hd ⊢
        rw [← Ordinal.add_sub_cancel_of_le h] at hl ⊢
        exact (thetaLim_add_lt L dv ((add_lt_add_iff_left d).mp hl) (he.trans ha) hd).le
      exact hle.trans_lt ab
  · refine theta_le_test M da dt (thetaLim_principal L _ _) hp.1.le ?_ ?_
    · exact star_move M L (fun i => (s i).symm) da (sa.trans hp.1.le)
        ((argD_mem_TRestr L ht).2.trans hp.1)
    intro z hz hzt hs
    have zd := hz.trans dd
    have hpd := (pushD z hz).trans dd
    have hlt : push Ω (A 0) z < arg0 Ω (A 0) + 1 :=
      (pushD z hz).trans_le ((Ordinal.mul_div_le _ _).trans le_self_add)
    exact (push_bound L M s ha (.inr le_rfl) z zd hzt).trans_lt
      ((thetaLim_lt_thetaLim_iff (m := 0) L hpd hp.2).2 (.inl ⟨hlt,
        push_star L zd (thetaLim_principal L _ _) (thetaLim_lt L hp.2) (sa.trans hp.1.le)
          hp.1 (star_move L M s zd hp.1.le hs)⟩))

include L M in
private theorem shift_star (s : ∀ i, A (i+1) = Ω (i+1)) (ha : A 0 < oneInf Ω)
    {n : ℕ} {x y} (h : IT Ω A n x y) {k : ℕ} {b}
    (hd : b < thetaLimSup A (k+1)) (hs : starLim Ω (k+1) x ≤ b) :
    starLim A k y < thetaLim A k b := by
  induction n using Nat.strong_induction_on generalizing x y k b with
  | _ n ih =>
    obtain ⟨tx, ty, _⟩ := h.facts L M ha
    have hx := starLim_isGreatest_P (m := k+1) L (TLim_mono L tx _ (Nat.zero_le _))
    have hy := (starLim_isGreatest_P (m := k) M (TLim_mono M ty _ (Nat.zero_le _))).1
    suffices ∀ p ∈ PSet A k k y, p < thetaLim A k b by
      rcases hy with e | hp
      · exact e.trans_lt (thetaLim_pos M _ _)
      · exact this _ hp
    intro p hp
    obtain ⟨i, hi, q, hq, hmem⟩ := h.sub_bwd L M ha hp
    have hle := (hx.2 (Or.inr hmem)).trans hs
    cases hq with
    | par hlt => exact absurd hlt (not_lt.mpr ((M.strictMono.monotone (Nat.zero_le k)).trans hp.2.2.1))
    | add _ _ hp0 hdvd ha0 _ _ _ =>
      exact absurd hmem.2.1 (not_principal_add ha0 hp0 (le_of_dvd ha0 hdvd))
    | @theta m j z w dz hw =>
      have dw := hw.dom L M ha (k := j) dz
      have eq : j = k := by
        have l := (lt_Omega_iff_of_level M (Omega_le_thetaLim M j w) (thetaLim_lt M dw)).1 hp.2.2.2
        have r := (lt_Omega_iff_of_level M hp.2.2.1 hp.2.2.2).1 (thetaLim_lt M dw)
        omega
      subst j
      have sz := starLim_lt_thetaLim (m := k+1) L dz
      have sw := ih m (by omega) hw hd (sz.le.trans hle)
      refine (thetaLim_lt_thetaLim_iff M dw hd).2 (.inl ⟨?_, sw⟩)
      apply lt_of_lt_of_le _ hle
      rw [highLim s k]
      have dzA := dz
      rw [highSup s (k+1)] at dzA
      have hz := dz.trans (thetaLimSup_lt L _)
      have sz' := starLim_le_self (m := k+2) L (.lowΩ hz) hz
      exact below M (.lowΩ (dw.trans (thetaLimSup_lt M _))) (dw.trans (thetaLimSup_lt M _))
        (thetaLim_principal M _ _) (Omega_le_thetaLim M _ _) (ih m (by omega) hw dzA sz')

include L M in
private theorem shift_bound (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) : iotaT Ω A (argD Ω (A 0)) < alphaPlus Ω (A 0) := by
  have ha := (TLim_zero_iff_lt_oneInf L ht.2.2.2).1 ht.1
  obtain ⟨n, y, h⟩ := IT.total L M ha ht.2.2.1 (argD_mem_TRestr L ht)
  rw [iotaT_eq L M ha h, alphaPlus_eq_thetaLim_alpha L M s rfl ht hne]
  have dd := (delta_data L M s ht).2
  have d2 := dd.trans (thetaLimSup_lt L _)
  have hy := ((h.facts L M ha).2.2.1 1).1 d2
  rw [highSup s 0] at dd
  exact below M (.lowΩ hy) hy (thetaLim_principal M _ _) (Omega_le_thetaLim M _ _)
    (shift_star L M s ha h dd (starLim_le_self L (.lowΩ d2) d2))

include L in
private theorem retarget {B : ℕ → Ordinal.{0}} (N : Ladder B) (e : A 0 = B 0)
    (ha : A 0 < oneInf Ω) {n x y} (h : IT Ω A n x y) : ∃ m z, IT Ω B m x z := by
  have hb := e.symm.trans_lt ha
  induction h with
  | par hlt => exact ⟨0, _, .par (hlt.trans_eq e)⟩
  | add _ _ _ _ _ _ _ _ i j =>
    obtain ⟨_, _, u⟩ := i
    obtain ⟨_, _, v⟩ := j
    obtain ⟨_, w⟩ := IT.add_dom L N hb _ u v
    exact ⟨_, _, w⟩
  | theta hd _ ih =>
    obtain ⟨_, _, u⟩ := ih
    exact ⟨_, _, .theta hd u⟩

include L M in
private theorem lower_le {B : ℕ → Ordinal.{0}} (N : Ladder B) (e : A 0 = B 0)
    (ha : A 0 < oneInf Ω) {n m x y z} (h : IT Ω A n x y) (g : IT Ω B m x z)
    (hx : x < Ω 2) : y ≤ z := by
  have hb := e.symm.trans_lt ha
  induction y using WellFoundedLT.induction generalizing n m x z with
  | _ y ih =>
    by_contra! lt
    have hy := ((h.facts L M ha).2.2.1 1).1 hx
    have ht := (TLim_zero_iff_lt_oneInf M hy).1 (h.facts L M ha).2.1
    obtain ⟨_, u, hu⟩ := IT.surj L M ha ((TLim_zero_iff_lt_oneInf M (lt.trans hy)).2 (lt.trans ht))
    obtain ⟨_, v, hv⟩ := retarget L N e ha hu
    have hux := (hu.lt_iff L M ha h).2 lt
    exact ((hv.lt_iff L N hb g).1 hux).not_ge (ih z lt hu hv (hux.trans hx))

include L M in
/-- Lemma 2.46(a), upper estimate, independent of the higher cardinals. -/
theorem iotaT_argD_lt_alphaPlus {α : Ordinal.{0}} (e : A 0 = α) (ht : IsTheta0 Ω α)
    (hne : argD Ω α ≠ 0) : iotaT Ω A (argD Ω α) < alphaPlus Ω α := by
  subst α
  let B : ℕ → Ordinal.{0} := fun i => match i with | 0 => A 0 | j+1 => Ω (j+1)
  have N : Ladder B := by
    refine ⟨M.zero_pos, M.principal_zero, L.card_ord, L.regular, L.aleph0_lt, ?_⟩
    rintro (_|j)
    · exact Cardinal.lt_ord.mp (by rw [show B 1 = Ω 1 from rfl, L.card_ord 0]; exact ht.2.2.2)
    · exact L.card_lt (j+1)
  have ha := (TLim_zero_iff_lt_oneInf L ht.2.2.2).1 ht.1
  obtain ⟨_, _, h⟩ := IT.total L M ha ht.2.2.1 (argD_mem_TRestr L ht)
  obtain ⟨_, _, g⟩ := retarget (A := A) L N rfl ha h
  have hh := shift_bound L N (fun _ => rfl) ht hne
  rw [iotaT_eq L N ha g] at hh
  rw [iotaT_eq L M ha h]
  exact (lower_le L M N rfl ha h g ((Ordinal.mul_div_le _ _).trans_lt
    ((dom0_iff L).1 (ht.spec L).1).2)).trans_lt hh

include L M in
/-- Lemma 2.48(b). -/
theorem lambdaOp_lt_alphaPlus' {α : Ordinal.{0}} (e : A 0 = α) (ht : IsTheta0 Ω α) :
    lambdaOp Ω A α < alphaPlus Ω α :=
  lambdaOp_lt_alphaPlus L ht (iotaT_argD_lt_alphaPlus L M e ht)

include L in
private theorem reassemble (x : Ordinal.{0}) (h : ∀ e, Summand e x → TLim Ω 0 (ω ^ e)) :
    TLim Ω 0 x := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    by_cases h0 : x = 0
    · rw [h0]; exact .lowΩ (L.pos 0)
    have hs := lastSplit_spec h0
    have ha := ih _ hs.lt fun e he => h e (hs.summand he)
    obtain ⟨g, hg⟩ := principal_eq_opow hs.2.1 hs.2.2.1
    have hp := h g (by rw [hs.1, ← hg]; exact summand_add_opow _ g)
    rw [hg] at hp
    rw [hs.1]; exact .add ha hp

include L in
private theorem recover {x} (ht : TLim Ω 1 x) :
    starLim Ω 0 x < oneInf Ω → TLim Ω 0 x := by
  suffices ∀ e, Summand e x → starLim Ω 0 (ω ^ e) < oneInf Ω → TLim Ω 0 (ω ^ e) by
    intro hs
    exact reassemble L x fun e he => this e he ((starLim_le_of_summands L ht fun f hf => by
      rw [eq_of_summand_opow hf]; exact he).trans_lt hs)
  induction ht with
  | lowΩ hx =>
    intro e he hs
    have h1 := (summand_le he).trans_lt hx
    apply (TLim_zero_iff_lt_oneInf L h1).2
    rcases lt_or_ge (ω ^ e) (Ω 0) with hl | hg
    · exact (TLim_zero_iff_lt_oneInf L h1).1 (.lowΩ hl)
    exact ((starLim_isGreatest_P (m := 0) L (.lowΩ h1)).2 (Or.inr
      ⟨.refl, isPrincipal_add_omega0_opow e, hg, h1⟩)).trans_lt hs
  | add _ _ i j =>
    intro e he hs
    exact (summand_add he).elim (fun hh => i e hh hs) (fun hh => j e hh hs)
  | @high k z hk hz ht ih =>
    intro e he hs
    rw [summand_principal (thetaLim_principal L _ _) he] at hs ⊢
    have hd := (lt_thetaLimSup_iff_TLim (k := k) L).2 ⟨TLim_mono L ht _ (by omega), hz⟩
    have hle : starLim Ω 0 z ≤ starLim Ω 0 (thetaLim Ω k z) :=
      starLim_mono L ht (.high hk hz ht) fun _ h => ⟨.app hk hd h.1, h.2⟩
    exact .high (Nat.zero_le k) hz (reassemble L z fun f hf => ih f hf
      ((starLim_le_of_summands L ht fun g hg => by rw [eq_of_summand_opow hg]; exact hf).trans_lt
        (hle.trans_lt hs)))

private theorem move_one (s : ∀ i, A (i+1) = Ω (i+1)) {x} (h : TLim Ω 1 x) : TLim A 1 x := by
  induction h with
  | lowΩ h => exact .lowΩ (by rwa [s 0])
  | add _ _ i j => exact .add i j
  | @high k z hk hz _ ih =>
    cases k with
    | zero => omega
    | succ k => rw [highLim s]; exact .high hk (by rwa [s]) ih

include L M in
private theorem restrict_move (s : ∀ i, A (i+1) = Ω (i+1)) {b x}
    (hb : Ω 0 ≤ b) (hi : b < oneInf A) (h : TRestr Ω b x) : TRestr A b x := by
  have ht := TLim_mono L h.1 1 (by decide)
  have hu := move_one s ht
  have hs := star_move_aux M L (fun i => (s i).symm) hu ht hb h.2
  exact ⟨recover M hu (hs.trans hi), hs⟩

include L M in
private theorem plus_inf (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) :
    alphaPlus Ω (A 0) < oneInf Ω ∧ alphaPlus Ω (A 0) < oneInf A := by
  constructor
  · have hd := (lt_alphaPlus L ht).2
    have h1 := (TLim_zero_iff_lt_oneInf L ht.2.2.2).1 ht.1
    have ho := one_lt_of_opow_self (eps_of_argD_ne_zero L ht hne).1
    have t1 := (TLim_zero_iff_lt_oneInf L (ho.trans ht.2.2.2)).2 (ho.trans h1)
    exact (TLim_zero_iff_lt_oneInf L (thetaLim_lt L hd)).1
      (.high le_rfl ((dom0_iff L).1 hd).2 (.add (ht.spec L).2.1 t1))
  · rw [alphaPlus_eq_thetaLim_alpha L M s rfl ht hne]
    obtain ⟨dt, dd⟩ := delta_data L M s ht
    rw [highSup s 0] at dd
    exact (TLim_zero_iff_lt_oneInf M (thetaLim_lt M dd)).1
      (.high le_rfl ((dom0_iff M).1 dd).2 dt)

include L M in
theorem TRestr_trans (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) (x : Ordinal.{0}) :
    TRestr Ω (alphaPlus Ω (A 0)) x ↔ TRestr A (alphaPlus Ω (A 0)) x := by
  obtain ⟨hi, hj⟩ := plus_inf L M s ht hne
  have h := (lt_alphaPlus L ht).1.le
  exact ⟨restrict_move L M s (ht.2.2.1.trans h) hj,
    restrict_move M L (fun i => (s i).symm) h hi⟩

include L M in
theorem theta_trans (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) {β : Ordinal.{0}} (lo : A 0 < β)
    (hi : β < alphaPlus Ω (A 0)) (hp : IsPrincipal (· + ·) β) :
    IsTheta0 Ω β ∧ IsTheta0 A β := by
  obtain ⟨h, g⟩ := plus_inf L M s ht hne
  have i := hi.trans h
  have j := hi.trans g
  have u := i.trans (oneInf_lt L)
  have v := j.trans (oneInf_lt M)
  exact ⟨⟨(TLim_zero_iff_lt_oneInf L u).2 i, hp, ht.2.2.1.trans lo.le, u⟩,
    (TLim_zero_iff_lt_oneInf M v).2 j, hp, lo.le, v⟩

include L M in
private theorem level_le (s : ∀ i, A (i+1) = Ω (i+1)) {β : Ordinal.{0}}
    (h : IsTheta0 Ω β) (g : IsTheta0 A β) (lo : A 0 < β) : argD Ω β ≤ argD A β := by
  by_contra! lt
  obtain ⟨hd, _, he⟩ := h.spec L
  obtain ⟨gd, gt, ge⟩ := g.spec M
  have gy := gd
  rw [← highSup s 0] at gy
  have lt' : lvl Ω 0 (arg0 A β) < lvl Ω 0 (arg0 Ω β) := by
    unfold argD lvl at lt; rw [s 0] at lt; exact lt
  have ha := lo.trans h.2.2.2
  have hl := (push_lt L ha lt').trans_le (Ordinal.mul_div_le _ _)
  have hh := push_bound L M s ha (.inr le_rfl) _ gy gt
  rw [ge] at hh
  have sg := starLim_lt_thetaLim (m := 0) M gd
  rw [ge] at sg
  have hs := push_star L gy h.2.1 h.2.2.2 h.2.2.1 lo (star_move L M s gy lo.le sg)
  apply hh.not_gt
  exact ((thetaLim_lt_thetaLim_iff L (hl.trans hd) hd).2
    (.inl ⟨hl, hs.trans_eq he.symm⟩)).trans_eq he

include L M in
theorem argD_trans (s : ∀ i, A (i+1) = Ω (i+1)) {β : Ordinal.{0}}
    (h : IsTheta0 Ω β) (g : IsTheta0 A β) (lo : Ω 0 < β) (lo' : A 0 < β) :
    argD Ω β = argD A β :=
  le_antisymm (level_le L M s h g lo') (level_le M L (fun i => (s i).symm) g h lo)

private theorem it_move (s : ∀ i, A (i+1) = Ω (i+1)) {B : ℕ → Ordinal.{0}}
    {n x y} (h : IT Ω B n x y) : IT A B n x y := by
  induction h with
  | par h => exact .par h
  | add a b c d e _ _ f i j => exact .add a b c d e i j f
  | @theta n k z w hd _ ih =>
    rw [highLim s]; rw [highSup s (k+1)] at hd
    exact .theta hd ih

include L in
private theorem tail_data {β d r} (h : IsTheta0 Ω β) (e : argD Ω β = d)
    (hr : r ≤ argE Ω β) : d + r < thetaLimSup Ω 1 ∧
    IsTheta0 Ω (thetaLim Ω 0 (d+r)) ∧ argD Ω (thetaLim Ω 0 (d+r)) = d ∧
    argE Ω (thetaLim Ω 0 (d+r)) = r ∧
    (r < argE Ω β → thetaLim Ω 0 (d+r) < β) ∧ (r = argE Ω β → thetaLim Ω 0 (d+r) = β) := by
  subst d
  obtain ⟨hd, _, he⟩ := h.spec L
  rw [← argD_add_argE β] at hd he
  have dv : Ω 1 ∣ argD Ω β := lvl_dvd 0 _
  have hl := argE_lt_self L h
  have h1 := hl.trans h.2.2.2
  have hrd := dom0_le L dv h1 hd hr
  have ht := (TLim_zero_iff_lt_oneInf L (hr.trans_lt h1)).2
    ((hr.trans_lt hl).trans ((TLim_zero_iff_lt_oneInf L h.2.2.2).1 h.1))
  refine ⟨hrd, ⟨.high le_rfl ((dom0_iff L).1 hrd).2 (.add (argD_mem_TRestr L h).1 ht),
    thetaLim_principal L _ _, Omega_le_thetaLim L _ _, thetaLim_lt L hrd⟩, ?_, ?_,
    fun lt => (thetaLim_add_lt L dv lt h1 hd).trans_eq he, fun eq => by rw [eq, he]⟩
  · unfold argD at hrd ⊢; rw [arg0_thetaLim L hrd]; exact (lvl_split0 L dv (hr.trans_lt h1)).1
  · unfold argE; rw [arg0_thetaLim L hrd]; exact (lvl_split0 L dv (hr.trans_lt h1)).2

include L in
private theorem tail_lt {β γ} (h : IsTheta0 Ω β) (g : IsTheta0 Ω γ)
    (e : argD Ω γ = argD Ω β) (lt : γ < β) : argE Ω γ < argE Ω β := by
  by_contra! le
  have hh := (tail_data L g e le).2.2.2.2
  have he : thetaLim Ω 0 (argD Ω β + argE Ω β) = β := by rw [argD_add_argE, (h.spec L).2.2]
  rcases le.eq_or_lt with eq | l
  · exact lt.ne ((hh.2 eq).symm.trans he)
  · exact lt.not_ge (he.ge.trans (hh.1 l).le)

include L M in
private theorem delta_lt (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) {β} (g : IsTheta0 A β) (lo : A 0 < β)
    (hi : β < alphaPlus Ω (A 0)) : argD A β < argD Ω (A 0) := by
  have dd := (delta_data L M s ht).2
  rw [highSup s 0] at dd
  have hs := star_move M L (fun i => (s i).symm) dd ht.2.2.1 (argD_mem_TRestr L ht).2
  rw [alphaPlus_eq_thetaLim_alpha L M s rfl ht hne, ← (g.spec M).2.2] at hi
  rcases (thetaLim_lt_thetaLim_iff M (g.spec M).1 dd).1 hi with hh | hh
  · exact (Ordinal.mul_div_le _ _).trans_lt hh.1
  · rw [(g.spec M).2.2] at hh; exact absurd (hh.trans_lt hs) lo.not_gt

include L in
private theorem cut_low {α d : Ordinal.{0}} (ht : IsTheta0 Ω α) (hd : d < argD Ω α)
    (dv : Ω 1 ∣ d) (h0 : thetaLim Ω 0 (d+0) < α) {r} (hr : r < α) :
    thetaLim Ω 0 (d+r) < α := by
  have hdd := hd.trans_le (Ordinal.mul_div_le _ _)
  have hdom := hdd.trans (ht.spec L).1
  rw [add_zero] at h0
  have hs := (starLim_lt_thetaLim (m := 0) L hdom).trans h0
  have h1 := hr.trans ht.2.2.2
  have he := (lvl_split0 L dv h1).1
  have hl : d+r < arg0 Ω α := by
    by_contra! h
    exact hd.not_ge ((lvl_mono h).trans_eq he)
  have hst := (starLim_add_le (m := 0) L ((dom0_iff L).1 hdom).1 (.lowΩ h1)).trans_lt
    (max_lt hs ((starLim_le_self L (.lowΩ h1) h1).trans_lt hr))
  obtain ⟨ha, _, eq⟩ := ht.spec L
  exact ((thetaLim_lt_thetaLim_iff L (hl.trans ha) ha).2
    (.inl ⟨hl, hst.trans_eq eq.symm⟩)).trans_eq eq

include L M in
private theorem rank_eq (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) {d c : Ordinal.{0}} (dn : d ≠ 0)
    (cut : ∀ r, d+r < thetaLimSup Ω 1 → r < Ω 1 →
      (A 0 < thetaLim Ω 0 (d+r) ↔ c ≤ r)) {β} (h : IsTheta0 Ω β) (g : IsTheta0 A β)
    (lo : A 0 < β) (hi : β < alphaPlus Ω (A 0)) (e : argD Ω β = d) (f : argD A β = d) :
    argE Ω β = c + argE A β := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    have recu : ∀ γ, A 0 < γ → γ < β → IsPrincipal (· + ·) γ →
        argD Ω γ = argD A γ ∧ IsTheta0 Ω γ ∧ IsTheta0 A γ := by
      intro γ l u p
      obtain ⟨h', g'⟩ := theta_trans L M s ht hne l (u.trans hi) p
      exact ⟨argD_trans L M s h' g' (ht.2.2.1.trans_lt l) l, h', g'⟩
    have h1 := (argE_lt_self L h).trans h.2.2.2
    apply le_antisymm
    · by_contra! lt
      obtain ⟨hd, t, de, er, hl, _⟩ := tail_data L h e lt.le
      have l := (cut _ hd (lt.trans h1)).2 le_self_add
      have u := hl lt
      obtain ⟨ee, _, t'⟩ := recu _ l u t.2.1
      have df := ee.symm.trans de
      have hh := ih _ u t t' l (u.trans hi) de df
      have ll := tail_lt M g t' (df.trans f.symm) u
      exact (add_lt_add_right ll c).ne (hh.symm.trans er)
    · have hc : c ≤ argE Ω β := by
        obtain ⟨hd, _, _, _, _, eq⟩ := tail_data L h e le_rfl
        exact (cut _ hd h1).1 (lo.trans_eq (eq rfl).symm)
      by_contra! lt
      have lr := (add_lt_add_iff_left c).mp
        ((Ordinal.add_sub_cancel_of_le hc).trans_lt lt)
      obtain ⟨_, t, df, er, hl, _⟩ := tail_data M g f lr.le
      have u := hl lr
      have l := (eps_of_argD_ne_zero M t (by rwa [df])).2
      obtain ⟨ee, t', _⟩ := recu _ l u t.2.1
      have de := ee.trans df
      have hh := ih _ u t' t l (u.trans hi) de df
      rw [er, Ordinal.add_sub_cancel_of_le hc] at hh
      exact (tail_lt L h t' (de.trans e.symm) u).ne hh

include L M in
private theorem cut_exists (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) {β} (h : IsTheta0 Ω β) (g : IsTheta0 A β)
    (lo : A 0 < β) (hi : β < alphaPlus Ω (A 0)) :
    ∃ c, (c = 0 ∨ c = A 0) ∧ (∀ r < c, thetaLim Ω 0 (argD Ω β+r) < A 0) ∧
      ∀ r, argD Ω β+r < thetaLimSup Ω 1 → r < Ω 1 →
        (A 0 < thetaLim Ω 0 (argD Ω β+r) ↔ c ≤ r) := by
  have hd := (argD_trans L M s h g (ht.2.2.1.trans_lt lo) lo).trans_lt
    (delta_lt L M s ht hne g lo hi)
  have dv : Ω 1 ∣ argD Ω β := lvl_dvd 0 _
  rcases lt_or_ge (thetaLim Ω 0 (argD Ω β + 0)) (A 0) with lt | le
  · refine ⟨A 0, .inr rfl, fun _ r => cut_low L ht hd dv lt r, ?_⟩
    intro r dr hr
    refine ⟨fun hh => le_of_not_gt fun hlt => hh.not_gt (cut_low L ht hd dv lt hlt), ?_⟩
    intro hh
    have hmod := mod_lt_thetaLim0 L dr
    rw [(lvl_split0 L dv hr).2] at hmod
    exact hh.trans_lt hmod
  · have neq : thetaLim Ω 0 (argD Ω β + 0) ≠ A 0 := by
      intro eq
      have dz := (tail_data L h rfl zero_le).1
      have he := (thetaLim_inj L dz (ht.spec L).1 (eq.trans (ht.spec L).2.2.symm)).2
      rw [add_zero] at he
      exact hd.not_ge ((Ordinal.mul_div_le _ _).trans_eq he.symm)
    exact ⟨0, .inl rfl, fun _ hr => absurd hr (not_lt.mpr zero_le), fun r dr hr =>
      iff_of_true ((lt_of_le_of_ne' le neq).trans_le (thetaLim_add_le L dv zero_le hr dr)) zero_le⟩

include L M in
/-- Exact tail correspondence at a nonzero common level, including every earlier rank. -/
theorem tail_trans (s : ∀ i, A (i+1) = Ω (i+1)) (ht : IsTheta0 Ω (A 0))
    (hne : argD Ω (A 0) ≠ 0) {β} (lo : A 0 < β) (hi : β < alphaPlus Ω (A 0))
    (hp : IsPrincipal (· + ·) β) (dn : argD Ω β ≠ 0) :
    ∃ c, (c = 0 ∨ c = A 0) ∧ (∀ r < c, thetaLim Ω 0 (argD Ω β+r) < A 0) ∧
      argE Ω β = c + argE A β ∧ ∀ r ≤ argE A β,
      thetaLim Ω 0 (argD Ω β + (c+r)) = thetaLim A 0 (argD A β + r) := by
  obtain ⟨h, g⟩ := theta_trans L M s ht hne lo hi hp
  have de := argD_trans L M s h g (ht.2.2.1.trans_lt lo) lo
  obtain ⟨c, hc, low, cut⟩ := cut_exists L M s ht hne h g lo hi
  refine ⟨c, hc, low, rank_eq L M s ht hne dn cut h g lo hi rfl de.symm, ?_⟩
  intro r hr
  obtain ⟨_, t, df, er, ul, ue⟩ := tail_data M g rfl hr
  have l := (eps_of_argD_ne_zero M t (by rwa [df, ← de])).2
  have u := (hr.eq_or_lt.elim (fun e => (ue e).le) (fun a => (ul a).le)).trans_lt hi
  have t' := (theta_trans L M s ht hne l u t.2.1).1
  have eq := ((argD_trans L M s t' t (ht.2.2.1.trans_lt l) l).trans df).trans de.symm
  have hh := rank_eq L M s ht hne dn cut t' t l u eq (df.trans de.symm)
  rw [er] at hh
  have res := (t'.spec L).2.2
  rw [← argD_add_argE, eq, hh] at res
  exact res

private theorem absorb {c p x : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hc : c < p)
    (hx : p ≤ x) : c + x = x := by
  calc
    c + x = c + (p + (x-p)) := by rw [Ordinal.add_sub_cancel_of_le hx]
    _ = x := by rw [← add_assoc, hp.add_eq_right hc, Ordinal.add_sub_cancel_of_le hx]

include M in
private theorem sup_tail {β c r} (g : IsTheta0 A β) (dn : argD A β ≠ 0)
    (hc : c = 0 ∨ c = A 0) (low : ∀ u < c, thetaLim Ω 0 (argD Ω β+u) < A 0)
    (eq : ∀ u ≤ argE A β, thetaLim Ω 0 (argD Ω β + (c+u)) = thetaLim A 0 (argD A β + u))
    (hr : r ≤ argE A β) : IsSupPt Ω (argD Ω β) (c+r) ↔ IsSupPt A (argD A β) r := by
  obtain ⟨_, t, df, _⟩ := tail_data M g rfl zero_le
  have l := (eps_of_argD_ne_zero M t (by rwa [df])).2
  have hcp := (hc.elim (fun e => e.le.trans zero_le) (·.le)).trans_lt l
  constructor
  · intro h u hu
    have h0 := h _ (add_lt_add_right (zero_le.trans_lt hu) c)
    rw [eq 0 zero_le] at h0
    have er : r = c+r := add_left_cancel (absorb t.2.1 hcp h0).symm
    have hh := h _ (add_lt_add_right hu c)
    rw [eq u (hu.le.trans hr)] at hh
    exact hh.trans_eq er.symm
  · intro h u hu
    rcases lt_or_ge u c with lt | ge
    · have he : c = A 0 := hc.resolve_left (fun e => lt.not_ge (e.le.trans zero_le))
      exact (low u lt).le.trans (he.ge.trans le_self_add)
    · rw [← Ordinal.add_sub_cancel_of_le ge] at hu ⊢
      have lt := (add_lt_add_iff_left c).mp hu
      rw [eq _ (lt.le.trans hr)]
      exact (h _ lt).trans le_add_self

include L M in
theorem zetaDeg_trans (s : ∀ i, A (i+1) = Ω (i+1)) (hτ : ω ^ Ω 0 = Ω 0)
    (ht : IsTheta0 Ω (A 0)) (hne : argD Ω (A 0) ≠ 0) {β} (lo : A 0 < β)
    (hi : β < alphaPlus Ω (A 0)) (hp : IsPrincipal (· + ·) β) :
    zetaDeg Ω β = zetaDeg A β := by
  obtain ⟨h, g⟩ := theta_trans L M s ht hne lo hi hp
  have l := ht.2.2.1.trans_lt lo
  have de := argD_trans L M s h g l lo
  by_cases dn : argD Ω β = 0
  · obtain ⟨e, he⟩ := principal_eq_opow hp ((M.pos 0).trans lo).ne'
    have lt : e < ω ^ e := by
      by_contra! le
      have ee : ω ^ β = β := by
        have hEq : ω ^ e = e := le_antisymm le (right_le_opow e one_lt_omega0)
        rw [← he, hEq]
        exact hEq
      obtain ⟨hd, _, eq⟩ := h.spec L
      rw [← argD_add_argE] at hd eq
      have hh := thetaLim_epsilon_iff_Delta (m := 0) L (lvl_dvd 0 _) (mod_lt _ (L.pos 1).ne') hd
      change ω ^ thetaLim Ω 0 (argD Ω β + argE Ω β) = thetaLim Ω 0 (argD Ω β + argE Ω β) ∧
          Ω 0 < thetaLim Ω 0 (argD Ω β + argE Ω β) ↔ 0 < argD Ω β at hh
      rw [eq] at hh
      exact (hh.1 ⟨ee, l⟩).ne' dn
    rw [← he] at l lo hi ⊢
    obtain ⟨i, j⟩ := plus_inf L M s ht hne
    rw [lemma_2_51_zeta L hτ lt l (hi.trans i),
      lemma_2_51_zeta M (eps_of_argD_ne_zero L ht hne).1 lt lo (hi.trans j)]
  · obtain ⟨c, hc, low, er, eq⟩ := tail_trans L M s ht hne lo hi hp dn
    have hh := sup_tail M g (by rwa [← de]) hc low eq le_rfl
    unfold zetaDeg
    classical
    rw [er, if_congr hh rfl rfl]
    split
    · rfl
    · rename_i hnot
      exact logend_add (fun e => hnot (fun u hu => absurd hu (not_lt.mpr (e.le.trans zero_le))))

include L M in
/-- Lemma 2.48(d), with the same ladder for the common target β. -/
theorem lambdaOp_trans (s : ∀ i, A (i+1) = Ω (i+1)) (hτ : ω ^ Ω 0 = Ω 0)
    (ht : IsTheta0 Ω (A 0)) (hne : argD Ω (A 0) ≠ 0) {β} (lo : A 0 < β)
    (hi : β < alphaPlus Ω (A 0)) (hp : IsPrincipal (· + ·) β)
    {B : ℕ → Ordinal.{0}} (N : Ladder B) (e : B 0 = β) :
    lambdaOp Ω B β = lambdaOp A B β := by
  subst β
  obtain ⟨h, g⟩ := theta_trans L M s ht hne lo hi hp
  have de := argD_trans L M s h g (ht.2.2.1.trans_lt lo) lo
  obtain ⟨i, j⟩ := plus_inf L M s ht hne
  obtain ⟨_, _, u⟩ := IT.total L N (hi.trans i) h.2.2.1 (argD_mem_TRestr L h)
  unfold lambdaOp
  rw [zetaDeg_trans L M s hτ ht hne lo hi hp, ← de, iotaT_eq L N (hi.trans i) u,
    iotaT_eq M N (hi.trans j) (it_move s u)]

#print axioms alphaPlus_eq_thetaLim_alpha
#print axioms iotaT_argD_lt_alphaPlus
#print axioms lambdaOp_lt_alphaPlus'
#print axioms TRestr_trans
#print axioms theta_trans
#print axioms argD_trans
#print axioms tail_trans
#print axioms zetaDeg_trans
#print axioms lambdaOp_trans

end LogicUnity.CrossRepo.Wilken2021

