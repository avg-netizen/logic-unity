import LogicUnity.CrossRepo.RoadWeakBaseFnfTree
import LogicUnity.CrossRepo.RoadWeakBaseRcmWord
import LogicUnity.CrossRepo.RoadWeakBaseRstCov

/-!
# WEAK BASE: the number of rows of the tape of a notation below ε₀, in every model of RCA₀

* `lw a`: the length of the word of the notation a. `lw_om`: ω^e·(k+1) + r has the length (k+1)·(1 + lw e) + lw r. **`lw_ns`**: the length of the natural sum is the sum of the lengths.
* **`lw_tO`**: the length for the notation of a closed tree T is at most the weight of T.
* `eT a`: the tape Stem ++ R₀(epsS a). **`leng_eT`**: it has c₀ + lw a rows, where c₀ is the number of rows for a = 0. `rcg_eT`: it is recognized. `clt_eT`: the order of these tapes is the order of the notations.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The length of the word -/

/-- **The length of the word of a.** -/
noncomputable def lw (a : 𝔐.N) : 𝔐.N := leng (pwW a)
theorem fn_lw : Fn fun v : Fin 1 → 𝔐.N => lw (v 0) := by unfold lw; rdd [fn_leng.app1, fn_pwW.app1]
section
variable {a b d e k r w : 𝔐.N}
theorem wl_pwW (h : NF a) : Skl.Wl (pwW a) := (Skl.pwW_spec h).1.1
theorem leng_join (d : 𝔐.N) (hb : Skl.Wl b) : leng (wjoin d a b) = leng a + leng b := by rw [wjoin, Skl.leng_app, (Skl.wsh_spec _ _ hb).2.1]
theorem leng_cps (hw : Skl.Wl w) (k : 𝔐.N) : leng (cps w k) = k * leng w := by
  refine strong1 (R := fun k => leng (cps w k) = k * leng w) (by rdd [fn_leng.app1, fn_cps.app2, Fn.mul]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [cps_zero, leng_nil, MulZeroClass.zero_mul]
  · rw [cps_succ, leng_join _ hw, ih k (lt_succ_self k)]; ring
@[simp] theorem lw_zero : lw (0 : 𝔐.N) = 0 := by rw [lw, pwW_zero, leng_nil]
theorem lw_om (he : NF e) (hr : NF r) (k : 𝔐.N) : lw (om e k r) = (k + 1) * (1 + lw e) + lw r := by
  have w := Skl.whi_spec (wl_pwW he)
  rw [lw, pwW_om, leng_join _ (wl_pwW hr), leng_cps (Skl.wl_cons.mpr w.1), leng_cons, w.2.1, add_comm (leng _) 1]; rfl
theorem lw_w (he : NF e) : lw (om e 0 0) = lw e + 1 := by rw [lw_om he nf_zero, lw_zero]; ring
theorem lw_one : lw (one' : 𝔐.N) = 1 := by rw [one', lw_w nf_zero, lw_zero, _root_.zero_add]
/-- **The length is additive for the natural sum.** -/
theorem lw_ns (h : NF a) (k : NF b) : lw (ns a b) = lw a + lw b := by
  revert h k
  refine ind_sum2 (R := fun a b => NF a → NF b → lw (ns a b) = lw a + lw b) (by odd [sig_nf.ap1, fn_ns.app2, fn_lw.app1]) (fun a b ih h k => ?_) a b
  rcases nf_iff.mp h with rfl | ⟨p, h1, h2, h3⟩
  · rw [ns_zl, lw_zero, _root_.zero_add]
  rcases nf_iff.mp k with rfl | ⟨q, k1, k2, k3⟩
  · rw [ns_zr, lw_zero, _root_.add_zero]
  have a0 : a ≠ 0 := by rw [p]; exact om_ne _ _ _
  have b0 : b ≠ 0 := by rw [q]; exact om_ne _ _ _
  have i1 := ih _ _ (add_lt_add_right (re_lt b0) a) h k2
  have i2 := ih _ _ (add_lt_add (re_lt a0) (re_lt b0)) h2 k2
  have i3 := ih _ _ (add_lt_add_left (re_lt a0) b) h2 k
  have la : lw a = (co a + 1) * (1 + lw (ex a)) + lw (re a) := by conv_lhs => rw [p]
                                                                  exact lw_om h1 h2 _
  have lb : lw b = (co b + 1) * (1 + lw (ex b)) + lw (re b) := by conv_lhs => rw [q]
                                                                  exact lw_om k1 k2 _
  have e : ns a b = sel (cN (ex a) (ex b)) (om (ex b) (co b) (ns a (re b))) (om (ex a) (co a + co b + 1) (ns (re a) (re b))) (om (ex a) (co a) (ns (re a) b)) := by
    conv_lhs => rw [p, q, ns_om, ← p, ← q]
  rw [e]
  rcases c : cN (ex a) (ex b) with _ | _ | _ <;> simp only [sel_lt, sel_eq, sel_gt]
  · rw [lw_om k1 (nf_ns h k2), i1, lb]; ring
  · rw [lw_om h1 (nf_ns h2 k2), i2, la, lb, ← eq_of_cN h1 k1 c]; ring
  · rw [lw_om h1 (nf_ns h2 k), i3, la]; ring
end

/-! ### The notation of a tree -/

theorem dn_gt (j : ℕ) (a b c d e : 𝔐.N) : d + e + 1 ≤ dn j a b c d e := by
  have p (x y : 𝔐.N) : x + y + 1 ≤ cons x y := by
    refine add_le_add_left (?_ : x + y ≤ pair x y) 1
    unfold pair
    rcases zero_or_succ (x + y) with h | ⟨z, h⟩
    · rw [h]; exact zero_le
    · rw [h]; exact (le_iff _ _).mpr ⟨z * (z + 1) + x, by ring⟩
  have s (x y : 𝔐.N) : y ≤ cons x y := le_add_self.trans (cons_ge x y)
  exact (p d e).trans ((s c _).trans ((s b _).trans ((s a _).trans (s (L j) _))))
/-- The length for a derivation is at most its code. -/
theorem lw_dO (d : 𝔐.N) : Der d → lw (dO d) ≤ d := by
  refine strong1 (R := fun d => Der d → lw (dO d) ≤ d) (by gdd [sig_der.ap1, fn_dO.app1, fn_lw.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have one {e x : 𝔐.N} (he : Der e) (i : lw (dO e) ≤ e) (l : e + 0 + 1 ≤ x) : lw (ns (dO e) one') ≤ x := by
    rw [lw_ns (nf_dO e he).1 nf_one', lw_one]; rw [_root_.add_zero] at l; exact (add_le_add_left i 1).trans l
  have two {e f x : 𝔐.N} (he : Der e) (hf : Der f) (i : lw (dO e) ≤ e) (j : lw (dO f) ≤ f) (l : e + f + 1 ≤ x) : lw (ns (dO e) (dO f)) + 1 ≤ x := by
    rw [lw_ns (nf_dO e he).1 (nf_dO f hf).1]; exact (add_le_add_left (add_le_add i j) 1).trans l
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax, lw_one]; exact le_add_self.trans (dn_gt _ _ _ _ _ _)
  · have g := (der_or.mp h).2.2; rw [dO_or]; exact one g (i4 g) (dn_gt _ _ _ _ _ _)
  · obtain ⟨-, g, g'⟩ := der_and.mp h
    rw [dO_and, lw_ns (nf_ns (nf_dO e g).1 (nf_dO f g').1) nf_one', lw_one]; exact two g g' (i4 g) (i5 g') (dn_gt _ _ _ _ _ _)
  · have g := (der_ex.mp h).2.2; rw [dO_exi]; exact one g (i4 g) (dn_gt _ _ _ _ _ _)
  · have g := (der_all.mp h).2.1; rw [dO_all]; exact one g (i4 g) (dn_gt _ _ _ _ _ _)
  · obtain ⟨-, -, g, g', -⟩ := der_ind.mp h
    rw [dO_ind, lw_w (nf_ns (nf_dO e g).1 (nf_dO f g').1)]; exact two g g' (i4 g) (i5 g') (dn_gt _ _ _ _ _ _)
  · obtain ⟨-, g, g'⟩ := der_cut.mp h
    rw [dO_cut, lw_ns (nf_ns (nf_dO e g).1 (nf_dO f g').1) nf_one', lw_one]; exact two g g' (i4 g) (i5 g') (dn_gt _ _ _ _ _ _)
/-- **The length for a closed tree is at most its weight.** -/
theorem lw_tO (T : 𝔐.N) : Gd T → lw (tO T) ≤ wg T := by
  refine strong1 (R := fun T => Gd T → lw (tO T) ≤ wg T) (by gdd [sig_gd.ap1, fn_tO.app1, fn_lw.app1, fn_wg.app1]) (fun T ih h => ?_) T
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, U, V, rfl⟩
  · rw [tO_L, wg_L]; exact lw_dO d (gd_L.mp h)
  · have g := gd_R.mp h
    rw [tO_R, wg_R, lw_w (nf_tO _ g).1]; exact add_le_add_left (ih U (lt_R U) g) 1
  · obtain ⟨g, g'⟩ := gd_K.mp h
    rw [tO_K, wg_K, lw_ns (nf_tO _ g).1 (nf_tO _ g').1]; exact add_le_add (ih U (lt_K C U V).1 g) (ih V (lt_K C U V).2 g')

/-! ### The rows -/

/-- The word v of links (each letter is at least the number d of kids) has one row for each letter. -/
theorem leng_wr {L o d K v xs : 𝔐.N} (hv : Skl.Wl v) (h : ∀ r, r < leng v → d ≤ nth v r) : leng (wr (dat L o d K) xs v) = leng v := by
  refine strong2 (R := fun v xs => Skl.Wl v → (∀ r, r < leng v → d ≤ nth v r) → leng (wr (dat L o d K) xs v) = leng v)
    (by rdd [Skl.sig_wl.ap1, fn_leng.app1, fn_nth.app2, fn_wr.app3, fn_dat.app4]) (fun v ih xs hv h => ?_) v xs hv h
  by_cases v0 : v = 0
  · rw [v0, wr_nil]
  obtain ⟨-, hv'⟩ := hv.eq v0
  have lv := Skl.leng_ne v0
  have h0 := h 0 (by rw [lv]; exact (_root_.zero_le).trans_lt (lt_succ_self _))
  rw [Skl.nth_hd v0] at h0
  rw [Urd.wr_ne0 v0, Skl.leng_app, Urd.leng_link h0, lv, ih _ (tl_lt v0) _ hv' (fun r l => ?_), add_comm]
  have := h (r + 1) (by rw [lv]; exact add_lt_add_left l 1)
  rwa [Skl.nth_tl v0] at this

/-- **The tape of a notation.** -/
noncomputable def eT (a : 𝔐.N) : 𝔐.N := app stm (RR 0 (epsS a))
theorem fn_eT : Fn fun v : Fin 1 → 𝔐.N => eT (v 0) := by unfold eT; rdd [fn_app.app2, fn_RR.app2, fn_epsS.app1]
section
variable {a b : 𝔐.N}
/-- The source of a notation, written out: two seeds, one kid, the letter 0 and the word of a. -/
theorem epsS_eq (h : NF a) : epsS a = mov 0 0 (cons 0 0) (cons 0 (wtg 1 (pwW a))) := by
  have w := Skl.wtg_spec 1 (wl_pwW h)
  have m0 : mns (0 : 𝔐.N) 0 = 0 := by have := mns_add (le_refl (0 : 𝔐.N)); rwa [_root_.zero_add] at this
  have l1 : leng (tm (0 + 1) a (0 : 𝔐.N)) = 1 := by rw [tm, leng_cons, leng_nil, _root_.zero_add]
  rw [epsS, epsE, rea_mv, rea_seed, real_some, real_nil, rea_seed, digs_tm, digs_nil, m0, rais_zero, l1, wjoin, wsh_nil, dig, app_cons, show app (wtg 1 (pwW a)) 0 = _ from w.1]
/-- **The number of rows**: that for a = 0, and the length of the word of a. -/
theorem leng_eT (h : NF a) : leng (eT a) = leng (eT (0 : 𝔐.N)) + lw a := by
  have w := Skl.wtg_spec 1 (wl_pwW h)
  have k : leng (cons (0 : 𝔐.N) 0) = 1 := by rw [leng_cons, leng_nil, _root_.zero_add]
  have R (a : 𝔐.N) (h : NF a) : leng (RR 0 (epsS a)) = leng (RR 0 (epsS (0 : 𝔐.N))) + lw a := by
    have w := Skl.wtg_spec 1 (wl_pwW h)
    rw [epsS_eq h, epsS_eq nf_zero, RR_mov, RR_mov, mvR, mvR, k, wr_cons, wr_cons, pwW_zero, wtg_nil, wr_nil]
    simp only [Skl.leng_app, leng_nil]
    rw [leng_wr w.1 (fun r l => by rw [w.2.2 r (by rwa [w.2.1] at l)]; exact Skl.le_ltg _ _), w.2.1]
    simp only [lw, add_assoc, _root_.zero_add]
  rw [eT, eT, Skl.leng_app, Skl.leng_app, R a h, add_assoc]
/-- It is recognized. -/
theorem rcg_eT (h : NF a) : Rcg (eT a) := (Urd.parse_value (leg_eps h)).1
/-- It is a list. -/
theorem ls_eT (h : NF a) : Ls (eT a) := by unfold eT; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (leg_eps h) 0).1.1
/-- **The order of the tapes is the order of the notations.** -/
theorem clt_eT (h : NF a) (k : NF b) : cLt (eT a) (eT b) ↔ nLt a b := by
  rw [cLt_iff, sLt, eT, eT, (Urd.parse_value (leg_eps h)).2, (Urd.parse_value (leg_eps k)).2]
  exact sLt_eps h k
end
end LogicUnity.CrossRepo.WeakBase.Fnf
