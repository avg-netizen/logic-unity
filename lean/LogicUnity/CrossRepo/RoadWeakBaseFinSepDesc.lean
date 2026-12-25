import LogicUnity.CrossRepo.RoadWeakBaseFinSepTree
import LogicUnity.CrossRepo.RoadWeakBaseTibCDesc
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen

/-!
# WEAK BASE, transfinite induction along all canonical codes with heights in M: the sizes of the heights, in every model of RCA₀

* `lz x`, `si u`: the number of symbols of the term over c, g, h, f of a sum of atoms of M, of an expression in M (`Swo.LM`, `Swo.QM`). **`lz_vs`**: additive for the natural sum.
* **`sy_jj`**: the image in M of an expression has at most 14 times as many symbols as the expression. **`lz_ix`**: so the height of the number n + 1 has at most 14·G(|n|) + 10 symbols, G(r) = 2^(4r²), |n| the number of rows of n.
* **`si_tO`**: if weight and numbers of a tree T are at most 2^(k^(i+1)), then its height has at most 2^(k'^(i+1)) symbols, k' = 24k².
* **`slow`**: slowing down a finite descent in M, as `Feq.slow` for the canonical expressions.
* **`dsc_of_ftm`**: the finite form of Kruskal's theorem for the terms over c, g, h, f excludes descents of heights with such sizes.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base lt_pw mx_zero)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 sy)
open LogicUnity.CrossRepo.WeakBase.WoK (QQ QS)
open LogicUnity.CrossRepo.WeakBase.Swo (QM LM Mo mo_mv mo_seed)
open LogicUnity.CrossRepo.WeakBase.Uni (Fou)
open LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase.Wob (at')
open LogicUnity.CrossRepo.WeakBase.Feq (G G_mono one_le_G le_wit cq fn_cq cq_zero cq_succ X fn_X X_a X_p X_q zz up_cmp)
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The number of symbols -/

/-- **The number of symbols of the term of the sum x of atoms of M.** -/
noncomputable def lz (x : 𝔐.N) : 𝔐.N := sy (LM x)
theorem fn_lz : Fn fun v : Fin 1 → 𝔐.N => lz (v 0) := by unfold lz; rdd [Ftm.fn_sy.app1, Swo.fn_LM.app1]
/-- The number of symbols of the term of an expression in M. -/
noncomputable def si (u : 𝔐.N) : 𝔐.N := sy (QM u)
theorem fn_si : Fn fun v : Fin 1 → 𝔐.N => si (v 0) := by unfold si; rdd [Ftm.fn_sy.app1, Swo.fn_QM.app1]
theorem sy_hh (x y : 𝔐.N) : sy (Ktc.hh x y) = 1 + sy x + sy y + 1 := by rw [Ktc.hh, Ftm.sy_def, lb_node, t1_node, t2_node, t3_node, if_pos rfl, if_neg fun h => three_ne.1 h.symm, Ftm.sy_cc]
theorem sy_z : sy (Swo.zz : 𝔐.N) = 2 := by rw [Swo.zz, Ftm.sy_gg, Ftm.sy_cc]; ring
theorem sy_s0 : sy (QM (0 : 𝔐.N)) = 2 := by rw [Swo.QM_seed, sy_z]
section
variable {Λ a b c d r x N u p q s k i Z T P Q C e : 𝔐.N}
theorem lz_zero : lz (0 : 𝔐.N) = 1 := by rw [lz, Swo.LM_nil, Ftm.sy_cc]
theorem lz_ne (h : x ≠ 0) : lz x = 1 + sy (QM (ato x)) + 1 + lz (tl x) := by rw [lz, Swo.LM_ne h, Ftm.sy_ff, Ftm.sy_cc]; rfl
theorem lz_pos (x : 𝔐.N) : 1 ≤ lz x := by
  by_cases h : x = 0
  · rw [h, lz_zero]
  · rw [lz_ne h]; exact (le_self_add.trans le_self_add).trans le_self_add
theorem lz_hd (b r : 𝔐.N) : lz (cons (hd b) r) = 1 + sy (QM (ato b)) + 1 + lz r := by
  rw [lz_ne (cons_ne _ _), show ato (cons (hd b) r) = ato b by simp [ato, op], tl_cons]
/-- **Additive for the natural sum.** -/
theorem lz_vs (a b : 𝔐.N) : lz (vs a b) + 1 = lz a + lz b := by
  classical
  refine ind_sum2 (R := fun a b => lz (vs a b) + 1 = lz a + lz b) (by odd [fn_vs.app2, fn_lz.app1]) (fun a b ih => ?_) a b
  by_cases a0 : a = 0
  · rw [a0, vs_zl, lz_zero]; ring
  by_cases b0 : b = 0
  · rw [b0, vs_zr, lz_zero]
  have e : vs a b = if cC (cons (hd a) 0) (cons (hd b) 0) = .lt then cons (hd b) (vs a (tl b)) else cons (hd a) (vs (tl a) b) := by
    conv_lhs => rw [vs, vs_ex.choose_spec.2, if_neg a0, if_neg b0]
    rfl
  rw [e]; split_ifs
  · rw [lz_hd, _root_.add_assoc, ih a (tl b) (add_lt_add_right (tl_lt b0) a), lz_ne b0]; ring
  · rw [lz_hd, _root_.add_assoc, ih (tl a) b (add_lt_add_left (tl_lt a0) b), lz_ne a0]; ring
theorem lz_tm (u e r : 𝔐.N) : lz (tm (u + 1) e r) = 1 + sy (QM u) + 1 + lz r := by rw [lz_ne (tm_ne _ _ _), ato_tm, pd_succ, tl_tm]
theorem lz_sg (u : 𝔐.N) : lz (sg u) = sy (QM u) + 3 := by rw [sg, lz_tm, lz_zero]; ring
theorem sy_mv (p q s : 𝔐.N) : sy (QM (mv 0 p q s)) = 1 + sy (QM p) + sy (QM q) + lz s := by rw [Swo.QM_mv0, Ftm.sy_ff]; rfl
theorem lz_one : lz (one' : 𝔐.N) = 5 := by rw [one', lz_tm, sy_s0, lz_zero]; ring
theorem lz_vS (a : 𝔐.N) : lz (vS a) = lz a + 4 := by
  have h := lz_vs a one'
  rw [lz_one] at h
  exact add_right_cancel (h.trans (by ring))
theorem lz_vw (a : 𝔐.N) : lz (vw a) = lz a + 12 := by rw [vw, lz_sg, sy_mv, lz_vS, sy_s0]; ring
theorem lz_ve (a : 𝔐.N) : lz (ve a) = lz a + 16 := by rw [ve, lz_sg, sy_mv, sy_mv, lz_vS, sy_s0, lz_zero]; ring
theorem lz_om : lz (vom : 𝔐.N) = 9 := by rw [vom, lz_sg, sy_mv, sy_s0, lz_zero]; ring
theorem lz_vk (n : 𝔐.N) : lz (vk n) = 4 * n + 1 := by
  refine strong1 (R := fun n => lz (vk n) = 4 * n + 1) (by gdd [fn_vk.app1, fn_lz.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero, lz_zero]; ring
  · rw [vk_succ, lz_tm, ih n (lt_succ_self n), sy_s0]; ring
theorem lz_tiJ (a n : 𝔐.N) : lz (tiJ a n) ≤ lz a + lz (ix n) + 28 := by
  have h := lz_vs a (vS (vw (ix n)))
  rw [lz_vS, lz_vw] at h
  rw [tiJ, lz_vw]
  exact (add_le_add_left ((le_self_add).trans h.le) _).trans (le_of_eq (by ring))
theorem lz_tiW (a n : 𝔐.N) : lz (tiW a n) ≤ lz a + lz (ix n) + 24 := by
  have h := lz_vs a (vw (ix n))
  rw [lz_vw] at h
  rw [tiW, lz_vw]
  exact (add_le_add_left ((le_self_add).trans h.le) _).trans (le_of_eq (by ring))
theorem lz_vs_le (a b : 𝔐.N) : lz (vs a b) ≤ lz a + lz b := le_self_add.trans (lz_vs a b).le

theorem si_lz (x : 𝔐.N) : si (gE x) = 5 + lz x := by rw [si, gE, sy_mv, sy_s0]; ring

/-! ### The size of a canonical code -/

theorem rsg (x : 𝔐.N) : Ras.sg x = sg x := rfl
theorem sy_uS (s : 𝔐.N) : sy (QM (SepF.uS s)) = 5 + lz s := by rw [SepF.uS, sy_mv, sy_s0]; ring
theorem sy_up (x : 𝔐.N) : sy (QM (SepF.up x)) = 8 + sy (QM x) := by rw [SepF.up, sy_uS, rsg, lz_sg]; ring
theorem sy_wr (x : 𝔐.N) : sy (QM (SepF.wr x)) = 12 + sy (QM x) := by
  rw [SepF.wr, Swo.QM_1 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t2_mv, t3_mv, sy_hh, Ftm.sy_ff, Swo.QM_seed, sy_z, rsg, show sy (LM (sg x)) = lz (sg x) from rfl, lz_sg]; ring
theorem sy_itw (k x : 𝔐.N) : sy (QM (SepF.itw k x)) = 12 * k + sy (QM x) := by
  refine strong1 (R := fun k => sy (QM (SepF.itw k x)) = 12 * k + sy (QM x)) (by gdd [Ftm.fn_sy.app1, Swo.fn_QM.app1, SepF.fn_itw.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [SepF.itw_zero]; ring
  · rw [SepF.itw_succ, sy_wr, ih k (lt_succ_self k)]; ring
theorem sy_num (k : 𝔐.N) : sy (QM (SepF.num k)) = 8 * k + 2 := by
  refine strong1 (R := fun k => sy (QM (SepF.num k)) = 8 * k + 2) (by gdd [Ftm.fn_sy.app1, Swo.fn_QM.app1, SepF.fn_num.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [SepF.num_zero, sy_s0]; ring
  · rw [SepF.num_succ, sy_up, ih k (lt_succ_self k)]; ring
/-- The exponents. -/
theorem lz_EE (e : 𝔐.N) : lz (SepF.EE e) ≤ 14 * sy (WoK.EE e) := by
  refine strong1 (R := fun e => lz (SepF.EE e) ≤ 14 * sy (WoK.EE e)) (by gdd [Ftm.fn_sy.app1, WoK.fn_EE.app1, SepF.fn_EE.app1, Swo.fn_LM.app1, fn_lz.app1]) (fun e ih => ?_) e
  by_cases e0 : e = 0
  · rw [e0, SepF.EE_zero, WoK.EE_zero, lz_zero, Ftm.sy_cc]; exact le_wit 13 (by ring)
  rw [SepF.EE_ne e0, lz_tm, SepF.EA, sy_mv, sy_uS, sy_s0, rsg, lz_sg, sy_num, WoK.EE_ne e0, Ftm.sy_ff, Ftm.sy_NU]
  have i1 : lz (SepF.EE (hd e)) ≤ 14 * sy (WoK.EE (ex e)) := ih _ (hd_lt e0)
  have i2 : lz (SepF.EE (tl (tl e))) ≤ 14 * sy (WoK.EE (re e)) := ih _ ((tl_le _).trans_lt (tl_lt e0))
  have c : hd (tl e) ≤ co e + 1 := by
    unfold co
    rcases zero_or_succ (hd (tl e)) with h | ⟨y, h⟩
    · rw [h]; exact zero_le
    · rw [h, pd_succ]
  generalize co e = K at *
  refine (add_le_add (add_le_add_left (add_le_add_right (add_le_add (add_le_add_right (add_le_add_right i1 5) _) (add_le_add_left (add_le_add_left (mul_le _ _ _ _ le_rfl c) 2) 3)) 1) 1) i2).trans ?_
  exact le_wit (34 * K + 5) (by ring)
/-- **The image in M of an expression has at most 14 times as many symbols.** -/
theorem sy_jj (u i : 𝔐.N) : sy (QM (SepF.jj i u)) ≤ 14 * sy (QQ i u) ∧ lz (SepF.JJ i u) ≤ 14 * sy (QS i u) := by
  refine strong2 (R := fun u i => sy (QM (SepF.jj i u)) ≤ 14 * sy (QQ i u) ∧ lz (SepF.JJ i u) ≤ 14 * sy (QS i u))
    (by gdd [Ftm.fn_sy.app1, Swo.fn_QM.app1, SepF.fn_jj.app2, SepF.fn_JJ.app2, Swo.fn_LM.app1, fn_lz.app1, WoK.fn_QQ.app2, WoK.fn_QS.app2]) (fun u ih i => ?_) u i
  by_cases u0 : u = 0
  · rw [u0, SepF.jj_seed, SepF.JJ_nil, sy_s0, lz_zero, Feq.sy_QQ0, Feq.sy_QSn]; exact ⟨le_wit 26 (by ring), le_wit 13 (by ring)⟩
  constructor
  · have e : SepF.jj i u = SepF.itw (mns (hd u) i) (SepF.cr (SepF.jj (hd u) (t1 u)) (SepF.jj (hd u) (t2 u)) (SepF.JJ (hd u) (t3 u))) := by
      rw [SepF.jj, SepF.jj_ex.choose_spec.choose_spec.2.2.1, if_neg u0]; rfl
    rw [e, sy_itw, SepF.cr, sy_mv, sy_up, Feq.sy_QQ u0]
    refine (add_le_add_right (add_le_add (add_le_add (add_le_add_right (add_le_add_right (ih _ (t1_lt u0) _).1 8) 1) (ih _ (t2_lt u0) _).1) (ih _ (t3_lt u0) _).2) _).trans ?_
    exact le_wit (2 * mns (hd u) i + 5) (by ring)
  · rw [SepF.JJ_ne i u0, lz_tm, SepF.ta, sy_mv, sy_up, sy_s0, Feq.sy_QSc u0]
    refine (add_le_add (add_le_add_left (add_le_add_right (add_le_add (add_le_add_right (add_le_add_right (ih _ (ato_lt u0) i).1 8) _) (lz_EE (xp u))) 1) 1) (ih _ (tl_lt u0) i).2).trans ?_
    exact le_wit 1 (by ring)
/-- **The height of a number**: its size is bounded by the number of rows of the code. -/
theorem lz_ix (n : 𝔐.N) : lz (ix n) ≤ 14 * G (leng (pd n)) + 10 := by
  unfold ix; split_ifs with h c
  · rw [lz_sg, SepF.KM, Swo.QM_2 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t3_mv, Swo.LM_nil, Ftm.sy_gg, Ftm.sy_ff, sy_z, Ftm.sy_cc]
    exact (le_of_eq (by ring)).trans (le_add_self : (10 : 𝔐.N) ≤ _)
  · have a := Rac.Tib.lz_ix (x := pd n) c
    rw [Rac.ix, Rac.Tib.lz_sg] at a
    rw [pos, lz_sg]
    exact (add_le_add_left ((sy_jj _ 0).1.trans (mul_le _ _ _ _ le_rfl (le_of_add_le_add_right a))) 3).trans (le_wit 7 (by ring))
  · rw [lz_one]; exact (le_wit 5 (by ring) : (5 : 𝔐.N) ≤ 10).trans le_add_self

/-! ### The heights -/

/-- The last two parts of a node, and 2 more. -/
theorem dn_gt2 (j : ℕ) (a b c d e : 𝔐.N) : d + e + (1 + 1) ≤ dn j a b c d e := Ram.Tib.dn_gt2 j a b c d e
/-- The size of the notation of a derivation. -/
theorem lz_dO (hZ : ∀ n, Kn n → n ≤ T → lz (ix n) ≤ Z) (d : 𝔐.N) : Der Λ d → d ≤ T → lz (dO d) ≤ (Z + 30) * d := by
  refine strong1 (R := fun d => Der Λ d → d ≤ T → lz (dO d) ≤ (Z + 30) * d) (by gdd [sig_der.ap2, fn_dO.app1, fn_lz.app1]) (fun d ih h dT => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := fun h => ih _ (q4_lt d0) h ((q4_lt d0).le.trans dT)
  have i5 := fun h => ih _ (q5_lt d0) h ((q5_lt d0).le.trans dT)
  have one {e x : 𝔐.N} (i : lz (dO e) ≤ (Z + 30) * e) (l : e + 0 + (1 + 1) ≤ x) : lz (vS (dO e)) ≤ (Z + 30) * x := by
    rw [lz_vS]
    exact (add_le_add_left i 4).trans ((le_wit ((1 + 1) * Z + 56) (by ring)).trans (mul_le _ _ _ _ le_rfl l))
  have two {e f x y : 𝔐.N} (i : lz (dO e) ≤ (Z + 30) * e) (j : lz (dO f) ≤ (Z + 30) * f) (l : e + f + (1 + 1) ≤ x) (hy : y ≤ lz (dO e) + lz (dO f) + 12) : y ≤ (Z + 30) * x :=
    (hy.trans (add_le_add_left (add_le_add i j) _)).trans ((le_wit ((1 + 1) * Z + 48) (by ring)).trans (mul_le _ _ _ _ le_rfl l))
  have base {x y : 𝔐.N} (l : 0 + 0 + (1 + 1) ≤ x) (hy : y ≤ 9) : y ≤ (Z + 30) * x := hy.trans ((le_wit ((1 + 1) * Z + 51) (by ring) : (9 : 𝔐.N) ≤ (Z + 30) * (0 + 0 + (1 + 1))).trans (mul_le _ _ _ _ le_rfl l))
  have f5 : (5 : 𝔐.N) ≤ 9 := le_wit 4 (by ring)
  have f4 {a b : 𝔐.N} : lz (vs a b) + 4 ≤ lz a + lz b + 12 := (add_le_add_left (lz_vs_le a b) 4).trans (le_wit 8 (by ring))
  have g := dn_gt2 (𝔐 := 𝔐)
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, X, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, N, e, rfl⟩ | ⟨G, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax, lz_one]; exact base ((add_le_add_left (add_le_add zero_le zero_le) _).trans (g _ _ _ _ _ _)) f5
  · rw [dO_or]; exact one (i4 (der_or.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_and, lz_vS]; exact two (i4 (der_and.mp h).2.1) (i5 (der_and.mp h).2.2) (g _ _ _ _ _ _) f4
  · rw [dO_exi]; exact one (i4 (der_ex.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_all]; exact one (i4 (der_all.mp h).2.1) (g _ _ _ _ _ _)
  · rw [dO_ind, lz_vw]; exact two (i4 (der_ind.mp h).2.2.1) (i5 (der_ind.mp h).2.2.2.1) (g _ _ _ _ _ _) (add_le_add_left (lz_vs_le _ _) _)
  · rw [dO_cut, lz_vS]; exact two (i4 (der_cut.mp h).2.1) (i5 (der_cut.mp h).2.2) (g _ _ _ _ _ _) f4
  · rw [dO_xs, lz_om]; exact base (g _ _ _ _ _ _) le_rfl
  · rw [dO_me]; exact one (i4 (der_me.mp h).2) (g _ _ _ _ _ _)
  · rw [dO_nm]; exact one (i4 (der_nm.mp h).2) (g _ _ _ _ _ _)
  · rw [dO_es]; exact one (i4 (der_es.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_as]; exact one (i4 (der_as.mp h).2.1) (g _ _ _ _ _ _)
  · obtain ⟨-, -, hN, he, -⟩ := der_ti.mp h
    have l := g 12 A a t e N
    have NT : N ≤ dTi A a t N e := le_add_self.trans (le_self_add.trans l)
    rw [dO_ti]
    exact (lz_tiJ _ _).trans ((add_le_add_left (add_le_add (i4 he) (hZ N hN (NT.trans dT))) _).trans ((le_wit ((Z + 30) * N + Z + 32) (by ring)).trans (mul_le _ _ _ _ le_rfl l)))
  · rw [dO_vx, lz_one]; exact base ((add_le_add_left (add_le_add zero_le zero_le) _).trans (g _ _ _ _ _ _)) f5
/-- **The size of the height of a closed tree.** -/
theorem lz_tO (M : 𝔐.N) (hZ : ∀ n, Kn n → n ≤ M → lz (ix n) ≤ Z) {s : Bool} : ∀ T : 𝔐.N, Gd Λ s T → lD T ≤ M → lR T ≤ M → lz (tO T) ≤ (Z + 30) * wg T := by
  have K {s : Bool} (E : s = true → ∀ U : 𝔐.N, Gd Λ false U → tb false U = 0 → lD (sE U) ≤ M → lR (sE U) ≤ M → lz (tO (sE U)) ≤ (Z + 30) * wg (sE U)) : ∀ T : 𝔐.N, Gd Λ s T → lD T ≤ M → lR T ≤ M → lz (tO T) ≤ (Z + 30) * wg T := by
    refine tree_ind (R := fun T => lD T ≤ M → lR T ≤ M → lz (tO T) ≤ (Z + 30) * wg T) (by gdd [fn_tO.app1, fn_lz.app1, fn_wg.app1, fn_lD.app1, fn_lR.app1]) ?_ ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ h l _; rw [lD_L] at l; rw [tO_L, wg_L]; exact lz_dO hZ d h l
    · intro _ C _ _ _ _; rw [tO_I, wg_I, lz_vk]; unfold f3 f2; exact le_wit ((1 + 1) * Z * fr C + (1 + 1) * Z + 52 * fr C + 55) (by ring)
    · intro _ C m _ _ _ _ _; rw [tO_J, wg_J, lz_vk]; unfold f2; exact le_wit ((1 + 1) * Z * fr C + Z + 52 * fr C + 29) (by ring)
    · intro _ A a t N f ρ n h hn
      have l : f ≤ dTi A a t N f := le_self_add.trans (le_self_add.trans (dn_gt2 _ _ _ _ _ _))
      have o (k : dTi A a t N f ≤ M) := (lz_dO hZ f (der_ti.mp h).2.2.2.1 (l.trans k)).trans (mul_le _ _ _ _ le_rfl l)
      refine ⟨fun k r => ?_, fun k r => ?_, fun m k r => ?_⟩
      · rw [lD_T] at k; rw [lR_T] at r; rw [tO_T, wg_T]
        exact (lz_tiJ _ _).trans ((add_le_add_left (add_le_add (o k) (hZ n hn ((le_max_left _ _).trans r))) _).trans (le_wit ((Z + 30) * n + Z + 32) (by ring)))
      · rw [lD_W] at k; rw [lR_W] at r; rw [tO_W, wg_W]
        exact (lz_tiW _ _).trans ((add_le_add_left (add_le_add (o k) (hZ n hn ((le_max_left _ _).trans r))) _).trans (le_wit ((Z + 30) * n + Z + 36) (by ring)))
      · rw [lD_U] at k; rw [lR_U] at r; rw [tO_U, wg_U]; split_ifs with c
        · rw [lz_vS]
          exact (add_le_add_left (lz_tiJ _ _) _).trans ((add_le_add_left (add_le_add_left (add_le_add (o k) (hZ m (chi_one.mp c).1 (((le_max_right _ _).trans (le_max_left _ _)).trans r))) _) _).trans (le_wit ((Z + 30) * m + (1 + 1) * Z + 58) (by ring)))
        · rw [lz_vS, lz_one]; exact le_wit ((Z + 30) * (dTi A a t N f + m) + (1 + 1 + 1) * Z + 81) (by ring)
    · intro U _ i k r; rw [lD_R] at k; rw [lR_R] at r; rw [tO_R, wg_R, lz_vw]; exact (add_le_add_left (i k r) _).trans (le_wit (Z + 18) (by ring))
    · intro C U V _ _ _ i j k r; rw [lD_K] at k; rw [lR_K] at r; rw [tO_K, wg_K]
      exact (lz_vs_le _ _).trans ((add_le_add (i ((le_max_left _ _).trans k) ((le_max_left _ _).trans r)) (j ((le_max_right _ _).trans k) ((le_max_right _ _).trans r))).trans (le_wit ((Z + 30) * fr C) (by ring)))
  refine K fun _ U h _ k r => ?_
  rw [lD_E] at k; rw [lR_E] at r
  rw [tO_E, wg_E, lz_ve]; exact (add_le_add_left (K (s := false) (fun h => by cases h) U h k r) _).trans (le_wit (Z + 14) (by ring))

/-- **The size, for weights and numbers up to 2^(k^(i+1)).** -/
theorem si_tO {s : Bool} (k1 : 1 ≤ k) (h : Gd Λ s T) (l : lD T ≤ Fnl.hh k i) (r : lR T ≤ Fnl.hh k i) (w : wg T ≤ Fnl.hh k i) : si (gE (tO T)) ≤ Fnl.hh (24 * (k * k)) i := by
  have T1 : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
  have a := lz_tO (Z := 14 * G (pw k (i + 1) + 1) + 10) (Fnl.hh k i) (fun n hn l => (lz_ix n).trans (add_le_add_left (mul_le _ _ _ _ le_rfl (G_mono (Rac.Tib.leng_le ((pd_le n).trans l)))) _)) T h l r
  have q1 := one_le_pw k1 (i + 1)
  have e : 6 + 4 * ((pw k (i + 1) + 1) * (pw k (i + 1) + 1)) + pw k (i + 1) ≤ pw (24 * (k * k)) (i + 1) := by
    rw [Feq.pw_mulb, Feq.pw_mulb]
    have c : (24 : 𝔐.N) ≤ pw 24 (i + 1) := by
      rw [pw_succ]
      exact (_root_.one_mul (24 : 𝔐.N)).symm.le.trans (mul_le _ _ _ _ (one_le_pw (le_wit 23 (by ring)) i) le_rfl)
    refine le_trans ?_ (mul_le _ _ _ _ c le_rfl)
    obtain ⟨q, e⟩ := (le_iff _ _).mp q1
    rw [e]; exact le_wit (20 * (q * q) + 31 * q + 1) (by ring)
  rw [si_lz]
  refine le_trans ?_ (pw_le T1 e)
  rw [pw_add, pw_add]
  have six : pw (1 + 1) (6 : 𝔐.N) = 64 := by
    rw [show (6 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [pw_succ, pw_zero]; ring
  rw [six]
  change _ ≤ 64 * G (pw k (i + 1) + 1) * Fnl.hh k i
  refine (add_le_add_right (a.trans (mul_le _ _ _ _ le_rfl w)) 5).trans ?_
  obtain ⟨g, eg⟩ := (le_iff _ _).mp (one_le_G (pw k (i + 1) + 1))
  obtain ⟨m, em⟩ := (le_iff _ _).mp (show 1 ≤ Fnl.hh k i from one_le_pw T1 _)
  rw [eg, em]; exact le_wit (50 * (g * m) + 50 * g + 10 * m + 5) (by ring)

/-! ### Slowing down a descent in M -/

/-- n copies of an atom before a sum. -/
theorem vn_cq (hx : Mo x) (hs : Vn s) (l : Hle s (at' x)) (n : 𝔐.N) : Vn (cq x n s) ∧ Hle (cq x n s) (at' x) := by
  refine strong1 (R := fun n => Vn (cq x n s) ∧ Hle (cq x n s) (at' x)) (by unfold Hle at'; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, fn_cq.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; exact ⟨hs, l⟩
  · have i := ih n (lt_succ_self n)
    rw [cq_succ]; exact ⟨vn_cons (vn_sg hx) i.1 i.2, by rw [hle_cons, cC_refl]; simp⟩
theorem mo_gE : Mo (gE s) ↔ Vn s := by rw [gE, mo_mv]; simp
theorem mo_fup (h : Mo a) : Mo (Feq.up a) := mo_gE.mpr (vn_sg h)
theorem at_le (h : cE a b ≠ .gt) : cC (cons (at' a) 0) (cons (at' b) 0) ≠ .gt := (cC_sg a b).trans_ne h
theorem mo_X (h : Mo a) (P Q : 𝔐.N) : Mo (X a P Q) := by
  have g0 := vn_cq (x := (0 : 𝔐.N)) mo_seed vn_zero hle_zero Q
  have g1 := vn_cq (x := Feq.up (0 : 𝔐.N)) (mo_fup mo_seed) g0.1 (g0.2.tr (at_le (Feq.seed_le _))) P
  exact mo_gE.mpr (vn_cons (vn_sg (mo_fup h)) g1.1 (g1.2.tr (at_le (by rw [up_cmp]; exact Feq.seed_le _))))
theorem lz_cq (x s n : 𝔐.N) : lz (cq x n s) = n * (2 + sy (QM x)) + lz s := by
  refine strong1 (R := fun n => lz (cq x n s) = n * (2 + sy (QM x)) + lz s) (by gdd [fn_lz.app1, fn_cq.app3, Ftm.fn_sy.app1, Swo.fn_QM.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; ring
  · rw [cq_succ, show cons (at' x) (cq x n s) = tm (x + 1) 0 (cq x n s) from rfl, lz_tm, ih n (lt_succ_self n)]; ring
end
section
variable {C : 𝔐.N}
/-- **The size f grows by at most C for each new atom.** -/
structure Adds (f : 𝔐.N → 𝔐.N) (C : 𝔐.N) : Prop where
  fn : Fn fun v : Fin 1 → 𝔐.N => f (v 0)
  le : ∀ a P Q, Mo a → f (X a P Q) ≤ f a + C * (1 + P + Q)

/-- **In M: a finite descent with sizes ≤ 2^(k^(i+1)) gives one with sizes ≤ K + t.** The length needed is n + K, where K depends on k and C only. -/
theorem slow {f : 𝔐.N → 𝔐.N} (ad : Adds f C) (k : 𝔐.N) : ∃ K : 𝔐.N, ∀ (n : 𝔐.N) (U : 𝔐.N → 𝔐.N), Fn (fun v : Fin 1 → 𝔐.N => U (v 0)) →
    (∀ i, i < K + n → Mo (U i) ∧ f (U i) ≤ Fnl.hh k i) → (∀ i, i + 1 < K + n → cE (U (i + 1)) (U i) = .lt) →
    ∃ B : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => B (v 0)) ∧ (∀ t, t < n → Mo (B t) ∧ f (B t) ≤ K + t) ∧ ∀ t, t + 1 < n → cE (B (t + 1)) (B t) = .lt := by
  obtain ⟨K1, I, P, Q, hI, hP, hQ, h⟩ := Gts.Fns.clock (k + (1 + 1))
  obtain ⟨S, R, hS, hR, hb⟩ := Ftm.beat C
  refine ⟨(C + 1) * K1 + (C + C * (1 + C)), fun n U hU sz de => ?_⟩
  have IK i : I i ≤ K1 + i := (le_add_self.trans (Fnl.lin_le k (I i))).trans ((le_self_add.trans le_self_add).trans (h i).1)
  have St t : S t ≤ t := ((le_iff _ _).mpr ⟨S t * C, by ring⟩ : S t ≤ S t * (C + 1)).trans (hb t).1
  have KK : K1 ≤ (C + 1) * K1 + (C + C * (1 + C)) := (le_iff _ _).mpr ⟨C * K1 + (C + C * (1 + C)), by ring⟩
  have lt {i : 𝔐.N} (l : i < n) : I i < (C + 1) * K1 + (C + C * (1 + C)) + n := (IK i).trans_lt (add_lt_add_of_le_of_lt KK l)
  -- the first step
  have d1 i (l : i + 1 < n) : cE (X (U (I (i + 1))) (P (i + 1)) (Q (i + 1))) (X (U (I i)) (P i) (Q i)) = .lt := by
    rcases (h i).2 with e | ⟨e, l'⟩ | ⟨e, e', l'⟩
    · have := lt l
      rw [e] at this ⊢; exact X_a (de _ this) _ _ _ _
    · rw [e]; exact X_p l' _ _ _
    · rw [e, e']; exact X_q l' _ _
  refine ⟨fun t => X (X (U (I (S t))) (P (S t)) (Q (S t))) 0 (R t), by rdd [fn_X.app3, hU.app1, hI.app1, hP.app1, hQ.app1, hS.app1, hR.app1], fun t l => ?_, fun t l => ?_⟩
  · have lS := (St t).trans_lt l
    obtain ⟨u1, u2⟩ := sz _ (lt lS)
    refine ⟨mo_X (mo_X u1 _ _) _ _, ?_⟩
    beta_reduce
    calc _ ≤ f (U (I (S t))) + C * (1 + P (S t) + Q (S t)) + C * (1 + 0 + R t) := (ad.le _ _ _ (mo_X u1 _ _)).trans (add_le_add_left (ad.le _ _ _ u1) _)
      _ ≤ Fnl.hh (k + (1 + 1)) (I (S t)) + C * (1 + P (S t) + Q (S t)) + C * (1 + 0 + C) := add_le_add (add_le_add_left (u2.trans (Fnl.hh_mono le_self_add _)) _) (mul_le _ _ _ _ le_rfl (add_le_add_right (hb t).2.1 _))
      _ ≤ (C + 1) * (Fnl.hh (k + (1 + 1)) (I (S t)) + (1 + 1) * P (S t) + Q (S t)) + (C + C * (1 + C)) := (le_iff _ _).mpr ⟨C * Fnl.hh (k + (1 + 1)) (I (S t)) + (C + (1 + 1)) * P (S t) + Q (S t), by ring⟩
      _ ≤ (C + 1) * (K1 + S t) + (C + C * (1 + C)) := add_le_add_left (mul_le _ _ _ _ le_rfl (h _).1) _
      _ = (C + 1) * K1 + (C + C * (1 + C)) + S t * (C + 1) := by ring
      _ ≤ _ := add_le_add_right (hb t).1 _
  · beta_reduce
    rcases (hb t).2.2 with e | ⟨e, l'⟩
    · have := (St (t + 1)).trans_lt l
      rw [e] at this ⊢; exact X_a (d1 _ this) _ _ _ _
    · rw [e]; exact X_q l' _ _
end
theorem si_adds : Adds (𝔐 := 𝔐) si 16 := ⟨fn_si, fun a P Q _ => by
  rw [X, si_lz, si, show ∀ s, cons (at' (Feq.up a)) s = tm (Feq.up a + 1) 0 s from fun _ => rfl, lz_tm, zz, lz_cq, lz_cq, lz_zero, show ∀ x : 𝔐.N, Feq.up x = SepF.up x from fun _ => rfl, show Feq.up (0 : 𝔐.N) = SepF.up 0 from rfl, sy_up, sy_up, sy_s0]
  exact le_wit (4 * P + 12 * Q) (by ring)⟩

/-! ### Descents of heights -/

/-- **The finite form of Kruskal's theorem for terms over c, g, h, f excludes a descent of heights in M with sizes up to 2^(k^(i+1)).** -/
theorem dsc_of_ftm (w : Fin3 (𝔐 := 𝔐) Fou) {k : 𝔐.N} {H : 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 1 → 𝔐.N => H (v 0)) (nf : ∀ i, Vn (H i) ∧ vLt (H (i + 1)) (H i)) (sm : ∀ i, si (gE (H i)) ≤ Fnl.hh k i) : False := by
  obtain ⟨K, sl⟩ := slow si_adds k
  obtain ⟨n, hn⟩ := w K
  obtain ⟨B, hB, sz, dB⟩ := sl n (fun i => gE (H i)) (by unfold gE; rdd [Fn.mv, hH.app1]) (fun i _ => ⟨mo_gE.mpr (nf i).1, sm i⟩) fun i _ => by rw [cE_gE]; exact (nf i).2
  have hQ : Fn fun v : Fin 1 → 𝔐.N => QM (B (v 0)) := by rdd [Swo.fn_QM.app1, hB.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => QM (B i)) hQ n
  obtain ⟨i, j, l, l', e⟩ := hn (mkS n fun i => QM (B i)) fun i hi => by rw [val i hi]; exact ⟨Swo.fou_QM _, (sz i hi).2⟩
  rw [val i (l.trans l'), val j l'] at e
  exact Swo.QM_refl (sz i (l.trans l')).1 (sz j l').1 (Ksw.emb_exm e) (by rw [cE_swap, Feq.desc_lt hB dB l l']; rfl)
end LogicUnity.CrossRepo.WeakBase.Fsp.Tib
