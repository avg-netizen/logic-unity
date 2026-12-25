import LogicUnity.CrossRepo.RoadWeakBaseTibSTree
import LogicUnity.CrossRepo.RoadWeakBaseTibDesc

/-!
# WEAK BASE, the system S + TI along canonical codes, with clauses for the order: the sizes of the heights, in every model of RCA₀

`RoadWeakBaseTibCDesc` for the system of `RoadWeakBaseRasDrv`; the notation N of the rule TI is here a sum of the comparator, given by its code.
* `lz x`: the number of symbols of the term over c, g, f of the sum x. **`lz_le`**: at most 6x + 1.
* **`lz_tO`**, **`si_tO`**: if weight and numbers of a tree T are at most 2^(k^(i+1)), then the expression of its height has at most 2^(k'^(i+1)) symbols, k' = 24k².
* **`dsc_of_ftm`**: the finite form of Kruskal's theorem for the terms over c, g, f excludes descents of heights with such sizes.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ras.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base lt_pw mx_zero)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 sy)
open LogicUnity.CrossRepo.WeakBase.WoK (QQ QS)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf mns_self)
open LogicUnity.CrossRepo.WeakBase.Feq (G G_mono one_le_G le_wit)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The number of symbols -/

/-- **The number of symbols of the term of the sum x.** -/
noncomputable def lz (x : 𝔐.N) : 𝔐.N := sy (QS 0 x)
theorem fn_lz : Fn fun v : Fin 1 → 𝔐.N => lz (v 0) := by unfold lz; rdd [Ftm.fn_sy.app1, WoK.fn_QS.app2]
theorem si_lz (x : 𝔐.N) : Feq.si (gE x) = 5 + lz x := Feq.sy_gE x
section
variable {Λ a b c d r x N u p q s k i Z T : 𝔐.N}
theorem lz_zero : lz (0 : 𝔐.N) = 1 := Feq.sy_QSn 0
theorem lz_ne (h : x ≠ 0) : lz x = 1 + sy (QQ 0 (ato x)) + sy (WoK.EE (xp x)) + lz (tl x) := Feq.sy_QSc h 0
theorem lz_pos (x : 𝔐.N) : 1 ≤ lz x := by
  by_cases h : x = 0
  · rw [h, lz_zero]
  · rw [lz_ne h]; exact (le_self_add.trans le_self_add).trans le_self_add
theorem lz_hd (b r : 𝔐.N) : lz (cons (hd b) r) = 1 + sy (QQ 0 (ato b)) + sy (WoK.EE (xp b)) + lz r := by
  rw [lz_ne (cons_ne _ _), show ato (cons (hd b) r) = ato b by simp [ato, op], show xp (cons (hd b) r) = xp b by simp [xp], tl_cons]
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
theorem lz_tm (u e r : 𝔐.N) : lz (tm (u + 1) e r) = 1 + sy (QQ 0 u) + sy (WoK.EE e) + lz r := by rw [lz_ne (tm_ne _ _ _), ato_tm, pd_succ, xp_tm, tl_tm]
theorem lz_sg (u : 𝔐.N) : lz (sg u) = sy (QQ 0 u) + 3 := by rw [sg, lz_tm, WoK.EE_zero, Ftm.sy_cc, lz_zero]; ring
theorem sy_mv (p q s : 𝔐.N) : sy (QQ 0 (mv 0 p q s)) = 1 + sy (QQ 0 p) + sy (QQ 0 q) + lz s := by rw [Feq.sy_QQ (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv, mns_self, _root_.zero_add]; rfl
theorem lz_one : lz (one' : 𝔐.N) = 5 := by rw [one', lz_tm, Feq.sy_QQ0, WoK.EE_zero, Ftm.sy_cc, lz_zero]; ring
theorem lz_vS (a : 𝔐.N) : lz (vS a) = lz a + 4 := by
  have h := lz_vs a one'
  rw [lz_one] at h
  exact add_right_cancel (h.trans (by ring))
theorem lz_vw (a : 𝔐.N) : lz (vw a) = lz a + 12 := by rw [vw, lz_sg, sy_mv, lz_vS, Feq.sy_QQ0]; ring
theorem lz_ve (a : 𝔐.N) : lz (ve a) = lz a + 16 := by rw [ve, lz_sg, sy_mv, sy_mv, lz_vS, Feq.sy_QQ0, lz_zero]; ring
theorem lz_om : lz (vom : 𝔐.N) = 9 := by rw [vom, lz_sg, sy_mv, Feq.sy_QQ0, lz_zero]; ring
theorem lz_vk (n : 𝔐.N) : lz (vk n) = 4 * n + 1 := by
  refine strong1 (R := fun n => lz (vk n) = 4 * n + 1) (by gdd [fn_vk.app1, fn_lz.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero, lz_zero]; ring
  · rw [vk_succ, lz_tm, ih n (lt_succ_self n), Feq.sy_QQ0, WoK.EE_zero, Ftm.sy_cc]; ring
theorem lz_tiJ (a n : 𝔐.N) : lz (tiJ a n) ≤ lz a + lz n + 28 := by
  have h := lz_vs a (vS (vw n))
  rw [lz_vS, lz_vw] at h
  rw [tiJ, lz_vw]
  exact (add_le_add_left ((le_self_add).trans h.le) _).trans (le_of_eq (by ring))
theorem lz_tiW (a n : 𝔐.N) : lz (tiW a n) ≤ lz a + lz n + 24 := by
  have h := lz_vs a (vw n)
  rw [lz_vw] at h
  rw [tiW, lz_vw]
  exact (add_le_add_left ((le_self_add).trans h.le) _).trans (le_of_eq (by ring))
theorem lz_vs_le (a b : 𝔐.N) : lz (vs a b) ≤ lz a + lz b := le_self_add.trans (lz_vs a b).le

/-! ### The size of a sum is linear in its code -/

theorem ht_ne (h : x ≠ 0) : hd x + tl x + 1 ≤ x := (Ram.Tib.cons1 _ _).trans (cons_hd_tl_le h)
theorem ht (x : 𝔐.N) : hd x + tl x ≤ x := by
  by_cases h : x = 0
  · subst h; rw [Urd.hd_zero, le_antisymm (tl_le (0 : 𝔐.N)) _root_.zero_le, _root_.zero_add]
  · exact le_self_add.trans (ht_ne h)
theorem sy_EE4 (x : 𝔐.N) : sy (WoK.EE x) ≤ 3 * x + 1 := by
  refine strong1 (R := fun x => sy (WoK.EE x) ≤ 3 * x + 1) (by gdd [Ftm.fn_sy.app1, WoK.fn_EE.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, WoK.EE_zero, Ftm.sy_cc]; exact le_add_self
  rw [WoK.EE_ne x0, Ftm.sy_ff, Ftm.sy_NU]
  have h := ht_ne x0
  have h1 := ht (tl x)
  have c : co x ≤ hd (tl x) := pd_le _
  have e1 := ih (ex x) (hd_lt x0)
  have e2 := ih (re x) ((tl_le _).trans_lt (tl_lt x0))
  have t : ex x + co x + re x + 1 ≤ x := by
    refine le_trans ?_ h
    refine add_le_add_left ?_ 1
    rw [_root_.add_assoc]
    exact add_le_add_right ((add_le_add_left c _).trans h1) _
  obtain ⟨r, hr⟩ := (le_iff _ _).mp t
  refine (add_le_add (add_le_add le_rfl e1) e2).trans ?_
  conv_rhs => rw [hr]
  exact le_wit (3 * r) (by ring)
/-- **The number of symbols of a term is linear in the code** of the expression and of the sum. -/
theorem sy_lin (B : 𝔐.N) : ∀ x : 𝔐.N, x < B → ∀ i, i < B → sy (QQ i x) ≤ 6 * x + 2 ∧ sy (QS i x) ≤ 6 * x + 1 := by
  intro x
  refine strong1 (R := fun x => x < B → ∀ i, i < B → sy (QQ i x) ≤ 6 * x + 2 ∧ sy (QS i x) ≤ 6 * x + 1) (by gdd [Ftm.fn_sy.app1, WoK.fn_QQ.app2, WoK.fn_QS.app2]) (fun x ih xB i iB => ?_) x
  by_cases x0 : x = 0
  · rw [x0, Feq.sy_QQ0, Feq.sy_QSn]; exact ⟨le_add_self, le_add_self⟩
  have h := ht_ne x0
  have hB := (hd_lt x0).trans xB
  have g {y : 𝔐.N} (l : y < x) := ih y l (l.trans xB)
  constructor
  · rw [Feq.sy_QQ x0]
    have tl0 := tl_lt x0
    have a1 : sy (QQ (hd x) (t1 x)) ≤ 6 * t1 x + 2 := (g ((hd_le (tl x)).trans_lt tl0) _ hB).1
    have a2 : sy (QQ (hd x) (t2 x)) ≤ 6 * t2 x + 2 := (g (((hd_le (tl (tl x))).trans (tl_le _)).trans_lt tl0) _ hB).1
    have a3 : sy (QS (hd x) (t3 x)) ≤ 6 * t3 x + 1 := (g (((tl_le (tl (tl x))).trans (tl_le _)).trans_lt tl0) _ hB).2
    have t : hd x + (t1 x + (t2 x + t3 x)) + 1 ≤ x := by
      refine le_trans ?_ h
      exact add_le_add_left (add_le_add_right ((add_le_add_right (ht _) _).trans (ht _)) _) 1
    obtain ⟨r, hr⟩ := (le_iff _ _).mp t
    refine (add_le_add (mns_le _ _) (add_le_add (add_le_add (add_le_add_right a1 _) a2) a3)).trans ?_
    conv_rhs => rw [hr]
    exact le_wit (5 * hd x + 6 * r + 2) (by ring)
  · rw [Feq.sy_QSc x0]
    have o : ato x ≤ hd (hd x) := pd_le _
    have a1 := (g ((o.trans (hd_le _)).trans_lt (hd_lt x0)) _ iB).1
    have a2 := sy_EE4 (xp x)
    have a3 := (g (tl_lt x0) _ iB).2
    have t : ato x + xp x + tl x + 1 ≤ x := by
      refine le_trans ?_ h
      exact add_le_add_left (add_le_add_left ((add_le_add_left o _).trans (ht _)) _) 1
    obtain ⟨r, hr⟩ := (le_iff _ _).mp t
    refine (add_le_add (add_le_add (add_le_add_right a1 _) a2) a3).trans ?_
    conv_rhs => rw [hr]
    exact le_wit (3 * xp x + 6 * r + 2) (by ring)
theorem lz_le (x : 𝔐.N) : lz x ≤ 6 * x + 1 := (sy_lin (x + 1) x (lt_succ_self x) 0 (_root_.zero_le.trans_lt (lt_succ_self x))).2

/-! ### The heights -/

/-- The last two parts of a node, and 2 more. -/
theorem dn_gt2 (j : ℕ) (a b c d e : 𝔐.N) : d + e + (1 + 1) ≤ dn j a b c d e := Ram.Tib.dn_gt2 j a b c d e
/-- The size of the notation of a derivation. -/
theorem lz_dO (hZ : ∀ n, Vn n → n ≤ T → lz n ≤ Z) (d : 𝔐.N) : Der Λ d → d ≤ T → lz (dO d) ≤ (Z + 30) * d := by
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
theorem lz_tO (M : 𝔐.N) (hZ : ∀ n, Vn n → n ≤ M → lz n ≤ Z) {s : Bool} : ∀ T : 𝔐.N, Gd Λ s T → lD T ≤ M → lR T ≤ M → lz (tO T) ≤ (Z + 30) * wg T := by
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
theorem si_tO {s : Bool} (k1 : 1 ≤ k) (h : Gd Λ s T) (l : lD T ≤ Fnl.hh k i) (r : lR T ≤ Fnl.hh k i) (w : wg T ≤ Fnl.hh k i) : Feq.si (gE (tO T)) ≤ Fnl.hh (24 * (k * k)) i := by
  have T1 : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
  have a := lz_tO (Z := 6 * Fnl.hh k i + 1) (Fnl.hh k i) (fun n hn l => (lz_le n).trans (add_le_add_left (mul_le _ _ _ _ le_rfl l) _)) T h l r
  have q1 := one_le_pw k1 (i + 1)
  have e : 6 + pw k (i + 1) + pw k (i + 1) ≤ pw (24 * (k * k)) (i + 1) := by
    rw [Feq.pw_mulb, Feq.pw_mulb]
    have c : (24 : 𝔐.N) ≤ pw 24 (i + 1) := by
      rw [pw_succ]
      exact (_root_.one_mul (24 : 𝔐.N)).symm.le.trans (mul_le _ _ _ _ (one_le_pw (le_wit 23 (by ring)) i) le_rfl)
    refine le_trans ?_ (mul_le _ _ _ _ c le_rfl)
    obtain ⟨q, e⟩ := (le_iff _ _).mp q1
    rw [e]; exact le_wit (24 * (q * q) + 46 * q + 16) (by ring)
  rw [si_lz]
  refine le_trans ?_ (pw_le T1 e)
  rw [pw_add, pw_add]
  have six : pw (1 + 1) (6 : 𝔐.N) = 64 := by
    rw [show (6 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [pw_succ, pw_zero]; ring
  rw [six]
  change _ ≤ 64 * Fnl.hh k i * Fnl.hh k i
  refine (add_le_add_right (a.trans (mul_le _ _ _ _ le_rfl w)) 5).trans ?_
  obtain ⟨m, em⟩ := (le_iff _ _).mp (show 1 ≤ Fnl.hh k i from one_le_pw T1 _)
  rw [em]; exact le_wit (58 * (m * m) + 85 * m + 22) (by ring)
end

/-! ### Descents of heights -/

/-- **The finite form of Kruskal's theorem for terms over c, g, f excludes a descent of heights with sizes up to 2^(k^(i+1)).** -/
theorem dsc_of_ftm (w : Fin3 (𝔐 := 𝔐) Tgf) {k : 𝔐.N} {H : 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 1 → 𝔐.N => H (v 0)) (nf : ∀ i, Vn (H i) ∧ vLt (H (i + 1)) (H i)) (sm : ∀ i, Feq.si (gE (H i)) ≤ Fnl.hh k i) : False := by
  obtain ⟨K, sl⟩ := Feq.slow Feq.si_adds k
  obtain ⟨n, hn⟩ := w K
  obtain ⟨B, hB, sz, dB⟩ := sl n (fun i => gE (H i)) (by unfold gE; rdd [Fn.mv, hH.app1]) (fun i _ => ⟨hp_gE (nf i).1, sm i⟩) fun i _ => by rw [cE_gE]; exact (nf i).2
  have hQ : Fn fun v : Fin 1 → 𝔐.N => QQ 0 (B (v 0)) := by rdd [WoK.fn_QQ.app2, hB.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => QQ 0 (B i)) hQ n
  obtain ⟨i, j, l, l', e⟩ := hn (mkS n fun i => QQ 0 (B i)) fun i hi => by rw [val i hi]; exact ⟨WoK.tgf_QQ _ _, (sz i hi).2⟩
  rw [val i (l.trans l'), val j l'] at e
  exact WoK.QQ_refl le_rfl (sz i (l.trans l')).1 (sz j l').1 e (by rw [cE_swap, Feq.desc_lt hB dB l l']; rfl)
end LogicUnity.CrossRepo.WeakBase.Ras.Tib
