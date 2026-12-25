import LogicUnity.CrossRepo.RoadWeakBaseTibTree
import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqMain

/-!
# WEAK BASE, the system S + TI: finite descents of notations below φ(1,0,0,0), in every model of RCA₀

* `lv x`: the number of terms φ(a,b,c) in the notation x, hereditarily in all three arguments and in the sum. `lv_vs`: additive for the natural sum. `lv_le`: a notation has at most as many terms as its code. **`lv_tO`**: the notation of a closed tree T has at
  most three times the weight of T.
* **`si_ph`**: the term over c, g, f of the expression of x has 16·lv x + 6 symbols. (Its number of rows is not bounded by a multiple of lv x: the rows of a and b occur once for each term of c.)
* **`fnv_of_ftm`**: the finite form of Kruskal's theorem for the terms over c, g, f with k + i symbols (`Fin3 Tgf`) implies `Fnv`: for each k there is n such that no sequence of n notations descends in which the number i has at most 2^(k^(i+1)) terms.
* **`small_dsc`**: a derivation of the empty sequent in S + TI gives a descent of notations of that size. **`s_of_ftm`**: so `Fin3 Tgf` excludes such a derivation.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add one_le_pw pw_le pw_base mx_zero)
open LogicUnity.CrossRepo.WeakBase.Gts.Fns (kk)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 sy)
open LogicUnity.CrossRepo.WeakBase.WoK (QQ QS)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf mns_self)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The number of terms -/

open Classical in
theorem lv_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else 1 + F (a1 x) + F (a2 x) + F (a3 x) + F (tl x) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else 1 + ent s (a1 x) + ent s (a2 x) + ent s (a3 x) + ent s (tl x)) (by gdd [Fn.a1, Fn.a2, Fn.a3])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (a1_lt h), val _ (a2_lt h), val _ (a3_lt h), val _ (tl_lt h)]
/-- **The number of terms of x**, hereditarily in all arguments. -/
noncomputable def lv (x : 𝔐.N) : 𝔐.N := lv_ex.choose x
theorem fn_lv : Fn fun v : Fin 1 → 𝔐.N => lv (v 0) := lv_ex.choose_spec.1
@[simp] theorem lv_zero : lv (0 : 𝔐.N) = 0 := by rw [lv, lv_ex.choose_spec.2, if_pos rfl]
theorem lv_ne {x : 𝔐.N} (h : x ≠ 0) : lv x = 1 + lv (a1 x) + lv (a2 x) + lv (a3 x) + lv (tl x) := by rw [lv, lv_ex.choose_spec.2, if_neg h]; rfl
theorem cons1 (x y : 𝔐.N) : x + y + 1 ≤ cons x y := by
  refine add_le_add_left (?_ : x + y ≤ pair x y) 1
  unfold pair
  rcases zero_or_succ (x + y) with h | ⟨z, h⟩
  · rw [h]; exact zero_le
  · rw [h]; exact (le_iff _ _).mpr ⟨z * (z + 1) + x, by ring⟩
/-- The last two parts of a node, and 2 more. -/
theorem dn_gt2 (j : ℕ) (a b c d e : 𝔐.N) : d + e + (1 + 1) ≤ dn j a b c d e := by
  have h0 := cons1 d e
  have h1 := (add_le_add_left (le_add_self : cons d e ≤ c + cons d e) 1).trans (cons1 c (cons d e))
  have up (x y : 𝔐.N) : y ≤ cons x y := (le_add_self.trans le_self_add).trans (cons1 x y)
  unfold dn
  exact ((show d + e + (1 + 1) = d + e + 1 + 1 by ring).le.trans (add_le_add_left h0 1)).trans (h1.trans ((up b _).trans ((up a _).trans (up _ _))))
section
variable {Λ a b c d r x N : 𝔐.N}
theorem lv_tv (a b c r : 𝔐.N) : lv (tv a b c r) = 1 + lv a + lv b + lv c + lv r := by rw [lv_ne (tv_ne _ _ _ _), a1_tv, a2_tv, a3_tv, tl_tv]
theorem lv_hd (b r : 𝔐.N) : lv (cons (hd b) r) = 1 + lv (a1 b) + lv (a2 b) + lv (a3 b) + lv r := by
  rw [lv_ne (cons_ne _ _), show a1 (cons (hd b) r) = a1 b by simp [a1], show a2 (cons (hd b) r) = a2 b by simp [a2], show a3 (cons (hd b) r) = a3 b by simp [a3], tl_cons]
/-- **A notation has at most as many terms as its code.** -/
theorem lv_le (h : NFV x) : lv x ≤ x := by
  revert h
  refine strong1 (R := fun x => NFV x → lv x ≤ x) (by gdd [sig_nfv.ap1, fn_lv.app1]) (fun x ih h => ?_) x
  by_cases x0 : x = 0
  · rw [x0, lv_zero]
  obtain ⟨p, ⟨h1, h2, h3, h4⟩, -⟩ := (nfv_iff.mp h).resolve_left x0
  rw [lv_ne x0]
  have i1 := ih _ (a1_lt x0) h1; have i2 := ih _ (a2_lt x0) h2; have i3 := ih _ (a3_lt x0) h3; have i4 := ih _ (tl_lt x0) h4
  conv_rhs => rw [p]
  have g : a1 x + (a2 x + a3 x) + tl x + 1 ≤ tv (a1 x) (a2 x) (a3 x) (tl x) := by
    unfold tv
    refine le_trans ?_ (cons1 _ _)
    exact add_le_add_left (add_le_add_left ((add_le_add_right (le_self_add.trans (cons1 _ _)) _).trans (le_self_add.trans (cons1 _ _))) _) 1
  exact (add_le_add (add_le_add (add_le_add (add_le_add_right i1 1) i2) i3) i4).trans ((le_of_eq (by ring)).trans g)
/-- **The number of terms is additive for the natural sum.** -/
theorem lv_vs (a b : 𝔐.N) : lv (vs a b) = lv a + lv b := by
  classical
  refine ind_sum2 (R := fun a b => lv (vs a b) = lv a + lv b) (by odd [fn_vs.app2, fn_lv.app1]) (fun a b ih => ?_) a b
  by_cases a0 : a = 0
  · rw [a0, vs_zl, lv_zero, _root_.zero_add]
  by_cases b0 : b = 0
  · rw [b0, vs_zr, lv_zero, _root_.add_zero]
  have e : vs a b = if cV (cons (hd a) 0) (cons (hd b) 0) = .lt then cons (hd b) (vs a (tl b)) else cons (hd a) (vs (tl a) b) := by
    conv_lhs => rw [vs, vs_ex.choose_spec.2, if_neg a0, if_neg b0]
    rfl
  rw [e]; split_ifs
  · rw [lv_hd, ih a (tl b) (add_lt_add_right (tl_lt b0) a), lv_ne b0]; ring
  · rw [lv_hd, ih (tl a) b (add_lt_add_left (tl_lt a0) b), lv_ne a0]; ring
theorem lv_one : lv (WeakBase.one' : 𝔐.N) = 1 := by rw [WeakBase.one', lv_tv]; simp
theorem lv_om : lv (vom : 𝔐.N) = 1 + 1 := by rw [vom, lv_tv, lv_one]; simp
theorem lv_vS (a : 𝔐.N) : lv (vS a) = lv a + 1 := by rw [vS, lv_vs, lv_one]
theorem lv_vw (a : 𝔐.N) : lv (vw a) = lv a + (1 + 1) := by rw [vw, lv_tv, lv_vS, lv_zero]; ring
theorem lv_ve (a : 𝔐.N) : lv (ve a) = lv a + (1 + 1 + 1) := by rw [ve, lv_tv, lv_vS, lv_zero, lv_one]; ring
theorem lv_vk (n : 𝔐.N) : lv (vk n) = n := by
  refine strong1 (R := fun n => lv (vk n) = n) (by gdd [fn_vk.app1, fn_lv.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero, lv_zero]
  · rw [vk_succ, lv_tv, ih n (lt_succ_self n), lv_zero]; ring
theorem lv_tiJ (a n : 𝔐.N) : lv (tiJ a n) = lv a + lv n + (1 + 1 + 1 + 1 + 1) := by rw [tiJ, lv_vw, lv_vs, lv_vS, lv_vw]; ring
theorem lv_tiW (a n : 𝔐.N) : lv (tiW a n) = lv a + lv n + (1 + 1 + 1 + 1) := by rw [tiW, lv_vw, lv_vs, lv_vw]; ring

/-- For a derivation: at most three times its code. -/
theorem lv_dO (d : 𝔐.N) : Der Λ d → lv (dO d) ≤ (1 + 1 + 1) * d := by
  refine strong1 (R := fun d => Der Λ d → lv (dO d) ≤ (1 + 1 + 1) * d) (by gdd [sig_der.ap2, fn_dO.app1, fn_lv.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have one {e x : 𝔐.N} (i : lv (dO e) ≤ (1 + 1 + 1) * e) (l : e + 0 + (1 + 1) ≤ x) : lv (vS (dO e)) ≤ (1 + 1 + 1) * x := by
    rw [lv_vS]
    exact (add_le_add_left i 1).trans (((le_iff _ _).mpr ⟨1 + 1 + 1 + 1 + 1, by ring⟩).trans (mul_le _ _ _ _ le_rfl l))
  have two {e f x y : 𝔐.N} (i : lv (dO e) ≤ (1 + 1 + 1) * e) (j : lv (dO f) ≤ (1 + 1 + 1) * f) (l : e + f + (1 + 1) ≤ x) (hy : y ≤ lv (dO e) + lv (dO f) + (1 + 1)) : y ≤ (1 + 1 + 1) * x :=
    (hy.trans (add_le_add_left (add_le_add i j) _)).trans (((le_iff _ _).mpr ⟨1 + 1 + 1 + 1, by ring⟩).trans (mul_le _ _ _ _ le_rfl l))
  have base {x y : 𝔐.N} (l : 0 + 0 + (1 + 1) ≤ x) (hy : y ≤ 1 + 1) : y ≤ (1 + 1 + 1) * x := hy.trans (((le_iff _ _).mpr ⟨1 + 1 + 1 + 1, by ring⟩ : (1 : 𝔐.N) + 1 ≤ (1 + 1 + 1) * (0 + 0 + (1 + 1))).trans (mul_le _ _ _ _ le_rfl l))
  have g := dn_gt2 (𝔐 := 𝔐)
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, X, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, N, e, rfl⟩ | ⟨G, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax, lv_one]; exact base ((add_le_add_left (add_le_add zero_le zero_le) _).trans (g _ _ _ _ _ _)) le_self_add
  · rw [dO_or]; exact one (i4 (der_or.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_and, lv_vS, lv_vs]; exact two (i4 (der_and.mp h).2.1) (i5 (der_and.mp h).2.2) (g _ _ _ _ _ _) (add_le_add_right le_self_add _)
  · rw [dO_exi]; exact one (i4 (der_ex.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_all]; exact one (i4 (der_all.mp h).2.1) (g _ _ _ _ _ _)
  · rw [dO_ind, lv_vw, lv_vs]; exact two (i4 (der_ind.mp h).2.2.1) (i5 (der_ind.mp h).2.2.2.1) (g _ _ _ _ _ _) le_rfl
  · rw [dO_cut, lv_vS, lv_vs]; exact two (i4 (der_cut.mp h).2.1) (i5 (der_cut.mp h).2.2) (g _ _ _ _ _ _) (add_le_add_right le_self_add _)
  · rw [dO_xs, lv_om]; exact base (g _ _ _ _ _ _) le_rfl
  · rw [dO_me]; exact one (i4 (der_me.mp h).2) (g _ _ _ _ _ _)
  · rw [dO_nm]; exact one (i4 (der_nm.mp h).2) (g _ _ _ _ _ _)
  · rw [dO_es]; exact one (i4 (der_es.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_as]; exact one (i4 (der_as.mp h).2.1) (g _ _ _ _ _ _)
  · obtain ⟨-, -, hN, he, -⟩ := der_ti.mp h
    rw [dO_ti, lv_tiJ]
    exact (add_le_add_left (add_le_add (i4 he) (lv_le hN)) _).trans (((le_iff _ _).mpr ⟨N + N + 1, by ring⟩).trans (mul_le _ _ _ _ le_rfl (g _ _ _ _ _ _)))
  · rw [dO_vx, lv_one]; exact base ((add_le_add_left (add_le_add zero_le zero_le) _).trans (g _ _ _ _ _ _)) le_self_add
/-- **For a closed tree: at most three times its weight.** -/
theorem lv_tO {s : Bool} : ∀ T : 𝔐.N, Gd Λ s T → lv (tO T) ≤ (1 + 1 + 1) * wg T := by
  have up {x y : 𝔐.N} (h : x ≤ (1 + 1 + 1) * y) : x + (1 + 1 + 1) ≤ (1 + 1 + 1) * (y + 1) := (add_le_add_left h _).trans (le_of_eq (by ring))
  have K {s : Bool} (E : s = true → ∀ U : 𝔐.N, Gd Λ false U → tb false U = 0 → lv (tO (sE U)) ≤ (1 + 1 + 1) * wg (sE U)) : ∀ T : 𝔐.N, Gd Λ s T → lv (tO T) ≤ (1 + 1 + 1) * wg T := by
    refine tree_ind (R := fun T => lv (tO T) ≤ (1 + 1 + 1) * wg T) (by gdd [fn_tO.app1, fn_lv.app1, fn_wg.app1]) ?_ ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ h; rw [tO_L, wg_L]; exact lv_dO d h
    · intro _ C _ _; rw [tO_I, wg_I, lv_vk]; unfold f3 f2; exact (le_iff _ _).mpr ⟨fr C + fr C + fr C + fr C + (1 + 1 + 1 + 1 + 1), by ring⟩
    · intro _ C m _ _ _; rw [tO_J, wg_J, lv_vk]; unfold f2; exact (le_iff _ _).mpr ⟨fr C + fr C + fr C + fr C + (1 + 1 + 1), by ring⟩
    · intro _ A a t N f ρ n h hn
      have l : f ≤ dTi A a t N f := le_self_add.trans (le_self_add.trans (dn_gt2 _ _ _ _ _ _))
      have o := (lv_dO f (der_ti.mp h).2.2.2.1).trans (mul_le _ _ _ _ le_rfl l)
      have n' := lv_le hn
      refine ⟨?_, ?_, fun m => ?_⟩
      · rw [tO_T, lv_tiJ, wg_T]; exact (add_le_add_left (add_le_add o n') _).trans ((le_iff _ _).mpr ⟨n + n + 1, by ring⟩)
      · rw [tO_W, lv_tiW, wg_W]; exact (add_le_add_left (add_le_add o n') _).trans ((le_iff _ _).mpr ⟨n + n + (1 + 1), by ring⟩)
      · rw [tO_U, wg_U]; split_ifs with c
        · rw [lv_vS, lv_tiJ]; exact (add_le_add_left (add_le_add_left (add_le_add o (lv_le (chi_one.mp c).1)) _) _).trans ((le_iff _ _).mpr ⟨m + m + (1 + 1 + 1), by ring⟩)
        · rw [lv_vS, lv_one]; exact (le_iff _ _).mpr ⟨(1 + 1 + 1) * (dTi A a t N f + m) + (1 + 1 + 1 + 1 + 1 + 1 + 1), by ring⟩
    · intro U _ i; rw [tO_R, wg_R, lv_vw]; exact (add_le_add_right le_self_add _).trans (up i)
    · intro C U V _ _ _ i k; rw [tO_K, wg_K, lv_vs]; exact (add_le_add i k).trans ((le_iff _ _).mpr ⟨(1 + 1 + 1) * fr C, by ring⟩)
  refine K fun _ U h _ => ?_
  rw [tO_E, wg_E, lv_ve]; exact up (K (s := false) (fun h => by cases h) U h)
end

/-! ### The symbols of the term of a notation -/

theorem sy_sV (x : 𝔐.N) : sy (QS 0 (sV x)) = 16 * lv x + 1 := by
  refine strong1 (R := fun x => sy (QS 0 (sV x)) = 16 * lv x + 1) (by gdd [Ftm.fn_sy.app1, WoK.fn_QS.app2, fn_sV.app1, fn_lv.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, sV_zero, lv_zero, Feq.sy_QSn]; ring
  rw [Feq.sy_QSc (sV_eq_zero.not.mpr x0), sV_ne x0, ato_tm, pd_succ, xp_tm, tl_tm, aV, Feq.sy_QQ (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv, mns_self, WoK.EE_zero, Ftm.sy_cc, Feq.sy_gE, Feq.sy_gE,
    ih _ (a1_lt x0), ih _ (a2_lt x0), ih _ (a3_lt x0), ih _ (tl_lt x0), lv_ne x0]
  ring
/-- **The term of the expression of x has 16·lv x + 6 symbols.** -/
theorem si_ph (x : 𝔐.N) : Feq.si (gE (sV x)) = 16 * lv x + 6 := by rw [Feq.si, Feq.sy_gE, sy_sV]; ring

/-! ### The finite form for notations -/

/-- **The finite form for descents of notations below φ(1,0,0,0)**, with at most 2^(k^(i+1)) terms for the notation number i. -/
def Fnv (𝔐 : Model.{u}) [RCA0 𝔐] : Prop :=
  ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → NFV (ent s i) ∧ lv (ent s i) ≤ Fnl.hh k i) → ∃ i, i + 1 < n ∧ ¬ vLt (ent s (i + 1)) (ent s i)

/-- 16·2^(k^(i+1)) + 6 is again of this form. -/
theorem hh_mul (k i : 𝔐.N) : 16 * Fnl.hh k i + 6 ≤ Fnl.hh (k + 5) i := by
  have T : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
  have e : pw k (i + 1) + 5 ≤ pw (k + 5) (i + 1) := by
    rw [pw_succ, pw_succ]
    have a : pw k i ≤ pw (k + 5) i := pw_base le_self_add i
    have b : 1 ≤ pw (k + 5) i := one_le_pw ((Feq.le_wit (k + 4) (by ring))) i
    refine (add_le_add (mul_le _ _ _ _ a le_rfl) (mul_le _ _ _ _ b (le_refl (5 : 𝔐.N)) |> fun q => (_root_.one_mul (5 : 𝔐.N)).symm.le.trans q)).trans (le_of_eq (by ring))
  refine le_trans ?_ (pw_le T e)
  unfold Fnl.hh
  have p := one_le_pw T (pw k (i + 1))
  generalize pw k (i + 1) = Q at *
  rw [show Q + (5 : 𝔐.N) = Q + 1 + 1 + 1 + 1 + 1 by ring, pw_succ, pw_succ, pw_succ, pw_succ, pw_succ]
  generalize pw (1 + 1) Q = P at *
  exact (add_le_add_right ((mul_one (6 : 𝔐.N)).symm.le.trans (mul_le _ _ _ _ le_rfl p)) _).trans (Feq.le_wit (10 * P) (by ring))

/-- **The finite form of Kruskal's theorem for terms over c, g, f implies the one for descents of notations below φ(1,0,0,0).** -/
theorem fnv_of_ftm (w : Fin3 (𝔐 := 𝔐) Tgf) : Fnv 𝔐 := by
  intro k
  by_contra bad
  push Not at bad
  obtain ⟨K, sl⟩ := Feq.slow Feq.si_adds (k + 5)
  obtain ⟨n, hn⟩ := w K
  obtain ⟨s, hs, de⟩ := bad (K + n)
  obtain ⟨B, hB, sz, dB⟩ := sl n (fun i => gE (sV (ent s i))) (by unfold gE; rdd [Fn.mv, fn_sV.app1])
    (fun i l => ⟨hp_ph (hs i l).1, by rw [si_ph]; exact (add_le_add_left (mul_le _ _ _ _ le_rfl (hs i l).2) 6).trans (hh_mul k i)⟩) fun i l => by rw [cE_gE, cC_sV]; exact de i l
  have hQ : Fn fun v : Fin 1 → 𝔐.N => QQ 0 (B (v 0)) := by rdd [WoK.fn_QQ.app2, hB.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => QQ 0 (B i)) hQ n
  obtain ⟨i, j, l, l', e⟩ := hn (mkS n fun i => QQ 0 (B i)) fun i hi => by rw [val i hi]; exact ⟨WoK.tgf_QQ _ _, (sz i hi).2⟩
  rw [val i (l.trans l'), val j l'] at e
  exact WoK.QQ_refl le_rfl (sz i (l.trans l')).1 (sz j l').1 e (by rw [cE_swap, Feq.desc_lt hB dB l l']; rfl)

/-! ### Derivations of the empty sequent -/

/-- **From a derivation of the empty sequent in S + TI: a descent of notations with at most 2^(k^(i+1)) terms.** -/
theorem small_dsc {Λ d : 𝔐.N} (hΛ : Val Λ) (hd : Der Λ d) (h0 : need d = 0) :
    ∃ k : 𝔐.N, ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ (∀ i, NFV (G i) ∧ vLt (G (i + 1)) (G i)) ∧ ∀ i, lv (G i) ≤ Fnl.hh k i := by
  have gd : Gd Λ false (sL d 0) := gd_L.mpr hd
  have r X := rn_spec (X := X) gd (lt_ve (vn_tO _ gd).1) (dh d)
  have b : tb false (Rn (sL d 0) (dh d)) = 0 := by have := rn_tb gd; rwa [tb_L] at this
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (sE (Rn (sL d 0) (dh d)))
  have p (n : 𝔐.N) : ∀ X, Gd Λ true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0 := by
    refine strong2 (R := fun n X => Gd Λ true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0) (by gdd [(sig_gd _).ap1, sig_in.ap2, (fn_tb _).app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨gd_E.mpr ⟨(r 0).1, b⟩, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp ((r X).2.1.mp (in_E.mp k)); rw [h0] at m; exact mem_nil m, tb_E⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty hΛ (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  obtain ⟨r1, r2, r3⟩ := ms_Rn (T := sL d 0) (dh d)
  refine ⟨kk d + (1 + 1 + 1) * (d + dh d + 1), fun i => tO (F i), by rdd [fn_tO.app1, hF.app1], fun i => ⟨(vn_tO _ (p i 0).1).1, ?_⟩, fun i => ?_⟩
  · beta_reduce; rw [Fs]; exact (step_empty hΛ (p i 0).1 (fun X => (p i X).2.1) (p i 0).2.2).2.2.2
  · exact (lv_tO _ (p i 0).1).trans (seq_wg hΛ hF Fs (fun i => (p i 0).1) (D := d) (by rw [F0, lD_E, r1, lD_L]) (by rw [F0, lR_E, r2, lR_L, mx_zero]) le_self_add (by rw [F0, wg_E, r3, wg_L]; exact le_add_self) i)

/-- The finite form for notations excludes such a descent. -/
theorem no_dsc (w : Fnv 𝔐) {k : 𝔐.N} {G : 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 1 → 𝔐.N => G (v 0)) (nf : ∀ i, NFV (G i) ∧ vLt (G (i + 1)) (G i)) (sm : ∀ i, lv (G i) ≤ Fnl.hh k i) : False := by
  obtain ⟨n, hn⟩ := w k
  obtain ⟨-, -, val⟩ := mkS_spec (g := G) hG n
  obtain ⟨i, l, e⟩ := hn (mkS n G) fun i hi => by rw [val i hi]; exact ⟨(nf i).1, sm i⟩
  rw [val _ l, val i ((lt_succ_self i).trans l)] at e
  exact e (nf i).2
/-- The finite form for notations excludes a derivation of the empty sequent in S + TI, whatever valid sequents are added. -/
theorem s_of_fnv (w : Fnv 𝔐) {Λ : 𝔐.N} (hΛ : Val Λ) : ¬ ∃ d : 𝔐.N, Der Λ d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, nf, sm⟩ := small_dsc hΛ hd h0
  exact no_dsc w hG nf sm
/-- **The finite form of Kruskal's theorem for terms over c, g, f with k + i symbols excludes a derivation of the empty sequent in S + TI**, whatever valid sequents are added, in every model of RCA₀. -/
theorem s_of_ftm (w : Fin3 (𝔐 := 𝔐) Tgf) {Λ : 𝔐.N} (hΛ : Val Λ) : ¬ ∃ d : 𝔐.N, Der Λ d ∧ need d = 0 := s_of_fnv (fnv_of_ftm w) hΛ
end LogicUnity.CrossRepo.WeakBase.Ram.Tib
