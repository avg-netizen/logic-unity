import LogicUnity.CrossRepo.RoadWeakBaseFinTapTree
import LogicUnity.CrossRepo.RoadWeakBaseFinSepDesc

/-!
# WEAK BASE, transfinite induction along the system M with heights in M_ℓ: the sizes of the heights, in every model of RCA₀

* `qs u`, `lz s`: **the number of symbols of an expression and of a sum**, by recursion: qs(⟨h;p,q;s⟩) = h + 1 + qs p + qs q + lz s, both parts counted at every stage. `qs_le`: at most 4u + 2.
* `lz_vs`: additive for the natural sum. `lz_ix`, `ix_G`, `lz_tO`, `si_tO`, `slow`: as in `RoadWeakBaseFinSepDesc`.
* **`Sml`: the finite form for descents in M_ℓ**: for each k there is n such that no sequence of n members of M_ℓ descends in which the member number i has at most k + i symbols.
* **`dsc_of_ftm`**: `Sml` excludes descents of heights with at most 2^(k^(i+1)) symbols.
Made by a script (`finite-tapes-h/scratch/desc.py`) from `RoadWeakBaseFinSepDesc`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ftp.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base lt_pw mx_zero)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3)
open LogicUnity.CrossRepo.WeakBase.WoK (QQ QS)
open LogicUnity.CrossRepo.WeakBase.Swo (Mo)
open LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls ml_mv ml_seed sig_ml)
open LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase.Wob (at')
open LogicUnity.CrossRepo.WeakBase.Feq (G G_mono one_le_G le_wit cq fn_cq cq_zero cq_succ X fn_X X_a X_p X_q zz up_cmp)
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The number of symbols -/

open Classical in
theorem qs_ex : ∃ E S : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => E (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => S (v 0)) ∧
    (∀ u, E u = if u = 0 then 2 else hd u + 1 + E (t1 u) + E (t2 u) + S (t3 u)) ∧ ∀ s, S s = if s = 0 then 1 else 1 + E (ato s) + 1 + S (tl s) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if u = 0 then 2 else hd u + 1 + fst (ent s (t1 u)) + fst (ent s (t2 u)) + snd (ent s (t3 u)))
      (if u = 0 then 1 else 1 + fst (ent s (ato u)) + 1 + snd (ent s (tl u))))
    (by tdd [Fn.ato])
  refine ⟨fun x => fst (F x), fun x => snd (F x), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  all_goals
    obtain ⟨s, h, val⟩ := e u
    beta_reduce
    rw [h]
    simp only [fst_pair, snd_pair]
    split_ifs with u0
  · rfl
  · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · rfl
  · rw [val _ (tl_lt u0), val _ (ato_lt u0)]
/-- **The number of symbols of an expression.** -/
noncomputable def qs (u : 𝔐.N) : 𝔐.N := qs_ex.choose u
/-- **The number of symbols of a sum.** -/
noncomputable def lz (s : 𝔐.N) : 𝔐.N := qs_ex.choose_spec.choose s
theorem fn_qs : Fn fun v : Fin 1 → 𝔐.N => qs (v 0) := qs_ex.choose_spec.choose_spec.1
theorem fn_lz : Fn fun v : Fin 1 → 𝔐.N => lz (v 0) := qs_ex.choose_spec.choose_spec.2.1
/-- The number of symbols of an expression, as in the module for M. -/
noncomputable abbrev si (u : 𝔐.N) : 𝔐.N := qs u
theorem fn_si : Fn fun v : Fin 1 → 𝔐.N => si (v 0) := fn_qs
section
variable {Λ a b c d r x N u p q s k i Z T P Q C e : 𝔐.N}
theorem sy_s0 : qs (0 : 𝔐.N) = 2 := by rw [qs, qs_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
theorem qs_ne (h : u ≠ 0) : qs u = hd u + 1 + qs (t1 u) + qs (t2 u) + lz (t3 u) := by rw [qs, qs_ex.choose_spec.choose_spec.2.2.1, if_neg h]; rfl
theorem qs_mv (h p q s : 𝔐.N) : qs (mv h p q s) = h + 1 + qs p + qs q + lz s := by rw [qs_ne (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv]
theorem lz_zero : lz (0 : 𝔐.N) = 1 := by rw [lz, qs_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem lz_ne (h : x ≠ 0) : lz x = 1 + qs (ato x) + 1 + lz (tl x) := by rw [lz, qs_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem lz_pos (x : 𝔐.N) : 1 ≤ lz x := by
  by_cases h : x = 0
  · rw [h, lz_zero]
  · rw [lz_ne h]; exact (le_self_add.trans le_self_add).trans le_self_add
theorem lz_hd (b r : 𝔐.N) : lz (cons (hd b) r) = 1 + qs (ato b) + 1 + lz r := by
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
theorem lz_tm (u e r : 𝔐.N) : lz (tm (u + 1) e r) = 1 + qs u + 1 + lz r := by rw [lz_ne (tm_ne _ _ _), ato_tm, pd_succ, tl_tm]
theorem lz_sg (u : 𝔐.N) : lz (sg u) = qs u + 3 := by rw [sg, lz_tm, lz_zero]; ring
theorem sy_mv (p q s : 𝔐.N) : qs (mv 0 p q s) = 1 + qs p + qs q + lz s := by rw [qs_mv]; ring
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
theorem sy_up (x : 𝔐.N) : qs (Feq.up x) = 8 + qs x := by
  have h := si_lz (sg x)
  rw [lz_sg] at h
  exact h.trans (by ring)

/-! ### The size of a number -/

theorem sum_pair (p : 𝔐.N) : fst p + snd p ≤ p := by
  by_cases h : ∃ x y, p = pair x y
  · obtain ⟨a, b, rfl⟩ := h
    rw [fst_pair, snd_pair]
    refine le_trans ?_ (le_self_add : (a + b) * (a + b) ≤ (a + b) * (a + b) + a)
    rcases zero_or_succ (a + b) with e | ⟨m, e⟩
    · rw [e]; exact _root_.zero_le
    · rw [e]; exact le_wit (m * m + m) (by ring)
  · rw [fst_none h, snd_none h, _root_.zero_add]; exact _root_.zero_le
theorem sum_le (x : 𝔐.N) : hd x + tl x ≤ x ∧ (x ≠ 0 → hd x + tl x + 1 ≤ x) := by
  refine ⟨(sum_pair (pd x)).trans (pd_le x), fun h => ?_⟩
  obtain ⟨m, rfl⟩ := (zero_or_succ x).resolve_left h
  have := sum_pair (pd (m + 1))
  exact (add_le_add_left this 1).trans (le_of_eq (by rw [pd_succ]))
/-- **An expression has at most 4u + 2 symbols.** -/
theorem qs_le (u : 𝔐.N) : qs u ≤ 4 * u + 2 ∧ lz u ≤ 4 * u + 1 := by
  refine strong1 (R := fun u => qs u ≤ 4 * u + 2 ∧ lz u ≤ 4 * u + 1) (by gdd [fn_qs.app1, fn_lz.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, sy_s0, lz_zero]; exact ⟨le_add_self, le_add_self⟩
  have l0 := (sum_le u).2 u0
  constructor
  · rw [qs_ne u0]
    have i1 := (ih _ (t1_lt u0)).1
    have i2 := (ih _ (t2_lt u0)).1
    have i3 := (ih _ (t3_lt u0)).2
    have l1 : t1 u + tl (tl u) ≤ tl u := (sum_le (tl u)).1
    have l2 : t2 u + t3 u ≤ tl (tl u) := (sum_le (tl (tl u))).1
    have l : hd u + (t1 u + (t2 u + t3 u)) + 1 ≤ u := (add_le_add_left (add_le_add_right ((add_le_add_right l2 _).trans l1) _) 1).trans l0
    refine (add_le_add (add_le_add (add_le_add_right i1 _) i2) i3).trans ?_
    exact le_trans (le_wit (3 * hd u) (by ring)) (add_le_add_left (mul_le _ _ _ _ (le_refl (4 : 𝔐.N)) l) 2)
  · rw [lz_ne u0]
    have i1 := (ih _ (ato_lt u0)).1
    have i2 := (ih _ (tl_lt u0)).2
    have a : ato u ≤ hd u := (pd_le _).trans ((le_self_add).trans (sum_le (hd u)).1)
    have l : ato u + tl u + 1 ≤ u := (add_le_add_left (add_le_add_left a _) 1).trans l0
    refine (add_le_add (add_le_add_left (add_le_add_right i1 1) 1) i2).trans ?_
    exact le_trans (le_of_eq (by ring)) (add_le_add_left (mul_le _ _ _ _ (le_refl (4 : 𝔐.N)) l) 1)
/-- **The height of a number.** -/
theorem lz_ix (n : 𝔐.N) : lz (ix n) ≤ 4 * n + 20 := by
  unfold ix; split_ifs with h c
  · rw [lz_sg, KM, qs_mv, sy_mv, sy_s0, lz_zero]; exact le_wit (4 * n + 5) (by ring)
  · rw [lz_sg]
    exact (add_le_add_left ((qs_le _).1.trans (add_le_add_left (mul_le _ _ _ _ le_rfl (pd_le n)) 2)) 3).trans (le_wit 15 (by ring))
  · rw [lz_one]; exact le_wit (4 * n + 15) (by ring)
theorem ix_G (n : 𝔐.N) (l : n ≤ Fnl.hh k i) : lz (ix n) ≤ 14 * G (pw k (i + 1) + 1) + 10 := by
  have a : 16 * Fnl.hh k i ≤ G (pw k (i + 1) + 1) := by
    refine le_trans ?_ (Feq.G_step (pw k (i + 1)))
    refine mul_le _ _ _ _ (le_wit (16 * (pw k (i + 1) * pw k (i + 1)) + 32 * pw k (i + 1)) (by ring)) (Feq.pw_two_G _)
  obtain ⟨m, em⟩ := (le_iff _ _).mp (show 1 ≤ Fnl.hh k i from one_le_pw le_self_add _)
  refine (lz_ix n).trans ((add_le_add_left (mul_le _ _ _ _ le_rfl l) _).trans (le_trans ?_ (add_le_add_left (mul_le _ _ _ _ (le_refl (14 : 𝔐.N)) a) _)))
  rw [em]; exact le_wit (220 * m + 210) (by ring)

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
  have a := lz_tO (Z := 14 * G (pw k (i + 1) + 1) + 10) (Fnl.hh k i) (fun n hn l => ix_G n l) T h l r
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

/-! ### Slowing down a descent in M_ℓ -/

/-- n copies of an atom before a sum. -/
theorem vn_cq (hx : Ml x) (hs : Vn s) (l : Hle s (at' x)) (n : 𝔐.N) : Vn (cq x n s) ∧ Hle (cq x n s) (at' x) := by
  refine strong1 (R := fun n => Vn (cq x n s) ∧ Hle (cq x n s) (at' x)) (by unfold Hle at'; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, fn_cq.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; exact ⟨hs, l⟩
  · have i := ih n (lt_succ_self n)
    rw [cq_succ]; exact ⟨vn_cons (vn_sg hx) i.1 i.2, by rw [hle_cons, cC_refl]; simp⟩
theorem ml_gE : Ml (gE s) ↔ Vn s := by rw [gE, ml_mv]; simp
theorem ml_fup (h : Ml a) : Ml (Feq.up a) := ml_gE.mpr (vn_sg h)
theorem at_le (h : cE a b ≠ .gt) : cC (cons (at' a) 0) (cons (at' b) 0) ≠ .gt := (cC_sg a b).trans_ne h
theorem ml_X (h : Ml a) (P Q : 𝔐.N) : Ml (X a P Q) := by
  have g0 := vn_cq (x := (0 : 𝔐.N)) ml_seed vn_zero hle_zero Q
  have g1 := vn_cq (x := Feq.up (0 : 𝔐.N)) (ml_fup ml_seed) g0.1 (g0.2.tr (at_le (Feq.seed_le _))) P
  exact ml_gE.mpr (vn_cons (vn_sg (ml_fup h)) g1.1 (g1.2.tr (at_le (by rw [up_cmp]; exact Feq.seed_le _))))
theorem lz_cq (x s n : 𝔐.N) : lz (cq x n s) = n * (2 + qs x) + lz s := by
  refine strong1 (R := fun n => lz (cq x n s) = n * (2 + qs x) + lz s) (by gdd [fn_lz.app1, fn_cq.app3, fn_qs.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; ring
  · rw [cq_succ, show cons (at' x) (cq x n s) = tm (x + 1) 0 (cq x n s) from rfl, lz_tm, ih n (lt_succ_self n)]; ring
end
section
variable {C : 𝔐.N}
/-- **The size f grows by at most C for each new atom.** -/
structure Adds (f : 𝔐.N → 𝔐.N) (C : 𝔐.N) : Prop where
  fn : Fn fun v : Fin 1 → 𝔐.N => f (v 0)
  le : ∀ a P Q, Ml a → f (X a P Q) ≤ f a + C * (1 + P + Q)

/-- **In M_ℓ: a finite descent with sizes ≤ 2^(k^(i+1)) gives one with sizes ≤ K + t.** The length needed is n + K, where K depends on k and C only. -/
theorem slow {f : 𝔐.N → 𝔐.N} (ad : Adds f C) (k : 𝔐.N) : ∃ K : 𝔐.N, ∀ (n : 𝔐.N) (U : 𝔐.N → 𝔐.N), Fn (fun v : Fin 1 → 𝔐.N => U (v 0)) →
    (∀ i, i < K + n → Ml (U i) ∧ f (U i) ≤ Fnl.hh k i) → (∀ i, i + 1 < K + n → cE (U (i + 1)) (U i) = .lt) →
    ∃ B : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => B (v 0)) ∧ (∀ t, t < n → Ml (B t) ∧ f (B t) ≤ K + t) ∧ ∀ t, t + 1 < n → cE (B (t + 1)) (B t) = .lt := by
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
    refine ⟨ml_X (ml_X u1 _ _) _ _, ?_⟩
    beta_reduce
    calc _ ≤ f (U (I (S t))) + C * (1 + P (S t) + Q (S t)) + C * (1 + 0 + R t) := (ad.le _ _ _ (ml_X u1 _ _)).trans (add_le_add_left (ad.le _ _ _ u1) _)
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
  rw [X, si_lz, si, show ∀ s, cons (at' (Feq.up a)) s = tm (Feq.up a + 1) 0 s from fun _ => rfl, lz_tm, zz, lz_cq, lz_cq, lz_zero, sy_up, sy_up, sy_s0]
  exact le_wit (4 * P + 12 * Q) (by ring)⟩

/-! ### Descents of heights -/

/-- **The finite form for descents in M_ℓ**, with at most k + i symbols for the member number i. -/
def Sml (𝔐 : Model.{0}) [RCA0 𝔐] : Prop := ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ml (ent s i) ∧ qs (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt
/-- **`Sml` excludes a descent of heights in M_ℓ with sizes up to 2^(k^(i+1)).** -/
theorem dsc_of_ftm (w : Sml 𝔐) {k : 𝔐.N} {H : 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 1 → 𝔐.N => H (v 0)) (nf : ∀ i, Vn (H i) ∧ vLt (H (i + 1)) (H i)) (sm : ∀ i, si (gE (H i)) ≤ Fnl.hh k i) : False := by
  obtain ⟨K, sl⟩ := slow si_adds k
  obtain ⟨n, hn⟩ := w K
  obtain ⟨B, hB, sz, dB⟩ := sl n (fun i => gE (H i)) (by unfold gE; rdd [Fn.mv, hH.app1]) (fun i _ => ⟨ml_gE.mpr (nf i).1, sm i⟩) fun i _ => by rw [cE_gE]; exact (nf i).2
  obtain ⟨-, -, val⟩ := mkS_spec (g := B) hB n
  obtain ⟨i, l, e⟩ := hn (mkS n B) fun i hi => by rw [val i hi]; exact sz i hi
  rw [val i ((lt_succ_self i).trans l), val _ l] at e
  exact e (dB i l)
end LogicUnity.CrossRepo.WeakBase.Ftp.Tib
