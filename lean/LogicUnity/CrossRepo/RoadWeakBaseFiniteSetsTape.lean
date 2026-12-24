import LogicUnity.CrossRepo.RoadWeakBaseFiniteSetsTree
import LogicUnity.CrossRepo.RoadWeakBaseFnfTape

/-!
# WEAK BASE: the number of rows of the tapes for the notations of the system S, in every model of RCA₀

* `Lo x`: in the notation x each term is φ_0(c) or φ_1(c). `ell x`: the number of its terms, also inside the arguments c. **`ell_vs`**: it is additive for the natural sum. **`ell_tO`**: for the notation of a closed tree T it is at most three times the
  weight of T, and `Lo` holds.
* `fT x`: the tape Stem ++ R₀(source of x). **`leng_fT`**: if `Lo x`, it has at most c + C·ell x rows, with c and C that do not depend on x. For notations φ_b(c) with an arbitrary b this is not claimed: the rows of b occur once for each term of c.
* `rcg_fT`, `ls_fT`, `clt_fT`: it is recognized, a list, and the order of these tapes is the order of the notations.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Fns
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The number of terms -/

open Classical in
theorem ell_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else 1 + F (a3 x) + F (tl x) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else 1 + ent s (a3 x) + ent s (tl x)) (by gdd [Fn.a3])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (a3_lt h), val _ (tl_lt h)]
/-- **The number of terms of x**, hereditarily in the last arguments. -/
noncomputable def ell (x : 𝔐.N) : 𝔐.N := ell_ex.choose x
theorem fn_ell : Fn fun v : Fin 1 → 𝔐.N => ell (v 0) := ell_ex.choose_spec.1
@[simp] theorem ell_zero : ell (0 : 𝔐.N) = 0 := by rw [ell, ell_ex.choose_spec.2, if_pos rfl]
theorem ell_ne {x : 𝔐.N} (h : x ≠ 0) : ell x = 1 + ell (a3 x) + ell (tl x) := by rw [ell, ell_ex.choose_spec.2, if_neg h]; rfl
open Classical in
theorem lo_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ x, P x ↔ x = 0 ∨ a1 x = 0 ∧ (a2 x = 0 ∨ a2 x = WeakBase.one') ∧ P (a3 x) ∧ P (tl x) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 ∨ a1 x = 0 ∧ (a2 x = 0 ∨ a2 x = WeakBase.one') ∧ ent s (a3 x) = 1 ∧ ent s (tl x) = 1 then 1 else 0) (by gdd [Fn.a1, Fn.a2, Fn.a3])
  refine ⟨fun x => F x = 1, by rdd [hF.app1], fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  beta_reduce
  by_cases x0 : x = 0
  · rw [h, if_pos (.inl x0)]; exact iff_of_true rfl (.inl x0)
  rw [h, ← val _ (a3_lt x0), ← val _ (tl_lt x0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- **Only φ_0 and φ_1 occur in x.** -/
def Lo (x : 𝔐.N) : Prop := lo_ex.choose x
theorem sig_lo : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Lo (v 0) := lo_ex.choose_spec.1
theorem lo_iff {x : 𝔐.N} : Lo x ↔ x = 0 ∨ a1 x = 0 ∧ (a2 x = 0 ∨ a2 x = WeakBase.one') ∧ Lo (a3 x) ∧ Lo (tl x) := lo_ex.choose_spec.2 x
theorem lo_zero : Lo (0 : 𝔐.N) := lo_iff.mpr (.inl rfl)
section
variable {a b c r x p : 𝔐.N}
theorem ell_tv (a b c r : 𝔐.N) : ell (tv a b c r) = 1 + ell c + ell r := by rw [ell_ne (tv_ne _ _ _ _), a3_tv, tl_tv]
theorem lo_tv : Lo (tv 0 b c r) ↔ (b = 0 ∨ b = WeakBase.one') ∧ Lo c ∧ Lo r := by rw [lo_iff]; simp
theorem lo_hd (h : Lo b) (b0 : b ≠ 0) (k : Lo r) : Lo (cons (hd b) r) ∧ ell (cons (hd b) r) = 1 + ell (a3 b) + ell r := by
  obtain ⟨h1, h2, h3, -⟩ := (lo_iff.mp h).resolve_left b0
  have e1 : a1 (cons (hd b) r) = a1 b := by simp [a1]
  have e2 : a2 (cons (hd b) r) = a2 b := by simp [a2]
  have e3 : a3 (cons (hd b) r) = a3 b := by simp [a3]
  refine ⟨lo_iff.mpr (.inr ?_), ?_⟩
  · rw [e1, e2, e3, tl_cons]; exact ⟨h1, h2, h3, k⟩
  · rw [ell_ne (cons_ne _ _), e3, tl_cons]
/-- **The number of terms is additive for the natural sum**, and the sum has only φ_0 and φ_1 if the parts do. -/
theorem lo_vs (h : Lo a) (k : Lo b) : Lo (vs a b) ∧ ell (vs a b) = ell a + ell b := by
  classical
  revert h k
  refine ind_sum2 (R := fun a b => Lo a → Lo b → Lo (vs a b) ∧ ell (vs a b) = ell a + ell b) (by odd [sig_lo.ap1, fn_vs.app2, fn_ell.app1]) (fun a b ih h k => ?_) a b
  by_cases a0 : a = 0
  · rw [a0, vs_zl, ell_zero, _root_.zero_add]; exact ⟨k, rfl⟩
  by_cases b0 : b = 0
  · rw [b0, vs_zr, ell_zero, _root_.add_zero]; exact ⟨h, rfl⟩
  have e : vs a b = if cV (cons (hd a) 0) (cons (hd b) 0) = .lt then cons (hd b) (vs a (tl b)) else cons (hd a) (vs (tl a) b) := by
    conv_lhs => rw [vs, vs_ex.choose_spec.2, if_neg a0, if_neg b0]
    rfl
  rw [e]; split_ifs
  · obtain ⟨i, j⟩ := ih a (tl b) (add_lt_add_right (tl_lt b0) a) h ((lo_iff.mp k).resolve_left b0).2.2.2
    obtain ⟨u, v⟩ := lo_hd k b0 i
    exact ⟨u, by rw [v, j, ell_ne b0]; ring⟩
  · obtain ⟨i, j⟩ := ih (tl a) b (add_lt_add_left (tl_lt a0) b) ((lo_iff.mp h).resolve_left a0).2.2.2 k
    obtain ⟨u, v⟩ := lo_hd h a0 i
    exact ⟨u, by rw [v, j, ell_ne a0]; ring⟩
theorem lo_one : Lo (WeakBase.one' : 𝔐.N) ∧ ell (WeakBase.one' : 𝔐.N) = 1 := ⟨lo_tv.mpr ⟨.inl rfl, lo_zero, lo_zero⟩, by rw [WeakBase.one', ell_tv, ell_zero]; ring⟩
theorem lo_om : Lo (vom : 𝔐.N) ∧ ell (vom : 𝔐.N) = 1 + 1 := ⟨lo_tv.mpr ⟨.inl rfl, lo_one.1, lo_zero⟩, by rw [vom, ell_tv, ell_zero, lo_one.2]; ring⟩
theorem lo_vS (h : Lo a) : Lo (vS a) ∧ ell (vS a) = ell a + 1 := by have := lo_vs h lo_one.1; rwa [lo_one.2] at this
theorem lo_vw (h : Lo a) : Lo (vw a) ∧ ell (vw a) = ell a + (1 + 1) := ⟨lo_tv.mpr ⟨.inl rfl, (lo_vS h).1, lo_zero⟩, by rw [vw, ell_tv, ell_zero, (lo_vS h).2]; ring⟩
theorem lo_ve (h : Lo a) : Lo (ve a) ∧ ell (ve a) = ell a + (1 + 1) := ⟨lo_tv.mpr ⟨.inr rfl, (lo_vS h).1, lo_zero⟩, by rw [ve, ell_tv, ell_zero, (lo_vS h).2]; ring⟩
theorem lo_vk (n : 𝔐.N) : Lo (vk n) ∧ ell (vk n) = n := by
  refine strong1 (R := fun n => Lo (vk n) ∧ ell (vk n) = n) (by gdd [sig_lo.ap1, fn_vk.app1, fn_ell.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero, ell_zero]; exact ⟨lo_zero, rfl⟩
  · obtain ⟨i, j⟩ := ih n (lt_succ_self n)
    rw [vk_succ, ell_tv, j, ell_zero]; exact ⟨lo_tv.mpr ⟨.inl rfl, lo_zero, i⟩, by ring⟩

/-- For a derivation: at most three times its code. -/
theorem lo_dO (d : 𝔐.N) : Der d → Lo (dO d) ∧ ell (dO d) ≤ (1 + 1 + 1) * d := by
  refine strong1 (R := fun d => Der d → Lo (dO d) ∧ ell (dO d) ≤ (1 + 1 + 1) * d) (by gdd [sig_der.ap1, sig_lo.ap1, fn_dO.app1, fn_ell.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have one {e x : 𝔐.N} (i : Lo (dO e) ∧ ell (dO e) ≤ (1 + 1 + 1) * e) (l : e + 0 + 1 ≤ x) : Lo (vS (dO e)) ∧ ell (vS (dO e)) ≤ (1 + 1 + 1) * x := by
    obtain ⟨a, b⟩ := lo_vS i.1
    refine ⟨a, ?_⟩; rw [b]
    exact (add_le_add_left i.2 1).trans (((le_iff _ _).mpr ⟨1 + 1, by ring⟩).trans (mul_le _ _ _ _ le_rfl l))
  have two {e f x y : 𝔐.N} (i : Lo (dO e) ∧ ell (dO e) ≤ (1 + 1 + 1) * e) (j : Lo (dO f) ∧ ell (dO f) ≤ (1 + 1 + 1) * f) (l : e + f + 1 ≤ x) (hy : y ≤ ell (vs (dO e) (dO f)) + (1 + 1)) : y ≤ (1 + 1 + 1) * x := by
    rw [(lo_vs i.1 j.1).2] at hy
    exact (hy.trans (add_le_add_left (add_le_add i.2 j.2) _)).trans (((le_iff _ _).mpr ⟨1, by ring⟩).trans (mul_le _ _ _ _ le_rfl l))
  have base {x y : 𝔐.N} (l : 0 + 0 + 1 ≤ x) (hy : y ≤ 1 + 1) : y ≤ (1 + 1 + 1) * x := hy.trans (((le_iff _ _).mpr ⟨1, by ring⟩ : (1 : 𝔐.N) + 1 ≤ (1 + 1 + 1) * (0 + 0 + 1)).trans (mul_le _ _ _ _ le_rfl l))
  have g := Fnf.dn_gt (𝔐 := 𝔐)
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, X, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax]; exact ⟨lo_one.1, base ((add_le_add_left (add_le_add zero_le zero_le) 1).trans (g _ _ _ _ _ _)) (by rw [lo_one.2]; exact le_self_add)⟩
  · rw [dO_or]; exact one (i4 (der_or.mp h).2.2) (g _ _ _ _ _ _)
  · have a := i4 (der_and.mp h).2.1; have b := i5 (der_and.mp h).2.2
    rw [dO_and]; have c := lo_vS (lo_vs a.1 b.1).1; exact ⟨c.1, two a b (g _ _ _ _ _ _) (by rw [c.2]; exact add_le_add_right le_self_add _)⟩
  · rw [dO_exi]; exact one (i4 (der_ex.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_all]; exact one (i4 (der_all.mp h).2.1) (g _ _ _ _ _ _)
  · have a := i4 (der_ind.mp h).2.2.1; have b := i5 (der_ind.mp h).2.2.2.1
    rw [dO_ind]; have c := lo_vw (lo_vs a.1 b.1).1; exact ⟨c.1, two a b (g _ _ _ _ _ _) c.2.le⟩
  · have a := i4 (der_cut.mp h).2.1; have b := i5 (der_cut.mp h).2.2
    rw [dO_cut]; have c := lo_vS (lo_vs a.1 b.1).1; exact ⟨c.1, two a b (g _ _ _ _ _ _) (by rw [c.2]; exact add_le_add_right le_self_add _)⟩
  · rw [dO_xs]; exact ⟨lo_om.1, base (g _ _ _ _ _ _) lo_om.2.le⟩
  · rw [dO_me]; exact one (i4 (der_me.mp h).2) (g _ _ _ _ _ _)
  · rw [dO_nm]; exact one (i4 (der_nm.mp h).2) (g _ _ _ _ _ _)
  · rw [dO_es]; exact one (i4 (der_es.mp h).2.2) (g _ _ _ _ _ _)
  · rw [dO_as]; exact one (i4 (der_as.mp h).2.1) (g _ _ _ _ _ _)
/-- **For a closed tree: at most three times its weight.** -/
theorem lo_tO {s : Bool} : ∀ T : 𝔐.N, Gd s T → Lo (tO T) ∧ ell (tO T) ≤ (1 + 1 + 1) * wg T := by
  have up {x y : 𝔐.N} (h : x ≤ (1 + 1 + 1) * y) : x + (1 + 1) ≤ (1 + 1 + 1) * (y + 1) := (add_le_add_left h _).trans ((le_iff _ _).mpr ⟨1, by ring⟩)
  have K {s : Bool} (E : s = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → Lo (tO (sE U)) ∧ ell (tO (sE U)) ≤ (1 + 1 + 1) * wg (sE U)) : ∀ T : 𝔐.N, Gd s T → Lo (tO T) ∧ ell (tO T) ≤ (1 + 1 + 1) * wg T := by
    refine tree_ind (R := fun T => Lo (tO T) ∧ ell (tO T) ≤ (1 + 1 + 1) * wg T) (by gdd [sig_lo.ap1, fn_tO.app1, fn_ell.app1, fn_wg.app1]) ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ h; rw [tO_L, wg_L]; exact lo_dO d h
    · intro _ C _ _; rw [tO_I, wg_I, (lo_vk _).2]; exact ⟨(lo_vk _).1, by unfold f3 f2; exact (le_iff _ _).mpr ⟨fr C + fr C + fr C + fr C + (1 + 1 + 1 + 1 + 1), by ring⟩⟩
    · intro _ C m _ _ _; rw [tO_J, wg_J, (lo_vk _).2]; exact ⟨(lo_vk _).1, by unfold f2; exact (le_iff _ _).mpr ⟨fr C + fr C + fr C + fr C + (1 + 1 + 1), by ring⟩⟩
    · intro U _ i; rw [tO_R, wg_R, (lo_vw i.1).2]; exact ⟨(lo_vw i.1).1, up i.2⟩
    · intro C U V _ _ _ i k; rw [tO_K, wg_K, (lo_vs i.1 k.1).2]; exact ⟨(lo_vs i.1 k.1).1, (add_le_add i.2 k.2).trans ((le_iff _ _).mpr ⟨(1 + 1 + 1) * fr C, by ring⟩)⟩
  refine K fun _ U h _ => ?_
  have i := K (s := false) (fun h => by cases h) U h
  rw [tO_E, wg_E, (lo_ve i.1).2]; exact ⟨(lo_ve i.1).1, up i.2⟩
end

/-! ### The rows of a sum -/

/-- The rows of the kid for the first term of y. -/
noncomputable def ky (y : 𝔐.N) : 𝔐.N := RR 0 (rea 0 (aV y))
theorem fn_ky : Fn fun v : Fin 1 → 𝔐.N => ky (v 0) := by unfold ky aV gE; rdd [fn_RR.app2, fn_rea.app2, Fn.mv, fn_sV.app1, Fn.a1, Fn.a2, Fn.a3]
open Classical in
theorem ta_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ q y, F q y = if y = 0 then 0 else q + leng (ky y) + F q (tl y) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun q y s => if y = 0 then 0 else q + leng (ky y) + ent s (pair q (tl y))) (by gdd [fn_leng.app1, fn_ky.app1])
  refine ⟨F, hF, fun q y => ?_⟩
  obtain ⟨s, h, val⟩ := e q y
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (tl_lt h) q)]
/-- **The rows for the terms of y**, with q rows before each kid. -/
noncomputable def ta (q y : 𝔐.N) : 𝔐.N := ta_ex.choose q y
theorem fn_ta : Fn fun v : Fin 2 → 𝔐.N => ta (v 0) (v 1) := ta_ex.choose_spec.1
@[simp] theorem ta_zero (q : 𝔐.N) : ta q 0 = 0 := by rw [ta, ta_ex.choose_spec.2, if_pos rfl]
section
variable {q q' x y d i w L o K xs p : 𝔐.N}
theorem ta_ne (h : y ≠ 0) (q : 𝔐.N) : ta q y = q + leng (ky y) + ta q (tl y) := by rw [ta, ta_ex.choose_spec.2, if_neg h]; rfl
theorem ta_mono (h : q ≤ q') (y : 𝔐.N) : ta q y ≤ ta q' y := by
  refine strong1 (R := fun y => ta q y ≤ ta q' y) (by gdd [fn_ta.app2]) (fun y ih => ?_) y
  by_cases y0 : y = 0
  · rw [y0, ta_zero, ta_zero]
  · rw [ta_ne y0, ta_ne y0]; exact add_le_add (add_le_add h le_rfl) (ih _ (tl_lt y0))
theorem leng_sV (h : y ≠ 0) : leng (sV y) = leng (sV (tl y)) + 1 := by conv_lhs => rw [sV_ne h, tm, leng_cons]
theorem leng_rs (y : 𝔐.N) : leng (real 0 (sV y)) = leng (sV y) := by
  refine strong1 (R := fun y => leng (real 0 (sV y)) = leng (sV y)) (by gdd [fn_leng.app1, fn_real.app2, fn_sV.app1]) (fun y ih => ?_) y
  by_cases y0 : y = 0
  · rw [y0, sV_zero, real_nil, leng_nil]
  · rw [leng_sV y0]; conv_lhs => rw [sV_ne y0, real_some, leng_cons, ih _ (tl_lt y0)]
/-- The letters of the word of such a sum are the numbers of its terms. -/
theorem wsh_digs (d : 𝔐.N) : ∀ y i w : 𝔐.N, i + leng (sV y) ≤ d → wsh d w (digs d i (sV y)) = digs d i (sV y) := by
  refine strong3 (R := fun y i w => i + leng (sV y) ≤ d → wsh d w (digs d i (sV y)) = digs d i (sV y)) (by gdd [fn_leng.app1, fn_wsh.app3, fn_digs.app3, fn_sV.app1]) fun y ih i w h => ?_
  by_cases y0 : y = 0
  · rw [y0, sV_zero, digs_nil, wsh_nil]
  have h' : i + 1 + leng (sV (tl y)) ≤ d := by rw [leng_sV y0] at h; rw [add_assoc, add_comm 1]; exact h
  have l : i < d := (lt_succ_self i).trans_le (le_self_add.trans h')
  have j w := ih _ (tl_lt y0) (i + 1) w h'
  have e : digs d i (sV y) = cons i (digs d (i + 1) (sV (tl y))) := by
    rw [sV_ne y0, digs_tm, dig, pwW_zero, wtg_nil, wjoin, app_cons, app_nil, j]
  rw [e, wsh_cons, if_pos l, j]
theorem digs_sV (h : i + leng (sV y) ≤ d) (y0 : y ≠ 0) : digs d i (sV y) = cons i (digs d (i + 1) (sV (tl y))) := by
  have h' : i + 1 + leng (sV (tl y)) ≤ d := by rw [leng_sV y0] at h; rw [add_assoc, add_comm 1]; exact h
  rw [sV_ne y0, digs_tm, dig, pwW_zero, wtg_nil, wjoin, app_cons, app_nil, leng_cons, leng_nil, wsh_digs d _ _ _ h']
/-- The rows for the word, if K has the rows of the kids from the place i on. -/
theorem leng_wr (L o d K : 𝔐.N) : ∀ y i xs : 𝔐.N, i + leng (sV y) ≤ d → (∀ r, r < leng (sV y) → nth K (i + r) = nth (Rl 0 (real 0 (sV y))) r) → leng (wr (dat L o d K) xs (digs d i (sV y))) = ta (leng L) y := by
  refine strong3 (R := fun y i xs => i + leng (sV y) ≤ d → (∀ r, r < leng (sV y) → nth K (i + r) = nth (Rl 0 (real 0 (sV y))) r) → leng (wr (dat L o d K) xs (digs d i (sV y))) = ta (leng L) y)
    (by gdd [fn_leng.app1, fn_nth.app2, fn_Rl.app2, fn_real.app2, fn_wr.app3, fn_digs.app3, fn_sV.app1, fn_ta.app2]) fun y ih i xs h a => ?_
  by_cases y0 : y = 0
  · rw [y0, sV_zero, digs_nil, wr_nil, leng_nil, ta_zero]
  have h' : i + 1 + leng (sV (tl y)) ≤ d := by rw [leng_sV y0] at h; rw [add_assoc, add_comm 1]; exact h
  have l : i < d := (lt_succ_self i).trans_le (le_self_add.trans h')
  have R : Rl 0 (real 0 (sV y)) = cons (ky y) (Rl 0 (real 0 (sV (tl y)))) := by rw [sV_ne y0, real_some, Rl_cons]; rfl
  have k0 : nth K i = ky y := by
    have := a 0 (by rw [leng_sV y0]; exact zero_le.trans_lt (lt_succ_self _))
    rwa [_root_.add_zero, R, Skl.nth_hd (cons_ne _ _), hd_cons] at this
  rw [digs_sV h y0, wr_cons, Skl.leng_app, Urd.leng_kid l, k0, ta_ne y0]
  congr 1
  refine ih _ (tl_lt y0) _ _ h' fun r hr => ?_
  have := a (r + 1) (by rw [leng_sV y0]; exact add_lt_add_left hr 1)
  rw [R, Skl.nth_tl (cons_ne _ _), tl_cons] at this
  rw [← this, add_assoc, add_comm 1 r]

/-- The number of rows of L for operands with a and b rows. -/
noncomputable def lb (a b : 𝔐.N) : 𝔐.N := Urd.tbl 0 + (nu 4 + (a + b))
/-- **The number of rows of a move whose kids are the terms of y.** -/
theorem leng_mv (p q y : 𝔐.N) : leng (RR 0 (rea 0 (mv 0 p q (sV y)))) = leng (RR 0 (rea 0 p)) + lb (leng (RR 0 (rea 0 p))) (leng (RR 0 (rea 0 q))) + ta (lb (leng (RR 0 (rea 0 p))) (leng (RR 0 (rea 0 q)))) y := by
  have m0 : mns (0 : 𝔐.N) 0 = 0 := by have := mns_add (le_refl (0 : 𝔐.N)); rwa [_root_.zero_add] at this
  rw [rea_mv, m0, rais_zero, RR_mov, mvR, Skl.leng_app, leng_rs, leng_wr _ _ _ _ y 0 0 (by rw [_root_.zero_add]) (fun r _ => by rw [_root_.zero_add]), frs, Skl.leng_app, Urd.leng_Lb, Urd.leng_Lb]; rfl
theorem leng_ky (y : 𝔐.N) : leng (ky y) = leng (RR 0 (rea 0 (gE (sV (a1 y))))) + lb (leng (RR 0 (rea 0 (gE (sV (a1 y)))))) (leng (RR 0 (rea 0 (gE (sV (a2 y)))))) + ta (lb (leng (RR 0 (rea 0 (gE (sV (a1 y)))))) (leng (RR 0 (rea 0 (gE (sV (a2 y))))))) (a3 y) :=
  leng_mv _ _ _

/-- The rows for the first two arguments 0 and 1, and for the seed. -/
noncomputable def c1 : 𝔐.N := leng (RR 0 (rea 0 (gE (sV (0 : 𝔐.N))))) + leng (RR 0 (rea 0 (gE (sV (WeakBase.one' : 𝔐.N))))) + leng (RR 0 (rea 0 (0 : 𝔐.N)))
noncomputable def c2 : 𝔐.N := c1 + lb c1 c1
theorem lb_mono {a b : 𝔐.N} (h : a ≤ c1) (k : b ≤ c1) : lb a b ≤ c2 := (add_le_add_right (add_le_add_right (add_le_add h k) _) _).trans le_add_self
/-- **The rows for the terms of y are at most a constant for each term.** -/
theorem ta_le (y : 𝔐.N) : Lo y → ta c2 y ≤ (c2 + c2 + c2) * ell y := by
  refine strong1 (R := fun y => Lo y → ta c2 y ≤ (c2 + c2 + c2) * ell y) (by gdd [sig_lo.ap1, fn_ta.app2, fn_ell.app1]) (fun y ih h => ?_) y
  by_cases y0 : y = 0
  · rw [y0, ta_zero]; exact zero_le
  obtain ⟨h1, h2, h3, h4⟩ := (lo_iff.mp h).resolve_left y0
  have i := ih _ (a3_lt y0) h3
  have j := ih _ (tl_lt y0) h4
  have a : leng (RR 0 (rea 0 (gE (sV (a1 y))))) ≤ c1 := by rw [h1]; exact le_self_add.trans le_self_add
  have b : leng (RR 0 (rea 0 (gE (sV (a2 y))))) ≤ c1 := by rcases h2 with h2 | h2 <;> rw [h2]; exacts [le_self_add.trans le_self_add, le_add_self.trans le_self_add]
  rw [ta_ne y0, leng_ky, ell_ne y0]
  have B := lb_mono a b
  calc _ ≤ c2 + (c2 + c2 + (c2 + c2 + c2) * ell (a3 y)) + (c2 + c2 + c2) * ell (tl y) :=
        add_le_add (add_le_add_right (add_le_add (add_le_add (a.trans le_self_add) B) ((ta_mono B _).trans i)) _) j
    _ = _ := by ring

/-! ### The tape -/

/-- **The tape of a notation.** -/
noncomputable def fT (x : 𝔐.N) : 𝔐.N := app stm (RR 0 (phS x))
theorem fn_fT : Fn fun v : Fin 1 → 𝔐.N => fT (v 0) := by unfold fT; rdd [fn_app.app2, fn_RR.app2, fn_phS.app1]
/-- **The number of rows** is at most c + C·ell x. -/
theorem leng_fT (h : Lo x) : leng (fT x) ≤ leng (stm : 𝔐.N) + (c2 + c2) + (c2 + c2 + c2) * ell x := by
  have a : leng (RR 0 (rea 0 (0 : 𝔐.N))) ≤ c1 := le_add_self
  have B := lb_mono a a
  rw [fT, Skl.leng_app, phS, gE, leng_mv, add_assoc (leng (stm : 𝔐.N))]
  exact add_le_add_right (add_le_add (add_le_add (a.trans le_self_add) B) ((ta_mono B _).trans (ta_le x h))) _
/-- It is recognized. -/
theorem rcg_fT (h : NFV x) : Rcg (fT x) := (Urd.parse_value (leg_ph h)).1
/-- It is a list. -/
theorem ls_fT (h : NFV x) : Ls (fT x) := by unfold fT; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (leg_ph h) 0).1.1
/-- **The order of the tapes is the order of the notations.** -/
theorem clt_fT (h : NFV x) (k : NFV y) : cLt (fT x) (fT y) ↔ vLt x y := by
  rw [cLt_iff, sLt, fT, fT, (Urd.parse_value (leg_ph h)).2, (Urd.parse_value (leg_ph k)).2]
  exact sLt_ph h k
end
end LogicUnity.CrossRepo.WeakBase.Gts.Fns
