import LogicUnity.CrossRepo.RoadWeakBaseRstMore

/-!
# WEAK BASE, unique reading, part 1: lists, rows and their first entries, in every model of RCA₀

* Parts of lists: `app_as`, `app_cl`, `app_inj`, `tak_app`, `drp_app`.
* `fe r`, `ff r`: the first and the fourth entry of a row. `Wr r`: r is a row with a list of entries. `Gr r`: moreover r is not of the form (0,·,·,3,…).
* `All G Z`: Z is a list, and each row of it has G. `Wt = All Wr`, `Gd = All Gr`.
* The renamings: what they do with the first and the fourth entry (`nth_act`, `fe_rrow`, `ff_rrow`), and that `tunr`, `tdn` undo `trel`, `tup` on tapes of rows (`unr_rel`, `dn_up`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Urd
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {a b c a' b' l k n m i j w z p q r x y d o W V Z X Y : 𝔐.N}

/-! ### Numbers -/

theorem nu_lt : ∀ {i j : ℕ}, i < j → (nu i : 𝔐.N) < nu j
  | i, 0, h => absurd h (Nat.not_lt_zero _)
  | i, j+1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (nu_lt h).trans (lt_succ_self _)
    · exact lt_succ_self _
theorem nu_ne {i j : ℕ} (h : i ≠ j) : (nu i : 𝔐.N) ≠ nu j := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact (nu_lt h).ne
  · exact (nu_lt h).ne'
theorem nu_add (i : ℕ) : ∀ j : ℕ, (nu (i + j) : 𝔐.N) = nu i + nu j
  | 0 => (RCA0.add_zero _).symm
  | j+1 => by rw [← Nat.add_assoc, nu, nu_add i j, nu, add_assoc]
theorem thr_nu : (thr : 𝔐.N) = nu 3 := by simp [nu, thr]
theorem nu_zero : (nu 0 : 𝔐.N) = 0 := rfl
theorem thr_ne : (thr : 𝔐.N) ≠ 0 := by rw [thr_nu]; exact nu_ne (j := 0) (by decide)
theorem thr_pos : (0 : 𝔐.N) < thr := pos_iff_ne_zero.mpr thr_ne

theorem hd_zero : hd (0 : 𝔐.N) = 0 := le_antisymm (hd_le 0) _root_.zero_le
theorem tl_zero : tl (0 : 𝔐.N) = 0 := le_antisymm (tl_le 0) _root_.zero_le

/-! ### Lists -/

theorem app_cs (h : w ≠ 0) (z : 𝔐.N) : app w z = cons (hd w) (app (tl w) z) := Skl.app_ne h z
theorem app_as (a b c : 𝔐.N) : app (app a b) c = app a (app b c) := by
  refine strong1 (R := fun a => app (app a b) c = app a (app b c)) (by rdd [fn_app.app2]) (fun a ih => ?_) a
  by_cases h : a = 0
  · rw [h, app_nil, app_nil]
  · rw [app_cs h, app_cs h, app_cons, ih _ (tl_lt h)]
theorem app_cl (h : app a b = app a c) : b = c := by
  refine strong1 (R := fun a => app a b = app a c → b = c) (by rdd [fn_app.app2]) (fun a ih h => ?_) a h
  by_cases a0 : a = 0
  · rwa [a0, app_nil, app_nil] at h
  · rw [app_cs a0, app_cs a0, cons_inj] at h; exact ih _ (tl_lt a0) h.2
theorem ls_ne (h : Ls w) (w0 : w ≠ 0) : w = cons (hd w) (tl w) ∧ Ls (tl w) := (ls_iff.mp h).resolve_left w0
theorem ls_app (h : Ls a) (k : Ls b) : Ls (app a b) := by
  refine strong1 (R := fun a => Ls a → Ls (app a b)) (by rdd [sig_ls.ap1, fn_app.app2]) (fun a ih h => ?_) a h
  by_cases a0 : a = 0
  · rwa [a0, app_nil]
  · rw [app_cs a0, ls_cons]; exact ih _ (tl_lt a0) (ls_ne h a0).2
theorem app_zero (h : Ls a) : app a 0 = a := by
  refine strong1 (R := fun a => Ls a → app a 0 = a) (by rdd [sig_ls.ap1, fn_app.app2]) (fun a ih h => ?_) a h
  by_cases a0 : a = 0
  · rw [a0, app_nil]
  · rw [app_cs a0, ih _ (tl_lt a0) (ls_ne h a0).2, ← (ls_ne h a0).1]
theorem app_inj (h : Ls a) (h' : Ls a') (l : leng a = leng a') (e : app a b = app a' b') : a = a' ∧ b = b' := by
  have key : a = a' := by
    refine strong2 (R := fun a a' => Ls a → Ls a' → leng a = leng a' → app a b = app a' b' → a = a') (by rdd [sig_ls.ap1, fn_app.app2, fn_leng.app1]) (fun a ih a' h h' l e => ?_) a a' h h' l e
    by_cases a0 : a = 0
    · rw [a0, leng_nil] at l; rw [a0, leng_eq_zero.mp l.symm]
    · have a0' : a' ≠ 0 := fun k => a0 (leng_eq_zero.mp (by rw [l, k, leng_nil]))
      rw [app_cs a0, app_cs a0', cons_inj] at e
      rw [leng_ne a0, leng_ne a0'] at l
      rw [(ls_ne h a0).1, (ls_ne h' a0').1, e.1, ih _ (tl_lt a0) _ (ls_ne h a0).2 (ls_ne h' a0').2 (add_right_cancel l) e.2]
  exact ⟨key, app_cl (by rw [e, key])⟩
theorem tak_app (l k n : 𝔐.N) : tak (app l k) (leng l + n) = app l (tak k n) := by
  refine strong1 (R := fun l => tak (app l k) (leng l + n) = app l (tak k n)) (by rdd [fn_app.app2, fn_tak.app2, fn_leng.app1]) (fun l ih => ?_) l
  by_cases h : l = 0
  · rw [h, app_nil, app_nil, leng_nil, _root_.zero_add]
  · rw [app_cs h, app_cs h, leng_ne h, add_right_comm, tak_cons, ih _ (tl_lt h)]
theorem drp_app (l k n : 𝔐.N) : drp (app l k) (leng l + n) = drp k n := by
  refine strong1 (R := fun l => drp (app l k) (leng l + n) = drp k n) (by rdd [fn_app.app2, fn_drp.app2, fn_leng.app1]) (fun l ih => ?_) l
  by_cases h : l = 0
  · rw [h, app_nil, leng_nil, _root_.zero_add]
  · rw [app_cs h, leng_ne h, add_right_comm, drp_cons, ih _ (tl_lt h)]
theorem tak_leng (h : Ls l) (k : 𝔐.N) : tak (app l k) (leng l) = l := by have := tak_app l k 0; rwa [RCA0.add_zero, tak_zero, app_zero h] at this
theorem drp_leng (l k : 𝔐.N) : drp (app l k) (leng l) = k := by have := drp_app l k 0; rwa [RCA0.add_zero, drp_zero] at this
theorem tak_drp (h : Ls l) : ∀ i, app (tak l i) (drp l i) = l := by
  refine fun i => strong2 (R := fun l i => Ls l → app (tak l i) (drp l i) = l) (by rdd [fn_app.app2, fn_tak.app2, fn_drp.app2, sig_ls.ap1]) (fun l ih i h => ?_) l i h
  by_cases l0 : l = 0
  · rw [l0, tak_nil, drp_nil, app_nil]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [tak_zero, drp_zero, app_nil]
  · rw [tak_ne l0, drp_ne l0, app_cons, ih _ (tl_lt l0) _ (ls_ne h l0).2, ← (ls_ne h l0).1]
theorem ls_tak (h : Ls l) (i : 𝔐.N) : Ls (tak l i) := by
  refine strong2 (R := fun l i => Ls l → Ls (tak l i)) (by rdd [fn_tak.app2, sig_ls.ap1]) (fun l ih i h => ?_) l i h
  by_cases l0 : l = 0
  · rw [l0, tak_nil]; exact ls_nil
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [tak_zero]; exact ls_nil
  · rw [tak_ne l0, ls_cons]; exact ih _ (tl_lt l0) _ (ls_ne h l0).2
theorem app_ne0 (h : a ≠ 0) (b : 𝔐.N) : app a b ≠ 0 := by rw [app_cs h]; exact cons_ne _ _
theorem hd_app (h : a ≠ 0) (b : 𝔐.N) : hd (app a b) = hd a := by rw [app_cs h, hd_cons]
theorem nth_app1 (h : k < leng w) (z : 𝔐.N) : nth (app w z) k = nth w k := Skl.nth_app1 h z
theorem nth_app2 (w z r : 𝔐.N) : nth (app w z) (leng w + r) = nth z r := Skl.nth_app2 w z r
theorem nth_none (l i : 𝔐.N) : leng l ≤ i → nth l i = 0 := by
  refine strong2 (R := fun l i => leng l ≤ i → nth l i = 0) (by rdd [fn_leng.app1, fn_nth.app2]) (fun l ih i h => ?_) l i
  by_cases l0 : l = 0
  · rw [nth_def, if_pos l0]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · exact absurd (leng_eq_zero.mp (le_antisymm h _root_.zero_le)) l0
  · rw [nth_ne l0]; rw [leng_ne l0] at h; exact ih _ (tl_lt l0) _ (le_of_add_le_add_right h)
theorem lt_app (h : k < leng (app a b)) : k < leng a ∨ ∃ r, r < leng b ∧ k = leng a + r := by
  rcases lt_or_ge k (leng a) with q | q
  · exact .inl q
  · refine .inr ⟨mns k (leng a), ?_, (mns_add q).symm⟩
    rw [Skl.leng_app, ← mns_add q] at h; exact lt_of_add_lt_add_left h

/-! ### Rows, tapes -/

/-- The first entry and the fourth entry of a row. -/
noncomputable def fe (r : 𝔐.N) : 𝔐.N := hd (hd r)
noncomputable def ff (r : 𝔐.N) : 𝔐.N := hd (tl (tl (tl (hd r))))
/-- r is a row. -/
def Wr (r : 𝔐.N) : Prop := r = cons (hd r) (tl r) ∧ Ls (hd r)
/-- r is a row, but not of the form (0,·,·,3,…). -/
def Gr (r : 𝔐.N) : Prop := Wr r ∧ ¬ (fe r = 0 ∧ ff r = thr)
/-- Z is a list, and each member has G. -/
def All (G : 𝔐.N → Prop) (Z : 𝔐.N) : Prop := Ls Z ∧ ∀ n, n < leng Z → G (nth Z n)
def Wt (Z : 𝔐.N) : Prop := All Wr Z
def Gd (Z : 𝔐.N) : Prop := All Gr Z
theorem sig_wr : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Wr (v 0) := by unfold Wr; tdd [sig_ls.ap1]
theorem sig_gr : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gr (v 0) := by unfold Gr fe ff; tdd [sig_wr.ap1]
theorem sig_wt : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Wt (v 0) := by unfold Wt All; rdd [sig_ls.ap1, sig_wr.ap1, fn_leng.app1, fn_nth.app2]
theorem sig_gd : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gd (v 0) := by unfold Gd All; rdd [sig_ls.ap1, sig_gr.ap1, fn_leng.app1, fn_nth.app2]

section
variable {G G' : 𝔐.N → Prop}
theorem All.nil : All G 0 := ⟨ls_nil, fun _ h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩
theorem All.app (h : All G a) (k : All G b) : All G (app a b) := ⟨ls_app h.1 k.1, fun n l => by
  rcases lt_app l with l | ⟨r, l', rfl⟩
  · rw [nth_app1 l]; exact h.2 n l
  · rw [nth_app2]; exact k.2 r l'⟩
theorem All.cons (h : G r) (k : All G Z) : All G (cons r Z) := ⟨ls_cons.mpr k.1, fun n l => by
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rwa [nth_zero]
  · rw [nth_succ]; rw [leng_cons] at l; exact k.2 n (lt_of_add_lt_add_right l)⟩
theorem All.mono (h : All G Z) (k : ∀ r, G r → G' r) : All G' Z := ⟨h.1, fun n l => k _ (h.2 n l)⟩
theorem All.hd (h : All G Z) (Z0 : Z ≠ 0) : G (hd Z) := by
  have := h.2 0 (by rw [leng_ne Z0]; exact (lt_succ_le _ _).mpr _root_.zero_le)
  rwa [Skl.nth_hd Z0] at this
theorem All.tl (h : All G Z) : All G (tl Z) := by
  by_cases Z0 : Z = 0
  · rw [Z0, tl_zero]; exact .nil
  · exact ⟨(ls_ne h.1 Z0).2, fun n l => by have := h.2 (n + 1) (by rw [leng_ne Z0]; exact add_lt_add_left l 1); rwa [nth_ne Z0] at this⟩
end
theorem Gd.wt (h : Gd Z) : Wt Z := h.mono fun _ k => k.1

/-! ### The renamings on rows -/

theorem ract_w (p : 𝔐.N) (h : w ≠ 0) : ract p w = cons (eact p (hd w)) (ract p (tl w)) := ract_ex.choose_spec.2.2 p w h
theorem hd_ract (e : eact p 0 = 0) (w : 𝔐.N) : hd (ract p w) = eact p (hd w) := by
  by_cases h : w = 0
  · rw [h, ract_nil, hd_zero, e]
  · rw [ract_w p h, hd_cons]
theorem tl_ract (p w : 𝔐.N) : tl (ract p w) = ract p (tl w) := by
  by_cases h : w = 0
  · rw [h, ract_nil, tl_zero, ract_nil]
  · rw [ract_w p h, tl_cons]
theorem hd_rrow (p r : 𝔐.N) : hd (rrow p r) = ract p (hd r) := by
  rw [rrow]; split_ifs with h
  · rw [h, hd_zero, ract_nil]
  · rw [hd_cons]
theorem fe_rrow (e : eact p 0 = 0) (r : 𝔐.N) : fe (rrow p r) = eact p (fe r) := by rw [fe, hd_rrow, hd_ract e]; rfl
theorem ff_rrow (e : eact p 0 = 0) (r : 𝔐.N) : ff (rrow p r) = eact p (ff r) := by rw [ff, hd_rrow, tl_ract, tl_ract, tl_ract, hd_ract e]; rfl
theorem nth_act (p V n : 𝔐.N) : nth (act p V) n = rrow p (nth V n) := by
  refine strong2 (R := fun V n => nth (act p V) n = rrow p (nth V n)) (by rdd [fn_nth.app2, fn_act.app2, fn_rrow.app2]) (fun V ih n => ?_) V n
  by_cases h : V = 0
  · rw [h, act_nil, nth_def, if_pos rfl, rrow, if_pos rfl]
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [act_ne p h, nth_zero, Skl.nth_hd h]
  · rw [act_ne p h, nth_succ, nth_ne h, ih _ (tl_lt h)]
theorem ls_ract (h : Ls w) (p : 𝔐.N) : Ls (ract p w) := by
  refine strong1 (R := fun w => Ls w → Ls (ract p w)) (by rdd [sig_ls.ap1, fn_ract.app2]) (fun w ih h => ?_) w h
  by_cases w0 : w = 0
  · rw [w0, ract_nil]; exact ls_nil
  · rw [ract_w p w0, ls_cons]; exact ih _ (tl_lt w0) (ls_ne h w0).2
theorem ls_act (h : Ls V) (p : 𝔐.N) : Ls (act p V) := by
  refine strong1 (R := fun V => Ls V → Ls (act p V)) (by rdd [sig_ls.ap1, fn_act.app2]) (fun V ih h => ?_) V h
  by_cases V0 : V = 0
  · rw [V0, act_nil]; exact ls_nil
  · rw [act_ne p V0, ls_cons]; exact ih _ (tl_lt V0) (ls_ne h V0).2
theorem wr_ne (h : Wr r) : r ≠ 0 := fun k => by have := h.1; rw [k] at this; exact cons_ne _ _ this.symm
theorem wr_rrow (h : Wr r) (p : 𝔐.N) : Wr (rrow p r) := by
  rw [rrow, if_neg (wr_ne h)]; exact ⟨by rw [hd_cons, tl_cons], by rw [hd_cons]; exact ls_ract h.2 p⟩
theorem act0 (p : 𝔐.N) : act p V = 0 ↔ V = 0 := by rw [← leng_eq_zero, leng_act, leng_eq_zero]
theorem act_app (p a b : 𝔐.N) : act p (app a b) = app (act p a) (act p b) := by
  refine strong1 (R := fun a => act p (app a b) = app (act p a) (act p b)) (by rdd [fn_act.app2, fn_app.app2]) (fun a ih => ?_) a
  by_cases h : a = 0
  · rw [h, app_nil, act_nil, app_nil]
  · rw [app_cs h, act_ne p (cons_ne _ _), hd_cons, tl_cons, ih _ (tl_lt h), act_ne p h, app_cons]
/-- If each member of V has G, and the renaming takes G to G′, then each member of the renamed tape has G′. -/
theorem all_act {G G' : 𝔐.N → Prop} (h : All G V) (k : ∀ r, G r → G' (rrow p r)) : All G' (act p V) := ⟨ls_act h.1 p, fun n l => by rw [nth_act]; rw [leng_act] at l; exact k _ (h.2 n l)⟩

theorem act_act {p q : 𝔐.N} (e : ∀ x, eact q (eact p x) = x) (h : Wt V) : act q (act p V) = V := by
  have a : ∀ w, Ls w → ract q (ract p w) = w := by
    refine strong1 (R := fun w => Ls w → ract q (ract p w) = w) (by rdd [sig_ls.ap1, fn_ract.app2]) fun w ih h => ?_
    by_cases w0 : w = 0
    · rw [w0, ract_nil, ract_nil]
    · rw [ract_w p w0, ract_cons, e, ih _ (tl_lt w0) (ls_ne h w0).2, ← (ls_ne h w0).1]
  refine strong1 (R := fun V => Wt V → act q (act p V) = V) (by rdd [sig_wt.ap1, fn_act.app2]) (fun V ih h => ?_) V h
  by_cases V0 : V = 0
  · rw [V0, act_nil, act_nil]
  · have r := h.hd V0
    rw [act_ne p V0, rrow, if_neg (wr_ne r), act_cons, a _ r.2, ih _ (tl_lt V0) h.tl, ← r.1, ← (ls_ne h.1 V0).1]
theorem mns_ad (x d : 𝔐.N) : mns (x + d) d = x := add_left_cancel (a := d) (by rw [mns_add le_add_self, add_comm])
theorem unr_rel (c d : 𝔐.N) (h : Wt V) : tunr d (trel c d V) = V := by
  rw [tunr, trel]
  refine act_act (fun x => ?_) h
  rw [eact_rel, eact_unr]
  rcases lt_trichotomy x thr with k | k | k
  · rw [if_pos k, if_pos k]
  · have : thr + min c d < thr + 1 + d := by rw [add_assoc]; exact add_lt_add_right ((min_le_right _ _).trans_lt (by rw [add_comm]; exact lt_succ_self _)) _
    rw [if_neg k.not_lt, if_pos k, if_neg le_self_add.not_gt, if_pos this, k]
  · have : ¬ x + d < thr + 1 + d := not_lt.mpr (add_le_add_left ((succ_le _ _).mpr k) d)
    rw [if_neg k.not_gt, if_neg k.ne', if_neg (k.le.trans le_self_add).not_gt, if_neg this, mns_ad]
theorem dn_up (o W : 𝔐.N) (h : Wt V) : tdn o W (tup o W V) = V := by
  rw [tdn, tup]
  refine act_act (fun x => ?_) h
  rw [eact_up, eact_dn]
  rcases lt_or_ge x o with k | k
  · rw [if_pos k, if_pos k]
  · rw [if_neg k.not_gt, if_neg (k.trans le_self_add).not_gt, mns_ad]
theorem rel_inj (h : Wt V) (h' : Wt X) (e : trel c d V = trel c d X) : V = X := by rw [← unr_rel c d h, e, unr_rel c d h']
theorem up_inj (h : Wt V) (h' : Wt X) (e : tup o W V = tup o W X) : V = X := by rw [← dn_up o W h, e, dn_up o W h']
theorem wt_act (h : Wt V) (p : 𝔐.N) : Wt (act p V) := all_act h fun _ k => wr_rrow k p
theorem wt_rel (h : Wt V) (c d : 𝔐.N) : Wt (trel c d V) := wt_act h _
theorem wt_up (h : Wt V) (o W : 𝔐.N) : Wt (tup o W V) := wt_act h _

/-! ### Entries under the renamings -/

theorem rel_zero (c d : 𝔐.N) : eact (pair 0 (pair c d)) 0 = 0 := by rw [eact_rel, if_pos thr_pos]
theorem up_zero (h : 0 < o) (W : 𝔐.N) : eact (pair 1 (pair o W)) 0 = 0 := by rw [eact_up, if_pos h]
/-- rel^c_d never gives 3, for c, d ≥ 1. -/
theorem rel_thr (hc : c ≠ 0) (hd : d ≠ 0) (x : 𝔐.N) : eact (pair 0 (pair c d)) x ≠ thr := by
  have lt {y : 𝔐.N} (h : y ≠ 0) : thr < thr + y := lt_add_of_pos_right _ (pos_iff_ne_zero.mpr h)
  rw [eact_rel]; split_ifs with a b
  · exact a.ne
  · refine (lt ?_).ne'
    rcases min_choice c d with h | h <;> rw [h] <;> assumption
  · exact ((not_lt.mp a).trans_lt (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hd))).ne'
theorem rel_eq0 : eact (pair 0 (pair c d)) x = 0 ↔ x = 0 := by
  constructor
  · rw [eact_rel]; split_ifs with a b
    · exact id
    · exact fun h => absurd (h ▸ le_self_add : thr ≤ (0 : 𝔐.N)) thr_pos.not_ge
    · exact fun h => absurd (h ▸ (not_lt.mp a).trans le_self_add : thr ≤ (0 : 𝔐.N)) thr_pos.not_ge
  · rintro rfl; exact rel_zero _ _
/-- up^o_W fixes the numbers < o, and gives them only from themselves. -/
theorem up_low (h : y < o) : eact (pair 1 (pair o W)) x = y ↔ x = y := by
  rw [eact_up]; split_ifs with a
  · rfl
  · exact iff_of_false (fun e => a ((e ▸ le_self_add : x ≤ y).trans_lt h)) fun e => a (e ▸ h)
theorem thr_lt4 : (thr : 𝔐.N) < nu 4 := by rw [thr_nu]; exact nu_lt (by decide)
theorem gd_rel (h : Wt V) (hc : c ≠ 0) (hd : d ≠ 0) : Gd (trel c d V) := all_act h fun r k => ⟨wr_rrow k _, fun e => rel_thr hc hd _ ((ff_rrow (rel_zero _ _) r).symm.trans e.2)⟩
theorem gd_up (h : Gd V) (ho : nu 4 ≤ o) (W : 𝔐.N) : Gd (tup o W V) := all_act h fun r k => by
  have o1 : thr < o := thr_lt4.trans_le ho
  refine ⟨wr_rrow k.1 _, fun e => k.2 ?_⟩
  rw [fe_rrow (up_zero (thr_pos.trans o1) _), ff_rrow (up_zero (thr_pos.trans o1) _), up_low (thr_pos.trans o1), up_low o1] at e
  exact e
theorem gr_row {s : List 𝔐.N} {a b c x : 𝔐.N} (h : a ≠ 0 ∨ x ≠ thr) (m : 𝔐.N) : Gr (row (a :: b :: c :: x :: s) m) := by
  have l : ∀ s : List 𝔐.N, Ls (li s) := fun s => by induction s with
    | nil => exact ls_nil
    | cons a s ih => exact ls_cons.mpr ih
  refine ⟨⟨by rw [row, hd_cons, tl_cons], by rw [row, hd_cons]; exact l _⟩, ?_⟩
  simp only [fe, ff, row, li, hd_cons, tl_cons]
  tauto
theorem wr_row (s : List 𝔐.N) (m : 𝔐.N) : Wr (row s m) := by
  have l : ∀ s : List 𝔐.N, Ls (li s) := fun s => by induction s with
    | nil => exact ls_nil
    | cons a s ih => exact ls_cons.mpr ih
  exact ⟨by rw [row, hd_cons, tl_cons], by rw [row, hd_cons]; exact l _⟩
end

end LogicUnity.CrossRepo.WeakBase.Urd
