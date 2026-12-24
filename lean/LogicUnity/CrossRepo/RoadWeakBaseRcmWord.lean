import LogicUnity.CrossRepo.RoadWeakBaseRcmRow

/-!
# WEAK BASE, covering by the rows, part 5: the rows of a word, letter by letter, in every model of RCA₀

* `fx c xs w`: the list of the numbers of rows after the word w; `wr_app`: the rows of a word in two parts.
* `pos xs l`: the place, counted from the first one, of the first row of the letter number l, if one row stands for each letter after xs.
* `wr_links`: the rows of a word of links.
* **`word_kid`**: the word of a sum: the letter of the first kid, the links of its exponent, the word of the other terms.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k l m n o p q r s t e f x y z a b c d u v w xs L K : 𝔐.N}

open Classical in
theorem fx_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2)) ∧ ∀ c xs w, A c xs w = if w = 0 then xs else A c (snc xs (leng (pce c xs (hd w)))) (tl w) := by
  obtain ⟨F, hF, e⟩ := rec_call (𝔐 := 𝔐) (μ := fun x => snd (snd x)) (s := fun x => pair (fst x) (pair (snc (fst (snd x)) (leng (pce (fst x) (fst (snd x)) (hd (snd (snd x)))))) (tl (snd (snd x)))))
    (h := fun x y => if snd (snd x) = 0 then fst (snd x) else y) (by rdd) (by tdd [fn_snc.app2, fn_leng.app1, fn_pce.app3]) (by tdd)
  refine ⟨fun c xs w => F (pair c (pair xs w)), by rdd [hF.app1], fun c xs w => ?_⟩
  obtain ⟨y, h, val⟩ := e (pair c (pair xs w))
  simp only [fst_pair, snd_pair] at h val
  beta_reduce
  rw [h]; split_ifs with h
  · rfl
  · rw [val (tl_lt h)]
/-- The numbers of rows after the word w. -/
noncomputable def fx (c xs w : 𝔐.N) : 𝔐.N := fx_ex.choose c xs w
theorem fn_fx : Fn fun v : Fin 3 → 𝔐.N => fx (v 0) (v 1) (v 2) := fx_ex.choose_spec.1
@[simp] theorem fx_nil (c xs : 𝔐.N) : fx c xs 0 = xs := by rw [fx, fx_ex.choose_spec.2, if_pos rfl]
theorem fx_ne (h : w ≠ 0) (c xs : 𝔐.N) : fx c xs w = fx c (snc xs (leng (pce c xs (hd w)))) (tl w) := by rw [fx, fx_ex.choose_spec.2, if_neg h]; rfl

theorem tot_app (a b : 𝔐.N) : tot (app a b) = tot a + tot b := by
  refine strong1 (R := fun a => tot (app a b) = tot a + tot b) (by rdd [fn_tot.app1, fn_app.app2]) (fun a ih => ?_) a
  by_cases a0 : a = 0
  · rw [a0, app_nil, tot_nil, _root_.zero_add]
  · have e : tot a = hd a + tot (tl a) := by rw [tot, tot_ex.choose_spec.2, if_neg a0]; rfl
    rw [app_cs a0, tot_cons, ih _ (tl_lt a0), e, add_assoc]
theorem tot_snc' (l a : 𝔐.N) : tot (snc l a) = tot l + a := by rw [snc, tot_app, tot_cons, tot_nil, RCA0.add_zero]
theorem snc_ls (h : Ls l) (a : 𝔐.N) : Ls (snc l a) := by rw [snc]; exact ls_app h (ls_cons.mpr ls_nil)
theorem tak_self (h : Ls l) : tak l (leng l) = l := by have := tak_leng h 0; rwa [app_zero h] at this
theorem tak_sn (h : i ≤ leng l) (a : 𝔐.N) : tak (snc l a) i = tak l i := by rw [snc, tak_app_le h]

theorem wr_app (c u v xs : 𝔐.N) : wr c xs (app u v) = app (wr c xs u) (wr c (fx c xs u) v) := by
  refine strong2 (R := fun u xs => wr c xs (app u v) = app (wr c xs u) (wr c (fx c xs u) v)) (by rdd [fn_wr.app3, fn_app.app2, fn_fx.app3]) (fun u ih xs => ?_) u xs
  by_cases u0 : u = 0
  · rw [u0, app_nil, wr_nil, app_nil, fx_nil]
  · rw [app_cs u0, wr_cons, ih _ (tl_lt u0), wr_ne0 u0, fx_ne u0, app_as]
theorem fx_spec (c u xs i : 𝔐.N) : (Ls xs → Ls (fx c xs u)) ∧ leng (fx c xs u) = leng xs + leng u ∧ tot (fx c xs u) = tot xs + leng (wr c xs u) := by
  refine strong2 (R := fun u xs => (Ls xs → Ls (fx c xs u)) ∧ leng (fx c xs u) = leng xs + leng u ∧ tot (fx c xs u) = tot xs + leng (wr c xs u)) (by rdd [sig_ls.ap1, fn_wr.app3, fn_leng.app1, fn_tot.app1, fn_fx.app3]) (fun u ih xs => ?_) u xs
  by_cases u0 : u = 0
  · rw [u0, fx_nil, wr_nil, leng_nil, RCA0.add_zero, RCA0.add_zero]; exact ⟨fun h => h, rfl, rfl⟩
  · obtain ⟨a, b, c'⟩ := ih _ (tl_lt u0) (snc xs (leng (pce c xs (hd u))))
    rw [fx_ne u0, b, c', wr_ne0 u0, leng_snc, tot_snc', Skl.leng_app, Skl.leng_ne u0]
    exact ⟨fun h => a (snc_ls h _), by ring, by ring⟩

open Classical in
/-- The number of rows before the letter number l, if one row stands for each letter after xs. -/
noncomputable def pos (xs l : 𝔐.N) : 𝔐.N := if l ≤ leng xs then tot (tak xs l) else tot xs + mns l (leng xs)
theorem fn_pos : Fn fun v : Fin 2 → 𝔐.N => pos (v 0) (v 1) := by unfold pos; rdd [fn_leng.app1, fn_tot.app1, fn_tak.app2, fn_mns.app2]
theorem pos_snc (h : Ls xs) (l : 𝔐.N) : pos (snc xs 1) l = pos xs l := by
  unfold pos
  rw [leng_snc]
  rcases lt_trichotomy l (leng xs + 1) with c | rfl | c
  · have c' := (lt_succ_le _ _).mp c
    rw [if_pos c.le, if_pos c', tak_sn c']
  · rw [if_pos le_rfl, if_neg (not_le.mpr (lt_succ_self _)), ← leng_snc xs 1, tak_self (snc_ls h _), tot_snc', leng_snc, add_comm (leng xs), mns_ad]
  · rw [if_neg (not_le.mpr c), if_neg (not_le.mpr ((lt_succ_self _).trans c)), tot_snc']
    have e1 := mns_add c.le; have e2 := mns_add ((lt_succ_self _).trans c).le
    clear * - e1 e2; mo
/-- **The rows of a word of links.** -/
theorem wr_links (hv : Wl v) (hx : Ls xs) (h : ∀ r, r < leng v → d ≤ nth v r ∧ mns (nth v r) d ≤ leng xs + r) :
    leng (wr (dat L o d K) xs v) = leng v ∧ ∀ r, r < leng v → nth (wr (dat L o d K) xs v) r = nod (o + pos xs (mns (nth v r) d)) (o + tot xs + r) := by
  refine strong2 (R := fun v xs => Wl v → Ls xs → (∀ r, r < leng v → d ≤ nth v r ∧ mns (nth v r) d ≤ leng xs + r) → leng (wr (dat L o d K) xs v) = leng v ∧ ∀ r, r < leng v → nth (wr (dat L o d K) xs v) r = nod (o + pos xs (mns (nth v r) d)) (o + tot xs + r))
    (by rdd [sig_wl.ap1, sig_ls.ap1, fn_leng.app1, fn_nth.app2, fn_mns.app2, fn_wr.app3, fn_nod.app2, fn_pos.app2, fn_tot.app1, fn_dat.app4]) (fun v ih xs hv hx h => ?_) v xs hv hx h
  by_cases v0 : v = 0
  · rw [v0, wr_nil]; exact ⟨rfl, fun r l => absurd l (by rw [leng_nil]; exact not_lt_zero _)⟩
  obtain ⟨-, hv'⟩ := hv.eq v0
  have lv := Skl.leng_ne v0
  have h0 := h 0 (by rw [lv]; exact (_root_.zero_le).trans_lt (lt_succ_self _))
  rw [Skl.nth_hd v0, RCA0.add_zero] at h0
  obtain ⟨a, b⟩ := ih _ (tl_lt v0) (snc xs 1) hv' (snc_ls hx _) fun r l => by
    have := h (r + 1) (by rw [lv]; exact add_lt_add_left l 1)
    rw [Skl.nth_tl v0] at this
    exact ⟨this.1, this.2.trans_eq (by rw [leng_snc]; ring)⟩
  rw [wr_ne0 v0, pce_link h0.1, leng_cons, leng_nil, _root_.zero_add, app_cons, app_nil, leng_cons, a, lv]
  refine ⟨rfl, fun r l => ?_⟩
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [nth_zero, Skl.nth_hd v0, RCA0.add_zero, pos, if_pos h0.2]
  · rw [nth_succ, Skl.nth_tl v0, b r (lt_of_add_lt_add_right l), pos_snc hx, tot_snc']; congr 1; ring

theorem wl_dig (h : NF f) (d i : 𝔐.N) : Wl (dig d i f) := by rw [dig]; exact wl_cons.mpr (wtg_spec d (pwW_spec h).1.1).1
theorem wl_digs (hs : Go s) (d i : 𝔐.N) : Wl (digs d i s) := by
  refine strong2 (R := fun s i => Go s → Wl (digs d i s)) (by rdd [sig_go.ap1, sig_wl.ap1, fn_digs.app3]) (fun s ih i hs => ?_) s i hs
  rcases go_iff.mp hs with rfl | ⟨e, h1, -, h2⟩
  · rw [digs_nil]; exact wl_nil
  have s0 : s ≠ 0 := by rw [e]; exact tm_ne _ _ _
  rw [e, digs_tm]; exact wl_join (ih _ (tl_lt s0) _ h2) _ _
/-- **The word of a sum, moved by n**: the letter of the first kid, the links of its exponent, the word of the other terms. -/
theorem word_kid (hs : Go s) (s0 : s ≠ 0) (hi : i < d) (n : 𝔐.N) : ∃ v, Wl v ∧ leng v = leng (pwW (xp s)) ∧
    (∀ r, r < leng v → d ≤ nth v r ∧ (nth (pwW (xp s)) r = 0 → mns (nth v r) d = n) ∧ ∀ t, nth (pwW (xp s)) r = thr + t → mns (nth v r) d = n + 1 + t) ∧
    wsh d n (digs d i s) = cons i (app v (wsh d (n + 1 + leng v) (digs d (i + 1) (tl s)))) := by
  obtain ⟨e, h1, -, h2⟩ := (go_iff.mp hs).resolve_left s0
  have p := (pwW_spec h1).1
  obtain ⟨a1, a2, a3⟩ := wtg_spec d p.1
  obtain ⟨b1, b2, b3⟩ := wsh_spec d n a1
  refine ⟨wsh d n (wtg d (pwW (xp s))), b1, b2.trans a2, fun r l => ?_, ?_⟩
  · rw [b2] at l; have l' := l; rw [a2] at l'
    rw [b3 r l, a3 r l']
    have g : ¬ ltg d (nth (pwW (xp s)) r) < d := not_lt.mpr (le_ltg _ _)
    rw [lsh, if_neg g]
    refine ⟨(le_ltg _ _).trans le_self_add, fun e => ?_, fun t e => ?_⟩
    · rw [e, ltg, if_pos Skl.thr_pos, add_comm, mns_ad]
    · rw [e, ltg, if_neg (not_lt.mpr le_self_add), show mns (thr + t) thr = t by rw [add_comm, mns_ad], show d + 1 + t + n = n + 1 + t + d by ring, mns_ad]
  · conv_lhs => rw [e, digs_tm, dig, wjoin, app_cons, wsh_cons, if_pos hi, wsh_app a1, wsh_wsh (wl_digs h2 _ _), leng_cons]
    rw [b2, a2]; congr 3; ring
/-- The kids of a sum. -/
theorem real_nth (s0 : s ≠ 0) (k r : 𝔐.N) : (op s ≠ 0 → nth (real k s) 0 = rea k (ato s)) ∧ nth (real k s) (r + 1) = nth (real k (tl s)) r := by
  rw [real_ne s0, nth_zero, nth_succ]; exact ⟨fun h => if_neg h, rfl⟩
end

end LogicUnity.CrossRepo.WeakBase.Rcm
