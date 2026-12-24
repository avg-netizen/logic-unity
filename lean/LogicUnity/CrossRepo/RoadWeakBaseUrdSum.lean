import LogicUnity.CrossRepo.RoadWeakBaseUrdRow

/-!
# WEAK BASE, unique reading, part 3: the sum of a word depends only on its links and on the values that its letters name (U.7), in every model of RCA₀

`Lr d d' K K' i i'`: the letters i (at d kids K) and i′ (at d′ kids K′) are links to the same place, or name equal members of K and K′. **`sum_eq`**: two words of one length whose letters are related in this way have equal sums.
The proof renames both words from one word x, in which the letter number r is r if it names a kid (`wdx`), by `Skl.sk_rd`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Urd
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {a b d d' e i i' j k m n q r s t u u' w w' x K K' E E' : 𝔐.N}

/-- Two letters are links to one place, or name equal members of K and K′. -/
def Lr (d d' K K' i i' : 𝔐.N) : Prop := (i < d ∧ i' < d' ∧ nth K i = nth K' i') ∨ (d ≤ i ∧ d' ≤ i' ∧ mns i d = mns i' d')
theorem sig_lr : Sig0 𝔐 fun v : Fin 6 → 𝔐.N => Lr (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold Lr; rdd [fn_nth.app2, fn_mns.app2]

/-! ### The word of a list of events -/

theorem leng_pkW (d : 𝔐.N) (s j : 𝔐.N) : leng (pkW d j s) = leng s := by
  refine strong2 (R := fun s j => leng (pkW d j s) = leng s) (by rdd [fn_leng.app1, fn_pkW.app3]) (fun s ih j => ?_) s j
  by_cases h : s = 0
  · rw [h, pkW_nil]
  · rw [pkW_ne d j h, leng_cons, ih _ (tl_lt h), Skl.leng_ne h]
open Classical in
theorem nth_pkW (d : 𝔐.N) (s j r : 𝔐.N) (h : r < leng s) : nth (pkW d j s) r = if hd (nth s r) = 0 then d + tl (nth s r) else j + r := by
  refine strong3 (R := fun s j r => r < leng s → nth (pkW d j s) r = if hd (nth s r) = 0 then d + tl (nth s r) else j + r) (by tdd [fn_leng.app1, fn_nth.app2, fn_pkW.app3]) (fun s ih j r h => ?_) s j r h
  by_cases s0 : s = 0
  · rw [s0, leng_nil] at h; exact absurd h (not_lt_zero _)
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [pkW_ne d j s0, nth_zero, nth_hd s0, RCA0.add_zero]
  · rw [pkW_ne d j s0, nth_succ, nth_ne s0, ih _ (tl_lt s0) _ _ ((succ_lt_leng s0).mp h), add_assoc, add_comm 1 r]
/-- A map on a list, at a place. -/
theorem nth_map {f A : 𝔐.N → 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 2 → 𝔐.N => f (v 0) (v 1)) (hA : Fn fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) (z : ∀ p, A p 0 = 0)
    (c : ∀ p w, w ≠ 0 → A p w = cons (f p (hd w)) (A p (tl w))) (p w : 𝔐.N) : leng (A p w) = leng w ∧ ∀ r, r < leng w → nth (A p w) r = f p (nth w r) := by
  refine strong1 (R := fun w => leng (A p w) = leng w ∧ ∀ r, r < leng w → nth (A p w) r = f p (nth w r)) (by rdd [fn_leng.app1, fn_nth.app2, hf.app2, hA.app2]) (fun w ih => ?_) w
  by_cases w0 : w = 0
  · rw [w0, z, leng_nil]; exact ⟨rfl, fun r h => absurd h (not_lt_zero _)⟩
  obtain ⟨l, h⟩ := ih _ (tl_lt w0)
  refine ⟨by rw [c p w w0, leng_cons, l, Skl.leng_ne w0], fun r hr => ?_⟩
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [c p w w0, nth_zero, nth_hd w0]
  · rw [c p w w0, nth_succ, nth_ne w0, h r ((succ_lt_leng w0).mp hr)]

open Classical in
theorem evw_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p w, w ≠ 0 → A p w = cons (if hd w < p then cons 1 0 else cons 0 (mns (hd w) p)) (A p (tl w)) :=
  mapx_ex (f := fun p a => if a < p then cons 1 0 else cons 0 (mns a p)) (by tdd [fn_mns.app2])
open Classical in
/-- The word x of w: r if the letter number r is a base letter, |w| + s for a link to s. -/
theorem wdx (d w : 𝔐.N) : ∃ x, leng x = leng w ∧ ∀ r, r < leng w → nth x r = if nth w r < d then r else leng w + mns (nth w r) d := by
  obtain ⟨l, h⟩ := nth_map (f := fun p a => if a < p then cons 1 0 else cons 0 (mns a p)) (by tdd [fn_mns.app2]) (evw_ex (𝔐 := 𝔐)).choose_spec.1 evw_ex.choose_spec.2.1 evw_ex.choose_spec.2.2 d w
  refine ⟨pkW (leng w) 0 (evw_ex.choose d w), by rw [leng_pkW, l], fun r hr => ?_⟩
  rw [nth_pkW _ _ _ _ (by rwa [l]), h r hr]
  by_cases c : nth w r < d
  · rw [if_pos c, if_pos c, hd_cons, if_neg one_ne, _root_.zero_add]
  · rw [if_neg c, if_neg c, hd_cons, if_pos rfl, tl_cons]

/-! ### Two renamings of one script -/

theorem sm_two {f g : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (w : Ws t) (wu : Ws u) (wu' : Ws u') (h : sk hf t = sk fn_ident u) (h' : sk hg t = sk fn_ident u')
    (a : ∀ q, Oc q t → f q < leng E ∧ g q < leng E' ∧ nth E (f q) = nth E' (g q)) : sm E u = sm E' u' := by
  refine w.ind (R := fun t u u' _ => (∀ q, q < t → Oc q t → f q < leng E ∧ g q < leng E' ∧ nth E (f q) = nth E' (g q)) → Ws u → Ws u' → sk hf t = sk fn_ident u → sk hg t = sk fn_ident u' → sm E u = sm E' u')
    (by rdd [sig_ws.ap1, sig_oc.ap2, hf.app1, hg.app1, fn_leng.app1, fn_nth.app2, (fn_sk hf).app1, (fn_sk hg).app1, (fn_sk fn_ident).app1, fn_sm.app2])
    (fun u u' _ _ w w' h h' => ?_) (fun p u u' _ a w w' h h' => ?_) (fun s r _ _ A B u u' _ a w w' h h' => ?_) (fun s r _ _ A _ u u' _ a w w' h h' => ?_) u u' 0 (fun q _ => a q) wu wu' h h'
  · rw [sk_inv0 _ w ((sk_nil _).symm.trans h), sk_inv0 _ w' ((sk_nil _).symm.trans h'), sm_nil, sm_nil]
  · obtain ⟨q, rfl, e⟩ := sk_inv1 _ w ((sk_say _).symm.trans h)
    obtain ⟨q', rfl, e'⟩ := sk_inv1 _ w' ((sk_say _).symm.trans h')
    obtain ⟨b, b', c⟩ := a p (p_lt_say p) (oc_say.mpr rfl)
    rw [show q = f p from e, show q' = g p from e', sm_say, sm_say, if_pos b, if_pos b', c]
  · obtain ⟨s1, r1, rfl, ws, wr, e, e'⟩ := sk_inv2 _ w ((sk_seq _).symm.trans h)
    obtain ⟨s2, r2, rfl, ws', wr', f1, f2⟩ := sk_inv2 _ w' ((sk_seq _).symm.trans h')
    rw [sm_seq, sm_seq, A _ _ 0 (fun q l o => a q (l.trans (pa_lt_seq _ _).1) (oc_seq.mpr (.inl o))) ws ws' e f1, B _ _ 0 (fun q l o => a q (l.trans (pa_lt_seq _ _).2) (oc_seq.mpr (.inr o))) wr wr' e' f2]
  · obtain ⟨s1, r1, rfl, ws, wr, e, e'⟩ := sk_inv3 _ w ((sk_loop _).symm.trans h)
    obtain ⟨s2, r2, rfl, ws', wr', f1, f2⟩ := sk_inv3 _ w' ((sk_loop _).symm.trans h')
    rw [sm_loop, sm_loop, A _ _ 0 (fun q l o => a q (l.trans (pa_lt_loop _ _).1) (oc_loop.mpr o)) ws ws' e f1, ← e', ← f2]

open Classical in
/-- The renaming from the word x, of length m, to the word w at d: a base letter r becomes w[r], a link m + s becomes d + s. -/
noncomputable def ren (m w d q : 𝔐.N) : 𝔐.N := if q < m then nth w q else d + mns q m
theorem fn_ren (m w d : 𝔐.N) : Fn fun v : Fin 1 → 𝔐.N => ren m w d (v 0) := by unfold ren; rdd [fn_nth.app2, fn_mns.app2]
theorem ren_lt (h : q < m) (w d : 𝔐.N) : ren m w d q = nth w q := if_pos h
theorem ren_ge (m w d s : 𝔐.N) : ren m w d (m + s) = d + s := by rw [ren, if_neg le_self_add.not_gt, add_comm m, mns_ad]
/-- **U.7**: related words have equal sums. -/
theorem sum_eq (l : leng w = leng w') (hw : Scp (leng E) w) (h : ∀ r, r < leng w → Lr (leng E) (leng E') E E' (nth w r) (nth w' r)) : sm E (rd (leng E) w) = sm E' (rd (leng E') w') := by
  obtain ⟨x, lx, hx⟩ := wdx (leng E) w
  have link (r : 𝔐.N) (hr : r < leng w) (c : ¬ nth w r < leng E) : mns (nth w r) (leng E) < r := by
    have := hw r hr
    rw [← mns_add (not_lt.mp c)] at this; exact lt_of_add_lt_add_left this
  have s1 : sk (fn_ren (leng w) w (leng E)) (rd (leng w) x) = sk fn_ident (rd (leng E) w) := by
    refine sk_rd _ lx.symm fun r hr => ?_
    rw [lx] at hr
    rw [hx r hr]
    by_cases c : nth w r < leng E
    · rw [if_pos c, Let, ren_lt hr]; exact ⟨rfl, .inl ⟨hr, c⟩⟩
    · rw [if_neg c, Let, ren_ge]
      exact ⟨(mns_add (not_lt.mp c)).symm, .inr ⟨le_self_add, by ac_rfl⟩⟩
  have s2 : sk (fn_ren (leng w) w' (leng E')) (rd (leng w) x) = sk fn_ident (rd (leng E') w') := by
    refine sk_rd _ (l.symm.trans lx.symm) fun r hr => ?_
    rw [lx] at hr
    rw [hx r hr]
    rcases h r hr with ⟨c, c', -⟩ | ⟨c, c', e⟩
    · rw [if_pos c, Let, ren_lt hr]; exact ⟨rfl, .inl ⟨hr, c'⟩⟩
    · rw [if_neg c.not_gt, Let, ren_ge, e]
      exact ⟨(mns_add c').symm, .inr ⟨le_self_add, by ac_rfl⟩⟩
  have sx : Scp (leng w) x := fun r hr => by
    rw [lx] at hr; rw [hx r hr]; split_ifs with c
    · exact hr.trans_le le_self_add
    · exact add_lt_add_right (link r hr c) _
  refine sm_two (fn_ren (leng w) w (leng E)) (fn_ren (leng w) w' (leng E')) (ws_rd _ _) (ws_rd _ _) (ws_rd _ _) s1 s2 fun q o => ?_
  have hq := oc_rd_lt sx o
  obtain ⟨r, hr, e⟩ := oc_rd o
  rw [lx] at hr
  rw [hx r hr] at e
  by_cases c : nth w r < leng E
  · rw [if_pos c] at e; subst e
    rw [ren_lt hr, ren_lt hr]
    rcases h r hr with k | ⟨k, -⟩
    · exact k
    · exact absurd c k.not_gt
  · rw [if_neg c] at e; exact absurd (e ▸ le_self_add) hq.not_ge
end

end LogicUnity.CrossRepo.WeakBase.Urd
