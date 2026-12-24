import re,sys
X='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
def rd(n): return open(X+n+'.lean').read()
def sub(s,a,b,c=1):
    assert s.count(a)==c,(s.count(a),a[:90]); return s.replace(a,b)
ren=lambda s: re.sub(r'\bStp\b','Base',s).replace('WeakBase.Bas\n','WeakBase.Bat\n').replace('WeakBase.Bas ','WeakBase.Bat ')
# ---------------- rows
s=rd('RoadWeakBaseBasRow'); s=ren(s)
s=s[s.index('universe u'):]
head='''import LogicUnity.CrossRepo.RoadWeakBaseUrdCode

/-!
# WEAK BASE, tapes over any base step without a condition on the rows, part 1: the rows of a source, in every model of RCA₀

`lanes/main/agents-2026-12-23/any-base/PROOF.md`, sections 3 and 4. The modules `RoadWeakBaseBas*` have the condition (S3) on a base step: no row (0,·,·,3,…). Here it is left out.

* `Base 𝔐`: a base step of the model, a function T of the model whose values are tapes of one length, not empty, that begin with a row (3,…); for j ≥ 4 the members of T(j) are rows. `Base.of B`: the step given by one tape B, the rows at the place 5. `eps`: the step ε.
* `RR S k p`, `prt S p`: the rows of a source, and the printed tape, over the step S. `prt_eps`: over ε this is `prt` of `RoadWeakBaseTapRow`.
* `Bad r`: the row r has the form (0,·,·,3,…). `Gt t Z`: the row numbers ≥ t of Z are not bad. **`gt_Tb`, `gt_Lb`**: in T_k(j) and in L(j) only the first |T(j)| rows can be bad.
* **`bad_wr`, `cut`** (B.1): if the row number n ≥ 1 of R_k(p) is bad, then R_k(p) has a beginning R_l(u), u legal, that ends at a row number s with s < n < s + |T|, and the row number s begins with 3. In the induction l and u are bounded by k and p, so the statement is Π⁰₁.

The proofs that do not concern (S3) are those of `RoadWeakBaseBasRow`.
-/

'''
s=head+s
s=sub(s,'  gd : ∀ j, nu 4 ≤ j → Gd (T j)\n','  wt : ∀ j, nu 4 ≤ j → Wt (T j)\n')
s=sub(s,'(h2 : Gd B) : Base 𝔐 where','(h2 : Wt B) : Base 𝔐 where')
s=sub(s,'  gd j _ := gd_up h2 (nu_mono (by decide)) _\n','  wt j _ := wt_up h2 _ _\n')
s=sub(s,'(.cons (gr_thr _ _ _ _ _) (.cons (gr_nod (nu_mono (by decide)) _) .nil))\n','(.cons (gr_thr _ _ _ _ _).1 (.cons (gr_nod (nu_mono (by decide)) _).1 .nil))\n')
a=s.index('theorem gd_Tb'); b=s.index('theorem Tb_first')
gt='''/-- The row r has the form (0,·,·,3,…). -/
def Bad (r : 𝔐.N) : Prop := fe r = 0 ∧ ff r = thr
theorem sig_bad : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Bad (v 0) := by unfold Bad fe ff; tdd
/-- Z is a tape of rows, and the rows with a number ≥ t are not bad. -/
def Gt (t Z : 𝔐.N) : Prop := Wt Z ∧ ∀ m, m < leng Z → t ≤ m → ¬ Bad (nth Z m)
theorem sig_gt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Gt (v 0) (v 1) := by unfold Gt; rdd [sig_wt.ap1, sig_bad.ap1, fn_leng.app1, fn_nth.app2]
theorem Gt.app (h : Gt t a) (l : t ≤ leng a) (k : Gd b) : Gt t (app a b) := ⟨h.1.app k.wt, fun m hm tm => by
  rcases lt_app hm with q | ⟨r, q, rfl⟩
  · rw [nth_app1 q]; exact h.2 m q tm
  · rw [nth_app2]; exact (k.2 r q).2⟩
theorem Gt.up (h : Gt t V) (ho : nu 4 ≤ o) (W : 𝔐.N) : Gt t (tup o W V) := ⟨wt_up h.1 _ _, fun m hm tm e => by
  have o1 : thr < o := thr_lt4.trans_le ho
  rw [tup, leng_act] at hm
  unfold Bad at e
  rw [tup, nth_act, fe_rrow (up_zero (thr_pos.trans o1) _), ff_rrow (up_zero (thr_pos.trans o1) _), up_low (thr_pos.trans o1), up_low o1] at e
  exact h.2 m hm tm e⟩
/-- **Only the first |T(j)| rows of T_k(j) can be bad.** -/
theorem gt_Tb (h : nu 4 ≤ j) (k : 𝔐.N) : Gt (leng (S.T 0)) (Tb S k j) := by
  refine strong1 (R := fun k => Gt (leng (S.T 0)) (Tb S k j)) (by rdd [sig_gt.ap2, (fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero]; exact ⟨S.wt _ h, fun m hm tm => absurd (hm.trans_le ((S.len j).le.trans tm)) (lt_irrefl _)⟩
  · rw [Tb_succ, Tn]
    exact (ih _ (lt_succ_self _)).app (by rw [leng_Tb]; exact le_add_self) ((gd_Bl .nil h (h.trans le_self_add)).app (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod h _) .nil)))
/-- The same for L(j). -/
theorem gt_Lb (hP : Wt P) (hQ : Wt Q) (h : nu 4 ≤ j) (k : 𝔐.N) : Gt (leng (S.T 0)) (Lb S k P Q j) := by
  have h' : nu 4 ≤ j + leng (Tb S k j) := h.trans le_self_add
  rw [Lb, dbl]
  refine (gt_Tb h k).app (by rw [leng_Tb]; exact le_add_self) ((gd_Bl hP h h').app (gd_rel hQ (nu_pos4 h').2.2.1 fun e => ?_))
  rw [leng_Bl] at e
  exact (nu_ne (𝔐 := 𝔐) (i := 4) (j := 0) (by decide)) (le_antisymm ((le_self_add.trans le_add_self).trans e.le) _root_.zero_le)
'''
s=s[:a]+gt+s[b:]
a=s.index('theorem fr_RR'); b=s.index('/-! ### More steps -/')
fr='''/-- Z is a tape of rows and begins with F. -/
def Fr (Z : 𝔐.N) : Prop := Wt Z ∧ tak Z (nu 5) = fac ∧ nu 5 ≤ leng Z
theorem sig_fr : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fr (v 0) := by unfold Fr; tdd [sig_wt.ap1, fn_tak.app2, fn_leng.app1]
theorem Fr.ne (h : Fr Z) : Z ≠ 0 := fun k => by have := h.2.2; rw [k, leng_nil] at this; exact (nu_lt (𝔐 := 𝔐) (i := 0) (j := 5) (by decide)).not_ge this
theorem Fr.app (h : Fr P) (k : Wt X) : Fr (app P X) :=
  ⟨All.app h.1 k, by rw [tak_app_le h.2.2, h.2.1], h.2.2.trans (by rw [Skl.leng_app]; exact le_self_add)⟩
theorem Fr.first (h : Fr Z) : fe (nth Z 0) = 0 := by
  have e := h.2.1
  rw [show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl, tak_ne h.ne] at e
  rw [Skl.nth_hd h.ne, ← hd_cons (hd Z) (tak (tl Z) (nu 4)), e, fac, li, hd_cons, fe_row]
theorem wt_pce (hL : Wt L) (hK : ∀ i, i < d → Wt (nth K i)) (xs i : 𝔐.N) : Wt (pce (dat L o d K) xs i) := by
  rcases lt_or_ge i d with h | h
  · rw [pce_kid h, dbl]; exact wt_up (All.app hL (wt_rel (hK i h) _ _)) _ _
  · rw [pce_link h, nod]; exact .cons (wr_row _ _) .nil
theorem wt_wr (hL : Wt L) (hK : ∀ i, i < d → Wt (nth K i)) (w xs : 𝔐.N) : Wt (wr (dat L o d K) xs w) := by
  refine strong2 (R := fun w xs => Wt (wr (dat L o d K) xs w)) (by rdd [sig_wt.ap1, fn_wr.app3]) (fun w ih xs => ?_) w xs
  by_cases w0 : w = 0
  · rw [w0, wr_nil]; exact .nil
  · rw [wr_ne0 w0]; exact All.app (wt_pce hL hK _ _) (ih _ (tl_lt w0) _)
theorem fr_RR (p : 𝔐.N) (h : Leg p) (k : 𝔐.N) : Fr (RR S k p) := by
  refine strong2 (R := fun p k => Leg p → Fr (RR S k p)) (by rdd [sig_leg.ap1, sig_fr.ap1, (fn_RR S).app2]) (fun p ih k h => ?_) p k h
  rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, -⟩
  · rw [RR_seed]; exact ⟨Urd.fr_fac.1, Urd.fr_fac.2.2.1, Urd.fr_fac.2.2.2⟩
  · have : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    rw [e, RR_rai]; exact ih _ (tl_lt this) _ l
  · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    obtain ⟨a, b, c, -⟩ := mp_lt p0
    rw [e, RR_blk]
    have h1 := ih _ a k l1
    have h2 := ih _ b k l2
    refine h1.app (All.app (gt_Lb h1.1 h2.1 (slo_ge _) k).1 (wt_wr (gt_Lb h1.1 h2.1 (slo_ge _) k).1 (fun i hi => ?_) _ _))
    rw [nth_Rl _ _ _ hi]; exact (ih _ ((nth_le _ i).trans_lt c) k (l3 i hi)).1

/-! ### Where the bad rows are (B.1) -/

theorem tak_le (w r : 𝔐.N) (h : Ls w) : tak w r ≤ w := by
  refine strong2 (R := fun w r => Ls w → tak w r ≤ w) (by rdd [fn_tak.app2, sig_ls.ap1]) (fun w ih r h => ?_) w r h
  by_cases w0 : w = 0
  · rw [w0, tak_nil]
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [tak_zero]; exact _root_.zero_le
  · rw [tak_ne w0]; conv_rhs => rw [(ls_ne h w0).1]
    exact cons_mono le_rfl (ih _ (tl_lt w0) r (ls_ne h w0).2)
/-- A bad row in the blocks of a word is one of the first t rows of the block of a kid. -/
theorem bad_wr (hB : L ≠ 0 ∧ fe (nth L 0) = thr ∧ nu 4 ≤ o) (hL : Gt t L) (ht : t ≤ leng L) (hK : ∀ i, i < d → Wt (nth K i)) : ∀ w xs m : 𝔐.N, m < leng (wr (dat L o d K) xs w) → Bad (nth (wr (dat L o d K) xs w) m) →
    ∃ r, r < leng w ∧ (leng (wr (dat L o d K) xs (tak w r)) ≤ m ∧ m < leng (wr (dat L o d K) xs (tak w r)) + t ∧ tak (wr (dat L o d K) xs w) (leng (wr (dat L o d K) xs (tak w r))) = wr (dat L o d K) xs (tak w r) ∧
      fe (nth (wr (dat L o d K) xs w) (leng (wr (dat L o d K) xs (tak w r)))) = thr) := by
  refine strong3 (by unfold Bad fe ff; tdd [fn_leng.app1, fn_nth.app2, fn_wr.app3, fn_tak.app2]) fun w ih xs m hm hb => ?_
  have o1 : thr < o := thr_lt4.trans_le hB.2.2
  by_cases w0 : w = 0
  · rw [w0, wr_nil, leng_nil] at hm; exact absurd hm (not_lt_zero _)
  rw [wr_ne0 w0] at hm hb ⊢
  rcases lt_app hm with q | ⟨m, q, rfl⟩
  · refine ⟨0, Skl.zero_lt_leng w0, ?_⟩
    rw [tak_zero, wr_nil, leng_nil, _root_.zero_add, tak_zero]
    rw [nth_app1 q] at hb
    rcases lt_or_ge (hd w) d with h | h
    · rw [pce_kid h] at q hb ⊢
      have g : Gt t (tup o (tot xs) (dbl (nth K (hd w)) L o)) := by
        rw [dbl]
        refine (hL.app ht (gd_rel (hK _ h) (nu_pos4 hB.2.2).2.2.1 fun e => ?_)).up hB.2.2 _
        exact hB.1 (leng_eq_zero.mp (le_antisymm (le_add_self.trans e.le) _root_.zero_le))
      refine ⟨_root_.zero_le, not_le.mp fun c => g.2 m q c hb, rfl, ?_⟩
      have l : 0 < leng L := Skl.zero_lt_leng hB.1
      rw [nth_app1 (by rw [tup, leng_act, leng_dbl]; exact l.trans_le le_self_add), tup, nth_act, fe_rrow (up_zero (thr_pos.trans o1) _), up_low o1, dbl, nth_app1 l]
      exact hB.2.1
    · rw [pce_link h] at q hb
      exact absurd hb ((All.cons (gr_nod (hB.2.2.trans le_self_add) _) .nil : Gd _).2 m q).2
  · rw [nth_app2] at hb
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := ih _ (tl_lt w0) _ m q hb
    refine ⟨r + 1, (Skl.succ_lt_leng w0).mpr r1, ?_⟩
    rw [tak_ne w0, wr_ne0 (cons_ne _ _), hd_cons, tl_cons, Skl.leng_app]
    refine ⟨add_le_add_right r2 _, by rw [add_assoc]; exact add_lt_add_right r3 _, by rw [tak_app, r4], by rw [nth_app2]; exact r5⟩
/-- **B.1**: a bad row of R_k(p), not the first, comes less than |T| rows after a beginning R_l(u) of R_k(p) with u legal, and there a row (3,…) stands. -/
theorem cut (h : Leg p) (hn : n < leng (RR S k p)) (n0 : n ≠ 0) (hb : Bad (nth (RR S k p) n)) :
    ∃ l u, Leg u ∧ tak (RR S k p) (leng (RR S l u)) = RR S l u ∧ leng (RR S l u) < n ∧ n < leng (RR S l u) + leng (S.T 0) ∧ fe (nth (RR S k p) (leng (RR S l u))) = thr := by
  have : ∃ l, l < p + k + p + 1 ∧ ∃ u, u < p + 1 ∧ (Leg u ∧ tak (RR S k p) (leng (RR S l u)) = RR S l u ∧ leng (RR S l u) < n ∧ n < leng (RR S l u) + leng (S.T 0) ∧ fe (nth (RR S k p) (leng (RR S l u))) = thr) := by
    refine strong3 (R := fun p k n => Leg p → n < leng (RR S k p) → n ≠ 0 → Bad (nth (RR S k p) n) → ∃ l, l < p + k + p + 1 ∧ ∃ u, u < p + 1 ∧ (Leg u ∧ tak (RR S k p) (leng (RR S l u)) = RR S l u ∧ leng (RR S l u) < n ∧
      n < leng (RR S l u) + leng (S.T 0) ∧ fe (nth (RR S k p) (leng (RR S l u))) = thr)) (by unfold Bad fe ff; tdd [sig_leg.ap1, (fn_RR S).app2, fn_leng.app1, fn_nth.app2, fn_tak.app2]) (fun p ih k n h hn n0 hb => ?_) p k n h hn n0 hb
    have kb {a : 𝔐.N} : k < a + k + a + 1 := by rw [add_comm a k, add_assoc, add_assoc]; exact lt_add_of_pos_right _ ((lt_succ_self a).trans_le' _root_.zero_le |>.trans_le le_add_self)
    have small {a : 𝔐.N} (ha : a < p) : a + k + a + 1 ≤ p + k + p + 1 := add_le_add_left (add_le_add (add_le_add_left ha.le k) ha.le) 1
    rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨lK, l3⟩, lw, l4⟩
    · rw [RR_seed] at hn hb; exact (Urd.fr_fac.later n0 hn hb.1 hb.2).elim
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      have E : RR S k p = RR S (k + 1) (tl p) := by conv_lhs => rw [e, RR_rai]
      rw [E] at hn hb ⊢
      obtain ⟨q, hq, u, hu, r⟩ := ih _ (tl_lt p0) (k + 1) n l hn n0 hb
      have t : tl p + 1 ≤ p := (succ_le _ _).mpr (tl_lt p0)
      refine ⟨q, hq.trans_le ?_, u, hu.trans_le (add_le_add_left (tl_le p) 1), r⟩
      have : tl p + (k + 1) + tl p + 1 = (tl p + 1) + k + (tl p + 1) := by ring
      rw [this]; exact (add_le_add (add_le_add_left t k) t).trans le_self_add
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      obtain ⟨a, b, c, -⟩ := mp_lt p0
      have f1 := fr_RR (S := S) _ l1 k
      have f2 := fr_RR (S := S) _ l2 k
      have E : RR S k p = app (RR S k (mp1 p)) (app (Lb S k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (RR S k (mp1 p)))) (blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) (mpw p))) := by
        conv_lhs => rw [e, RR_blk]
      have L0 := Lb_ne0 (S := S) k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (RR S k (mp1 p)))
      rw [E] at hn hb ⊢
      rcases lt_app hn with q | ⟨m, q, rfl⟩
      · rw [nth_app1 q] at hb
        obtain ⟨l, hl, u, hu, u1, u2, u3, u4, u5⟩ := ih _ a k n l1 q n0 hb
        exact ⟨l, hl.trans_le (small a), u, hu.trans_le (add_le_add_left a.le 1), u1, by rw [tak_app_le (u3.trans q).le]; exact u2, u3, u4, by rw [nth_app1 (u3.trans q)]; exact u5⟩
      rw [nth_app2] at hb
      rcases lt_app q with q | ⟨m, q', rfl⟩
      · have F : fe (nth (app (Lb S k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (RR S k (mp1 p)))) (blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) (mpw p))) 0) = thr := by
          rw [nth_app1 (Skl.zero_lt_leng L0), Lb_first]
        have m0 : m ≠ 0 := fun z => by rw [z] at hb; exact thr_ne (hb.1.symm.trans F).symm
        rw [nth_app1 q] at hb
        refine ⟨k, kb, mp1 p, a.trans (lt_succ_self _), l1, tak_leng f1.1.1 _, lt_add_of_pos_right _ (pos_iff_ne_zero.mpr m0), add_lt_add_right (not_le.mp fun c => (gt_Lb f1.1 f2.1 (slo_ge _) k).2 m q c hb) _, ?_⟩
        rw [← RCA0.add_zero (leng (RR S k (mp1 p))), nth_app2]; exact F
      · rw [nth_app2] at hb
        have wK : ∀ i, i < leng (mpk p) → Wt (nth (Rl S k (mpk p)) i) := fun i hi => by rw [nth_Rl _ _ _ hi]; exact (fr_RR _ (l3 i hi) k).1
        obtain ⟨r, r1, r2, r3, r4, r5⟩ := bad_wr ⟨Lb_ne0 _ _ _ _, Lb_first _ _ _ _, slo_ge _⟩ (gt_Lb f1.1 f2.1 (slo_ge _) k) (by rw [leng_Lb, tbl]; exact le_add_self.trans le_self_add) wK (mpw p) 0 m q' hb
        have B (w : 𝔐.N) : wr (dat (Lb S k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (frs S k (RR S k (mp1 p)) (RR S k (mp2 p))))) (slo (frs S k (RR S k (mp1 p)) (RR S k (mp2 p)))) (leng (mpk p)) (Rl S k (mpk p))) 0 w = blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) w := rfl
        simp only [B] at r2 r3 r4 r5
        have E2 := RR_blk (S := S) k (mp1 p) (mp2 p) (mpk p) (tak (mpw p) r)
        have lt : leng (tak (mpw p) r) = r := by
          have e := congrArg leng (tak_drp lw r)
          rw [Skl.leng_app, ← leng_drp (mpw p) r r1.le, add_comm] at e; exact add_left_cancel e
        have m0 : leng (blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) (tak (mpw p) r)) ≠ m := fun z => by
          rw [z] at r5; exact thr_ne (hb.1.symm.trans r5).symm
        refine ⟨k, kb, mov (mp1 p) (mp2 p) (mpk p) (tak (mpw p) r), ?_, leg_mov.mpr ⟨l1, l2, ⟨lK, l3⟩, ls_tak lw r, fun i hi => ?_⟩, ?_⟩
        · rw [lt_succ_le]; conv_rhs => rw [e]
          exact cons_mono le_rfl (cons_mono le_rfl (cons_mono le_rfl (cons_mono le_rfl (tak_le _ _ lw))))
        · have ir : i < r := lt ▸ hi
          have : nth (mpw p) i = nth (tak (mpw p) r) i := by conv_lhs => rw [← tak_drp lw r, nth_app1 hi]
          rw [← this]; exact l4 i (ir.trans r1)
        · rw [E2, Skl.leng_app, Skl.leng_app]
          refine ⟨by rw [tak_app, tak_app, r4], add_lt_add_right (add_lt_add_right (lt_of_le_of_ne r2 m0) _) _, ?_, by rw [nth_app2, nth_app2]; exact r5⟩
          rw [add_assoc, add_assoc]; exact add_lt_add_right (add_lt_add_right r3 _) _
  obtain ⟨l, -, u, -, h⟩ := this
  exact ⟨l, u, h⟩

'''
s=s[:a]+fr+s[b:]
s=s.replace('of constant length, without a row (0,·,·,3,…). -/','of constant length. -/')
s=sub(s,'(g : ∀ j, nu 4 ≤ j → Gd (X j)) : Base 𝔐 where','(g : ∀ j, nu 4 ≤ j → Wt (X j)) : Base 𝔐 where')
s=sub(s,'  gd j h := (S.gd j h).app (g j h)\n','  wt j h := All.app (S.wt j h) (g j h)\n')
s=sub(s,'fun j h => .cons (gr_nod h _) .nil','fun j h => .cons (gr_nod h _).1 .nil')
s=sub(s,'fun j _ => .cons (gr_thr _ _ _ _ _) .nil','fun j _ => .cons (gr_thr _ _ _ _ _).1 .nil')
s=sub(s,'  gd _ h := gd_Tb h k\n','  wt _ h := (gt_Tb h k).1\n')
open('RoadWeakBaseBatRow.lean','w').write(s)
