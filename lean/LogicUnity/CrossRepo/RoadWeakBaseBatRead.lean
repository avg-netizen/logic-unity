import LogicUnity.CrossRepo.RoadWeakBaseBatRow

/-!
# WEAK BASE, tapes over any base step without a condition on the rows, part 2: unique reading, in every model of RCA₀

* `Nk`, `kid_lt`, `blocks`: U.5 for words whose kids satisfy: if a kid A is a proper beginning of a kid A′, the row number |A| of A′ is not bad.
* **`nb_all`** (B.2, B.3): this holds for the rows of legal sources, over each base step S. The induction is on the length of the shorter tape, for a Π⁰₁ statement.
* **`unique_reading`**: p, q legal and R_k(p) = R_l(q) over one step S give p⟨k⟩ = q⟨l⟩.

The other proofs are those of `RoadWeakBaseUrdRead` and `RoadWeakBaseBasRead`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Bat
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local irreducible] Lr Lb Tb blk slo frs wr dat

section
variable {a b c d e i j k l m n o p q r w x y z t K L M P Q U V W X Y Z xs i' k' d' w' A A' K' L' P' Q' R R' X' : 𝔐.N} {S : Base 𝔐}

/-- **U.3 (i)**, one direction. -/
theorem lev (hP : Fr P) (Q P' Q' j j' : 𝔐.N) (h : k < k') (e : fe (nth (Lb S k P Q j) (tbl S k + nu 4)) = 0 ↔ fe (nth (Lb S k' P' Q' j') (tbl S k + nu 4)) = 0) : False := by
  have a := (Lb_fst (S := S) (pos_of hP.2.2) k Q j).mpr hP.first
  rw [RCA0.add_zero, e, Lb_low h] at a
  exact thr_ne a
/-- **U.3 (ii)**. -/
theorem bas (hQ : Fr Q) (Q' j j' : 𝔐.N) (h : leng P < leng P') (t : fe (nth P' (leng P)) = thr)
    (e : fe (nth (Lb S k P Q j) (tbl S k + (nu 4 + leng P))) = 0 ↔ fe (nth (Lb S k P' Q' j') (tbl S k + (nu 4 + leng P))) = 0) : False := by
  have a := (Lb_snd (S := S) k P Q j 0).mpr hQ.first
  rw [RCA0.add_zero, e, Lb_fst h, t] at a
  exact thr_ne a
theorem cs_Lb (k P Q j X : 𝔐.N) : Cs (app (Lb S k P Q j) X) := by
  refine .inr ?_
  rw [Skl.nth_hd (app_ne0 (Lb_ne0 _ _ _ _) _), hd_app (Lb_ne0 _ _ _ _), ← Skl.nth_hd (Lb_ne0 _ _ _ _), Lb_first]
theorem big (hP : Fr P) {k Q j m : 𝔐.N} (h : m ≤ tbl S k) : m + nu 4 < leng (Lb S k P Q j) := by
  rw [leng_Lb]; exact add_lt_add_of_le_of_lt h (lt_add_of_pos_right _ ((pos_of hP.2.2).trans_le le_self_add))
/-- One place, one first piece: the level, the second piece and the rest are determined. -/
theorem piece_eq (hP : Fr P) (hQ : Wt Q) (hQ' : Wt Q') (hj : nu 4 ≤ j) (hX : Cs X) (hX' : Cs X') (h : app (Lb S k P Q j) X = app (Lb S k' P Q' j) X') : k = k' ∧ Q = Q' ∧ X = X' := by
  have kk : k = k' := by
    rcases lt_trichotomy k k' with q | q | q
    · exact (lev hP Q P Q' j j q (by rw [← nth_app1 (big hP le_rfl) X, h, nth_app1 (big hP (tbl_mono q.le))])).elim
    · exact q
    · exact (lev hP Q' P Q j j q (by rw [← nth_app1 (big hP le_rfl) X', ← h, nth_app1 (big hP (tbl_mono q.le))])).elim
  subst kk
  rw [Lb, Lb, dbl, dbl, app_as, app_as, app_as, app_as] at h
  have d0 {A x : 𝔐.N} : x + leng (Bl P j A) ≠ 0 := fun e => by
    rw [leng_Bl] at e
    exact (nu_ne (𝔐 := 𝔐) (i := 4) (j := 0) (by decide)) (le_antisymm ((le_self_add.trans le_add_self).trans e.le) _root_.zero_le)
  obtain ⟨a, b⟩ := snd_eq (nu_pos4 (hj.trans le_self_add)).2.2.1 d0 hQ hQ' (app_cl (app_cl h)) hX hX'
  exact ⟨rfl, a, b⟩
/-! ### The blocks (U.5), with the condition on bad rows as a hypothesis -/

/-- If the renamed copy of A′ with R′ after it begins with that of A, and |A| ≤ |A′|, then A′ begins with A. -/
theorem tak_eq (hA : Wt A) (hA' : Wt A') (l : leng A ≤ leng A') (h : app (tup o W (trel c d A)) R = app (tup o W (trel c d A')) R') : tak A' (leng A) = A := by
  have e := tak_drp hA'.1 (leng A)
  have w : Wt (tak A' (leng A)) := ⟨ls_tak hA'.1 _, fun n hn => by have := hA'.2 n (hn.trans_le (leng_tak _ _).1); rwa [← e, nth_app1 hn] at this⟩
  have k : leng (tak A' (leng A)) = leng A := leng_tak_eq hA'.1 l
  rw [← e, trel, trel, tup, tup, act_app, act_app, app_as] at h
  exact (rel_inj hA w (up_inj (wt_rel hA c d) (wt_rel w c d) (app_inj (wt_up (wt_rel hA c d) o W).1 (wt_up (wt_rel w c d) o W).1 (by simp only [tup, trel, leng_act, k]) h).1)).symm
theorem kid_lt (hA : Wt A) (hA' : Wt A') (nb : tak A' (leng A) = A → leng A < leng A' → ¬ Bad (nth A' (leng A))) (ho : nu 4 ≤ o) (hl : l ≠ 0) (hR : Fol o W R)
    (h : app (tup o W (trel (mns o (nu 3)) (mns o (nu 4) + l) A)) R = app (tup o W (trel (mns o (nu 3)) (mns o (nu 4) + l) A')) R') : ¬ leng A < leng A' := fun q => by
  have o1 : thr < o := thr_lt4.trans_le ho
  have d0 : mns o (nu 4) + l ≠ 0 := fun e => hl (le_antisymm (le_add_self.trans e.le) _root_.zero_le)
  have T := tak_eq hA hA' q.le h
  obtain ⟨R0, e⟩ := at_end h (by simpa only [tup, trel, leng_act] using q)
  simp only [tup, trel, leng_act, nth_act] at e
  rcases hR with hR | hR | ⟨f0, s, hs, f1⟩
  · exact R0 hR
  · rw [e, fe_rrow (up_zero (thr_pos.trans o1) _), up_low o1, fe_rrow (rel_zero _ _)] at hR
    exact rel_thr (nu_pos4 ho).2.2.1 d0 _ hR
  · rw [e, fe_rrow (up_zero (thr_pos.trans o1) _), up_low (thr_pos.trans o1), fe_rrow (rel_zero _ _), rel_eq0] at f0
    rw [e, ff_rrow (up_zero (thr_pos.trans o1) _), ff_rrow (rel_zero _ _)] at f1
    refine nb T q ⟨f0, ?_⟩
    generalize ff (nth A' (leng A)) = x at f1
    rcases lt_trichotomy x thr with c | c | c
    · rw [eact_rel, if_pos c, eact_up, if_pos (c.trans o1)] at f1
      exact absurd (f1 ▸ le_self_add : o ≤ x) (c.trans o1).not_ge
    · exact c
    · have : o + l ≤ x + (mns o (nu 4) + l) := by
        have h4 : nu 4 ≤ x := by rw [show (nu 4 : 𝔐.N) = nu 3 + 1 from rfl, ← thr_nu]; exact (succ_le _ _).mpr c
        conv_lhs => rw [← mns_add ho]
        rw [add_assoc]; exact add_le_add_left h4 _
      have big : o < x + (mns o (nu 4) + l) := (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hl)).trans_le this
      rw [eact_rel, if_neg c.not_gt, if_neg c.ne', eact_up, if_neg big.not_gt] at f1
      exact absurd f1 (add_lt_add_of_lt_of_le big hs).ne'

/-- Each kid is a tape of rows. -/
def Ks (d K : 𝔐.N) : Prop := ∀ i, i < d → Wt (nth K i)
/-- If a kid A of one word is a proper beginning of a kid A′ of the other, the row number |A| of A′ is not bad. -/
def Nk (d d' K K' w w' : 𝔐.N) : Prop := ∀ r, r < leng w → ∀ r', r' < leng w' → nth w r < d → nth w' r' < d' →
  (tak (nth K' (nth w' r')) (leng (nth K (nth w r))) = nth K (nth w r) → leng (nth K (nth w r)) < leng (nth K' (nth w' r')) → ¬ Bad (nth (nth K' (nth w' r')) (leng (nth K (nth w r))))) ∧
  (tak (nth K (nth w r)) (leng (nth K' (nth w' r'))) = nth K' (nth w' r') → leng (nth K' (nth w' r')) < leng (nth K (nth w r)) → ¬ Bad (nth (nth K (nth w r)) (leng (nth K' (nth w' r')))))
theorem sig_nk (d d' K K' : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Nk d d' K K' (v 0) (v 1) := by unfold Nk; rdd [sig_bad.ap1, fn_leng.app1, fn_nth.app2, fn_tak.app2]
theorem Nk.tl (h : Nk d d' K K' w w') (w0 : w ≠ 0) (w0' : w' ≠ 0) : Nk d d' K K' (tl w) (tl w') := fun r hr r' hr' => by
  have := h (r + 1) ((Skl.succ_lt_leng w0).mpr hr) (r' + 1) ((Skl.succ_lt_leng w0').mpr hr')
  rwa [Skl.nth_tl w0, Skl.nth_tl w0'] at this
/-- **U.5**. -/
theorem blocks (hB : Ba L o) (hK : Ks d K) (hK' : Ks d' K') : ∀ w xs w' X X', Nk d d' K K' w w' → Skl.Scp (d + leng xs) w → Skl.Scp (d' + leng xs) w' → Cs X → Cs X' → Pos xs →
    app (wr (dat L o d K) xs w) X = app (wr (dat L o d' K') xs w') X' → Agr L d d' K K' w w' X X' := by
  refine strong5 (by unfold Agr fe; tdd [(sig_nk d d' K K').ap2, Skl.sig_scp.ap2, sig_cs.ap1, sig_pos.ap1, fn_app.app2, fn_wr.app3, fn_leng.app1, (sig_lr2 d d' K K').ap2, fn_nth.app2]) fun w ih xs w' X X' hN hw hw' hX hX' hx e => ?_
  have no {l : 𝔐.N} (h : l < 0) : False := not_lt_zero _ h
  by_cases w0 : w = 0
  · subst w0
    rw [wr_nil, app_nil] at e
    unfold Agr; rw [leng_nil]
    exact ⟨fun r h => (no h).elim, fun _ => by rw [e, Skl.leng_app]; exact le_add_self, fun h => (no h).elim⟩
  by_cases w0' : w' = 0
  · subst w0'
    rw [wr_nil, app_nil, wr_ne0 w0, app_as] at e
    unfold Agr; rw [leng_nil]
    refine ⟨fun r _ h => (no h).elim, fun h => absurd (leng_eq_zero.mp (le_antisymm h _root_.zero_le)) w0, fun _ => ?_⟩
    rcases lt_or_ge (hd w) d with h | h
    · rw [← e, kid_rows h]
      exact ⟨by rw [Skl.leng_app, tup, leng_act]; exact le_self_add, fun n hn => kid_first hB _ _ _ hn⟩
    · obtain ⟨a, -⟩ := link_first h L o K xs (app (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) X)
      rw [e] at a
      rcases hX' with k | k
      · rw [k, pce_link h, app_cons] at e; exact absurd e (cons_ne _ _)
      · exact absurd (a.symm.trans k).symm thr_ne
  rw [wr_ne0 w0, wr_ne0 w0', app_as, app_as] at e
  -- the first letters are related, and their blocks are equal
  have key : Lr d d' K K' (hd w) (hd w') ∧ pce (dat L o d K) xs (hd w) = pce (dat L o d' K') xs (hd w') := by
    rcases lt_or_ge (hd w) d with h | h <;> rcases lt_or_ge (hd w') d' with h' | h'
    · rw [kid_rows h, kid_rows h'] at e
      have e := app_cl e
      have f := fol_wr (K := K) (n := leng (pce (dat L o d K) xs (hd w))) hB (scp_tl hw w0 _) hX
      have f' := fol_wr (K := K') (n := leng (pce (dat L o d' K') xs (hd w'))) hB (scp_tl hw' w0' _) hX'
      have l0 : leng L ≠ 0 := mt leng_eq_zero.mp hB.1
      have a := hK _ h; have a' := hK' _ h'
      obtain ⟨N1, N2⟩ := hN 0 (Skl.zero_lt_leng w0) 0 (Skl.zero_lt_leng w0') (by rwa [Skl.nth_hd w0]) (by rwa [Skl.nth_hd w0'])
      rw [Skl.nth_hd w0, Skl.nth_hd w0'] at N1 N2
      have l : leng (nth K (hd w)) = leng (nth K' (hd w')) :=
        le_antisymm (not_lt.mp (kid_lt a' a N2 hB.2.2.2 l0 f' e.symm)) (not_lt.mp (kid_lt a a' N1 hB.2.2.2 l0 f e))
      have := rel_inj a a' (up_inj (wt_rel a _ _) (wt_rel a' _ _) (app_inj (wt_up (wt_rel a _ _) _ _).1 (wt_up (wt_rel a' _ _) _ _).1 (by simp only [tup, trel, leng_act, l]) e).1)
      exact ⟨by unfold Lr; exact .inl ⟨h, h', this⟩, by rw [pce_kid h, pce_kid h', this]⟩
    · have a := (link_first h' L o K' xs (app (wr (dat L o d' K') (snc xs (leng (pce (dat L o d' K') xs (hd w')))) (tl w')) X')).1
      rw [← e, kid_rows h, kid_thr hB] at a; exact absurd a thr_ne
    · have a := (link_first h L o K xs (app (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) X)).1
      rw [e, kid_rows h', kid_thr hB] at a; exact absurd a thr_ne
    · have a := (link_first h L o K xs (app (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) X)).2
      rw [e, (link_first h' L o K' xs _).2] at a
      have q := hw 0 (Skl.zero_lt_leng w0)
      have q' := hw' 0 (Skl.zero_lt_leng w0')
      rw [Skl.nth_hd w0, RCA0.add_zero, ← mns_add h] at q
      rw [Skl.nth_hd w0', RCA0.add_zero, ← mns_add h'] at q'
      have := tot_inj hx (lt_of_add_lt_add_left q') (lt_of_add_lt_add_left q) (add_left_cancel a)
      exact ⟨by unfold Lr; exact .inr ⟨h, h', this.symm⟩, by rw [pce_link h, pce_link h', this]⟩
  obtain ⟨k1, k2⟩ := key
  rw [← k2] at e
  obtain ⟨a, b, c⟩ := ih _ (tl_lt w0) _ _ _ _ (hN.tl w0 w0') (scp_tl hw w0 _) (scp_tl hw' w0' _) hX hX' (pos_snc hx (pce_ne hB _ _ _ _)) (app_cl e)
  unfold Agr
  rw [Skl.leng_ne w0, Skl.leng_ne w0']
  refine ⟨fun r hr hr' => ?_, fun h => b (le_of_add_le_add_right h), fun h => c (lt_of_add_lt_add_right h)⟩
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rwa [Skl.nth_hd w0, Skl.nth_hd w0']
  · rw [nth_ne w0, nth_ne w0']; exact a r (lt_of_add_lt_add_right hr) (lt_of_add_lt_add_right hr')


/-! ### Moves -/

/-- The raises in front of a source, left out. -/
theorem strip (h : Leg p) (k : 𝔐.N) : ∃ k' m, (m = 0 ∨ Mo m) ∧ RR S k p = RR S k' m ∧ cp k p = cp k' m := by
  have : ∃ q, q < p + k + p + 1 ∧ ∃ m, m < p + 1 ∧ ((m = 0 ∨ Mo m) ∧ RR S k p = RR S q m ∧ cp k p = cp q m) := by
    refine strong2 (R := fun p k => Leg p → ∃ q, q < p + k + p + 1 ∧ ∃ m, m < p + 1 ∧ ((m = 0 ∨ Mo m) ∧ RR S k p = RR S q m ∧ cp k p = cp q m)) (by rdd [sig_leg.ap1, sig_mo.ap1, (fn_RR S).app2, fn_cp.app2]) (fun p ih k h => ?_) p k h
    rcases leg_iff.mp h with rfl | ⟨e, l⟩ | h'
    · exact ⟨k, by rw [_root_.zero_add, RCA0.add_zero]; exact lt_succ_self _, 0, lt_succ_self _, .inl rfl, rfl, rfl⟩
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      obtain ⟨q, hq, m, hm, a, b, c⟩ := ih _ (tl_lt p0) (k + 1) l
      have t : tl p + 1 ≤ p := (succ_le _ _).mpr (tl_lt p0)
      refine ⟨q, hq.trans_le ?_, m, hm.trans_le (add_le_add_left (tl_le p) 1), a, ?_, ?_⟩
      · have : tl p + (k + 1) + tl p + 1 = (tl p + 1) + k + (tl p + 1) := by ring
        rw [this]; exact (add_le_add (add_le_add_left t k) t).trans le_self_add
      · conv_lhs => rw [e, RR_rai]
        exact b
      · conv_lhs => rw [e, cp_rai]
        exact c
    · exact ⟨k, by rw [add_comm p k, add_assoc, add_assoc]; exact lt_add_of_pos_right _ ((lt_succ_self p).trans_le' _root_.zero_le |>.trans_le le_add_self), p, lt_succ_self _, .inr ⟨h, h'.1⟩, rfl, rfl⟩
  obtain ⟨q, -, m, -, h⟩ := this
  exact ⟨q, m, h⟩
/-- The two pieces of the rows of a move. -/
noncomputable def P1 (S : Base 𝔐) (k m : 𝔐.N) : 𝔐.N := RR S k (mp1 m)
noncomputable def P2 (S : Base 𝔐) (k m : 𝔐.N) : 𝔐.N := RR S k (mp2 m)
noncomputable def Bk (S : Base 𝔐) (k m : 𝔐.N) : 𝔐.N := blk S k (P1 S k m) (P2 S k m) (mpk m) (mpw m)
theorem mo_rows (h : Mo m) (k : 𝔐.N) : RR S k m = app (P1 S k m) (app (Lb S k (P1 S k m) (P2 S k m) (slo (P1 S k m))) (Bk S k m)) := by
  rw [Bk, P1, P2, ← RR_blk, ← h.2]
theorem mo_fr1 (h : Mo m) (k : 𝔐.N) : Fr (P1 S k m) := fr_RR _ h.leg.1 k
theorem mo_fr2 (h : Mo m) (k : 𝔐.N) : Fr (P2 S k m) := fr_RR _ h.leg.2.1 k
theorem mo_ks (h : Mo m) (k : 𝔐.N) : Ks (leng (mpk m)) (Rl S k (mpk m)) := fun i hi => by rw [nth_Rl _ _ _ hi]; exact (fr_RR _ (h.leg.2.2.1 i hi) k).1
theorem mo_ba (h : Mo m) (k : 𝔐.N) : Ba (Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m)))) (slo (frs S k (P1 S k m) (P2 S k m))) :=
  ⟨Lb_ne0 _ _ _ _, (gt_Lb ((mo_fr1 h k)).1 ((mo_fr2 h k)).1 (slo_ge _) k).1.1, Lb_first _ _ _ _, slo_ge _⟩
theorem mo_cs (h : Mo m) (k : 𝔐.N) (hX : Cs X) : Cs (app (Bk S k m) X) := by
  by_cases w0 : mpw m = 0
  · rw [Bk, blk, w0, wr_nil, app_nil]; exact hX
  · have q := h.leg.2.2.2 0 (Skl.zero_lt_leng w0)
    rw [Skl.nth_hd w0, RCA0.add_zero] at q
    rw [Bk, blk, wr_ne0 w0, app_as, kid_rows q]; exact .inr (kid_thr ((mo_ba h k)) _ _)
/-- Below M: if R_c(a) is a proper beginning of R_{c'}(a'), the next row of R_{c'}(a') is not bad. Proved for all M in `nb_all`. -/
def NB (S : Base 𝔐) (M : 𝔐.N) : Prop := ∀ c a c' a', Leg a → Leg a' → leng (RR S c a) < M → tak (RR S c' a') (leng (RR S c a)) = RR S c a → leng (RR S c a) < leng (RR S c' a') → ¬ Bad (nth (RR S c' a') (leng (RR S c a)))
theorem mo_kid (h : Mo m) (k : 𝔐.N) (hr : r < leng (mpw m)) (c : nth (mpw m) r < leng (mpk m)) : leng (nth (Rl S k (mpk m)) (nth (mpw m) r)) < leng (RR S k m) := by
  rw [(mo_rows h), Skl.leng_app, Skl.leng_app]
  exact lt_of_lt_of_le (by rw [Bk, blk]; exact kid_short (mo_ba (S := S) h k) (K := Rl S k (mpk m)) (mpw m) 0 r hr c) (le_add_self.trans le_add_self : leng (Bk S k m) ≤ _)
theorem mo_nk (N : NB S M) (hm : Mo m) (hn : Mo n) (lm : leng (RR S k m) ≤ M) (ln : leng (RR S l n) ≤ M) : Nk (leng (mpk m)) (leng (mpk n)) (Rl S k (mpk m)) (Rl S l (mpk n)) (mpw m) (mpw n) := fun r hr r' hr' c c' => by
  have a := (mo_kid (S := S) hm k hr c).trans_le lm; have b := (mo_kid (S := S) hn l hr' c').trans_le ln
  rw [nth_Rl _ _ _ c] at a ⊢; rw [nth_Rl _ _ _ c'] at b ⊢
  exact ⟨N _ _ _ _ (hm.leg.2.2.1 _ c) (hn.leg.2.2.1 _ c') a, N _ _ _ _ (hn.leg.2.2.1 _ c') (hm.leg.2.2.1 _ c) b⟩
/-- Two moves on one tape, with equal first pieces: the levels, the second pieces are equal, and the blocks agree. -/
theorem move_eq (N : NB S M) (hm : Mo m) (hn : Mo n) (lm : leng (RR S k m) ≤ M) (ln : leng (RR S l n) ≤ M) (hX : Cs X) (hY : Cs Y) (h : app (RR S k m) X = app (RR S l n) Y) (e : leng (P1 S k m) = leng (P1 S l n)) :
    k = l ∧ P1 S k m = P1 S l n ∧ P2 S k m = P2 S l n ∧ Agr (Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m)))) (leng (mpk m)) (leng (mpk n)) (Rl S k (mpk m)) (Rl S l (mpk n)) (mpw m) (mpw n) X Y := by
  rw [(mo_rows hm), (mo_rows hn), app_as, app_as, app_as, app_as] at h
  obtain ⟨a, b⟩ := app_inj (mo_fr1 hm k).1.1 (mo_fr1 hn l).1.1 e h
  rw [← a] at b
  obtain ⟨c, c', c''⟩ := piece_eq (mo_fr1 hm k) (mo_fr2 hm k).1 (mo_fr2 hn l).1 (slo_ge _) (mo_cs hm k hX) (mo_cs hn l hY) b
  refine ⟨c, a, c', ?_⟩
  have s1 : Skl.Scp (leng (mpk m) + leng (0 : 𝔐.N)) (mpw m) := by rw [leng_nil, RCA0.add_zero]; exact hm.leg.2.2.2
  have s2 : Skl.Scp (leng (mpk n) + leng (0 : 𝔐.N)) (mpw n) := by rw [leng_nil, RCA0.add_zero]; exact hn.leg.2.2.2
  refine blocks (mo_ba hm k) (mo_ks hm k) (mo_ks hn l) _ 0 _ _ _ (mo_nk N hm hn lm ln) s1 s2 hX hY pos_nil ?_
  rw [Bk, Bk, blk, blk, ← a, ← c', ← c] at c''
  rw [← c]; exact c''
/-- P = R_l(p) is followed by L_{l,P,Q}, Q = R_l(q), on the tape R_c(m) ++ Y. -/
def Beg (S : Base 𝔐) (l p q X c m Y : 𝔐.N) : Prop := Leg p ∧ Leg q ∧ Mo m ∧ Cs Y ∧ app (RR S l p) (app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X) = app (RR S c m) Y
theorem no_other_n (N : NB S M) : ∀ n z : 𝔐.N, Beg S (fst z) (fst (snd z)) (fst (snd (snd z))) (fst (snd (snd (snd z)))) (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z)))))) (snd (snd (snd (snd (snd (snd z)))))) →
    leng (RR S (fst z) (fst (snd z))) = n → leng (P1 S (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z))))))) < n → n < leng (RR S (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z)))))) ) → leng (RR S (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z))))))) ≤ M → False := by
  refine strong2 (by unfold Beg P1; rdd [sig_leg.ap1, sig_mo.ap1, sig_cs.ap1, fn_app.app2, (fn_RR S).app2, (fn_Lb S).app4, fn_slo.app1, fn_leng.app1, Fn.mp1]) fun n ih z => ?_
  have IH (n' : 𝔐.N) (h' : n' < n) (l p q X c m Y : 𝔐.N) (h : Beg S l p q X c m Y) (h1 : leng (RR S l p) = n') (h2 : leng (P1 S c m) < n') (h3 : n' < leng (RR S c m)) (h4 : leng (RR S c m) ≤ M) : False := by
    have := ih n' h' (pair l (pair p (pair q (pair X (pair c (pair m Y))))))
    simp only [fst_pair, snd_pair] at this
    exact this h h1 h2 h3 h4
  generalize fst z = l; generalize fst (snd z) = p; generalize fst (snd (snd z)) = q; generalize fst (snd (snd (snd z))) = X; generalize fst (snd (snd (snd (snd z)))) = c
  generalize fst (snd (snd (snd (snd (snd z))))) = m; generalize snd (snd (snd (snd (snd (snd z))))) = Y
  rintro ⟨hp, hq, hm, hY, E⟩ h1 h2 h3 h4
  obtain ⟨k, u, hu, e, -⟩ := strip (S := S) hp l
  have fP := fr_RR (S := S) p hp l
  have fQ := fr_RR (S := S) q hq l
  rcases hu with rfl | hu
  · rw [e, RR_seed, leng_fac] at h1
    exact ((mo_fr1 hm c).2.2.trans_lt h2).ne h1
  have hY1 : Cs (app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X) := cs_Lb _ _ _ _ _
  generalize hY' : app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X = Y1 at E hY1
  have E' : app (RR S k u) Y1 = app (RR S c m) Y := by rw [← e]; exact E
  have beg {k u Y c m Z : 𝔐.N} (hu : Mo u) (hm : Mo m) (hZ : Cs Z) (E : app (RR S k u) Y = app (RR S c m) Z) : Beg S k (mp1 u) (mp2 u) (app (Bk S k u) Y) c m Z :=
    ⟨hu.leg.1, hu.leg.2.1, hm, hZ, by rw [← E, (mo_rows hu), app_as, app_as]; rfl⟩
  have lu : leng (P1 S k u) < n := by
    rw [← h1, e, (mo_rows hu), Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  rcases lt_trichotomy (leng (P1 S c m)) (leng (P1 S k u)) with g | g | g
  · exact IH _ lu _ _ _ _ _ _ _ (beg hu hm hY E') rfl g (lu.trans h3) h4
  · obtain ⟨a, b, d, A1, A2, A3⟩ := move_eq N hm hu h4 (by rw [← e, h1]; exact h3.le.trans h4) hY hY1 E'.symm g
    have len := leng_app_eq E
    rw [h1] at len
    rcases le_or_gt (leng (mpw m)) (leng (mpw u)) with r | r
    · have := A2 r
      exact absurd len ((add_lt_add_left h3 _).trans_le (add_le_add_right this _)).ne
    · obtain ⟨B1, B2⟩ := A3 r
      -- both pieces are at the row after P
      have fA := mo_fr1 (S := S) hm c
      have hh {t : 𝔐.N} (h1 : t < leng (Lb S l (RR S l p) (RR S l q) (slo (RR S l p)))) (h2 : t < leng (Lb S c (P1 S c m) (P2 S c m) (slo (frs S c (P1 S c m) (P2 S c m))))) :
          fe (nth (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) t) = 0 ↔ fe (nth (Lb S c (P1 S c m) (P2 S c m) (slo (frs S c (P1 S c m) (P2 S c m)))) t) = 0 := by
        have := B2 t h2; rwa [← hY', nth_app1 h1] at this
      rcases lt_trichotomy l c with v | v | v
      · exact lev fP _ _ _ _ _ v (hh (big fP le_rfl) (big fA (tbl_mono v.le)))
      · subst v
        refine bas (mo_fr2 hm l) _ _ _ (h1.symm ▸ h2) ?_ (hh ?_ ?_).symm
        · rw [e, (mo_rows hu), ← b, ← RCA0.add_zero (leng (P1 S l m)), nth_app2, Skl.nth_hd (app_ne0 (Lb_ne0 _ _ _ _) _), hd_app (Lb_ne0 _ _ _ _), ← Skl.nth_hd (Lb_ne0 _ _ _ _), Lb_first]
        · rw [leng_Lb]; exact add_lt_add_right (add_lt_add_right ((h1.symm ▸ h2 : leng (P1 S l m) < leng (RR S l p)).trans_le le_self_add) _) _
        · rw [leng_Lb]; exact add_lt_add_right (add_lt_add_right (lt_add_of_pos_right _ (pos_of (mo_fr2 hm l).2.2)) _) _
      · exact lev fA _ _ _ _ _ v (hh (big fP (tbl_mono v.le)) (big fA le_rfl)).symm
  · exact IH _ h2 _ _ _ _ _ _ _ (beg hm hu hY1 E'.symm) rfl g (by rw [← e, h1]; exact h2) (by rw [← e, h1]; exact h3.le.trans h4)
/-- **U.6**: a section R_c(m) of a tape has no other beginning between its base and its end. -/
theorem no_other (N : NB S M) (h : Beg S l p q X c m Y) (hM : leng (RR S c m) ≤ M) : ¬ (leng (P1 S c m) < leng (RR S l p) ∧ leng (RR S l p) < leng (RR S c m)) := fun ⟨a, b⟩ => by
  have := no_other_n N (leng (RR S l p)) (pair l (pair p (pair q (pair X (pair c (pair m Y))))))
  simp only [fst_pair, snd_pair] at this
  exact this h trivial a b hM
/-- **B.2 (ii)**: if R_c(a) is a proper beginning of R_{c'}(a'), the next row of R_{c'}(a') is not bad. The statement is Π⁰₁, by induction on |R_c(a)|. -/
theorem nb_all (S : Base 𝔐) (M : 𝔐.N) : NB S M := by
  have : ∀ n c a c' a', Leg a → Leg a' → leng (RR S c a) = n → tak (RR S c' a') n = RR S c a → n < leng (RR S c' a') → ¬ Bad (nth (RR S c' a') n) := by
    refine strong5 (by rdd [sig_leg.ap1, sig_bad.ap1, (fn_RR S).app2, fn_leng.app1, fn_nth.app2, fn_tak.app2]) fun n ih c a c' a' ha ha' ln ht hl hb => ?_
    have N : NB S n := fun c a c' a' h h' l t l' => ih _ l c a c' a' h h' rfl t l'
    have fA := fr_RR (S := S) a ha c
    have n5 : nu 5 ≤ n := ln ▸ fA.2.2
    obtain ⟨l, u, hu, u2, u3, u4, u5⟩ := cut ha' hl (pos_of n5).ne' hb
    have fU := fr_RR (S := S) u hu l
    -- A = R_c(a) begins with R_l(u); there a row (3,…) stands
    have E : app (RR S c' a') 0 = app (RR S c a) (drp (RR S c' a') n) := by rw [← ht, tak_drp (fr_RR (S := S) a' ha' c').1.1, app_zero (fr_RR (S := S) a' ha' c').1.1]
    have E := (app_zero (fr_RR (S := S) a' ha' c').1.1).symm.trans E
    rw [E, tak_app_le (by rw [ln]; exact u3.le)] at u2
    rw [E, nth_app1 (by rw [ln]; exact u3)] at u5
    clear E hb hl ht
    generalize hY : drp (RR S c a) (leng (RR S l u)) = Y1
    have E : app (RR S l u) Y1 = RR S c a := by rw [← hY]; exact (congrArg (app · _) u2.symm).trans (tak_drp fA.1.1 _)
    have lY : leng (RR S l u) + leng Y1 = n := by rw [← Skl.leng_app, E, ln]
    have cY : Cs Y1 := .inr (by rw [← E, ← RCA0.add_zero (leng (RR S l u)), nth_app2] at u5; exact u5)
    have Y0 : leng Y1 ≠ 0 := fun z => by rw [z, RCA0.add_zero] at lY; exact u3.ne lY
    have Yt : leng Y1 < leng (S.T 0) := lt_of_add_lt_add_left (lY.symm ▸ u4 : leng (RR S l u) + leng Y1 < _)
    obtain ⟨c, m, hm, e, -⟩ := strip (S := S) ha c
    obtain ⟨l, v, hv, f, -⟩ := strip (S := S) hu l
    rw [e] at E ln; rw [f] at E lY u3 u4 fU
    have T0 {k P Q j : 𝔐.N} : leng (S.T 0) < leng (Lb S k P Q j) := by
      rw [leng_Lb, tbl]; exact (le_add_self : leng (S.T 0) ≤ _).trans_lt (lt_add_of_pos_right _ ((nu_lt (i := 0) (j := 4) (by decide)).trans_le le_self_add))
    rcases hm with rfl | hm
    · rw [RR_seed, leng_fac] at ln; exact (fU.2.2.trans_lt u3).ne ln
    have lA : leng (P1 S c m) + leng (S.T 0) < n := by
      rw [← ln, (mo_rows hm), Skl.leng_app, Skl.leng_app]; exact add_lt_add_right (T0.trans_le le_self_add) _
    have l0 : leng (P1 S c m) < leng (RR S l v) := lt_of_add_lt_add_right (lA.trans u4)
    rcases hv with rfl | hv
    · rw [RR_seed, leng_fac] at l0; exact ((mo_fr1 (S := S) hm c).2.2.trans_lt l0).ne rfl
    have pV : leng (P1 S l v) < leng (RR S l v) := by
      rw [(mo_rows hv), Skl.leng_app]; exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
    have E0 : app (RR S l v) Y1 = app (RR S c m) 0 := by rw [E, app_zero (fr_RR (S := S) m hm.1 c).1.1]
    rcases lt_trichotomy (leng (P1 S c m)) (leng (P1 S l v)) with g | g | g
    · refine no_other N (l := l) (p := mp1 v) (q := mp2 v) (X := app (Bk S l v) Y1) (c := c) (m := m) (Y := 0) ⟨hv.leg.1, hv.leg.2.1, hm, .inl rfl, ?_⟩ ln.le ⟨g, pV.trans (ln.symm ▸ u3)⟩
      rw [← E0, (mo_rows hv), app_as, app_as]; rfl
    · obtain ⟨-, -, -, -, A2, A3⟩ := move_eq N hm hv ln.le u3.le (.inl rfl) cY E0.symm g
      rcases le_or_gt (leng (mpw m)) (leng (mpw v)) with r | r
      · have := A2 r; rw [leng_nil] at this; exact Y0 (le_antisymm this _root_.zero_le)
      · exact ((A3 r).1.trans_lt Yt).not_gt T0
    · refine no_other N (l := c) (p := mp1 m) (q := mp2 m) (X := app (Bk S c m) 0) (c := l) (m := v) (Y := Y1) ⟨hm.leg.1, hm.leg.2.1, hv, cY, ?_⟩ u3.le ⟨g, l0⟩
      rw [E0, (mo_rows hm), app_as, app_as]; rfl
  exact fun c a c' a' h h' _ t l => this _ c a c' a' h h' rfl t l
/-- The bases of two moves with the same rows have the same length. -/
theorem base_eq (hm : Mo m) (hn : Mo n) (h : RR S k m = RR S l n) : leng (P1 S k m) = leng (P1 S l n) := by
  have key {k l m n : 𝔐.N} (hm : Mo m) (hn : Mo n) (h : RR S k m = RR S l n) : ¬ leng (P1 S l n) < leng (P1 S k m) := fun a => by
    refine no_other (nb_all S _) (l := k) (p := mp1 m) (q := mp2 m) (X := app (Bk S k m) 0) (c := l) (m := n) (Y := 0) ⟨hm.leg.1, hm.leg.2.1, hn, .inl rfl, ?_⟩ le_rfl ⟨a, ?_⟩
    · rw [← h, (mo_rows hm), app_as, app_as]; rfl
    · rw [← h, (mo_rows hm), Skl.leng_app]
      exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  exact le_antisymm (not_lt.mp (key hm hn h)) (not_lt.mp (key hn hm h.symm))
/-- **Theorem U.** Legal sources with the same rows have the same value: R_k(p) = R_l(q) gives p⟨k⟩ = q⟨l⟩, also for different levels k, l. -/
theorem unique_reading (hp : Leg p) (hq : Leg q) (h : RR S k p = RR S l q) : cp k p = cp l q := by
  refine strong5 (R := fun n p q k l => Leg p → Leg q → RR S k p = RR S l q → leng (RR S k p) = n → cp k p = cp l q) (by rdd [sig_leg.ap1, (fn_RR S).app2, fn_leng.app1, fn_cp.app2]) (fun n ih p q k l hp hq h e => ?_) _ p q k l hp hq h rfl
  obtain ⟨k', u, hu, e1, e2⟩ := strip (S := S) hp k
  obtain ⟨l', v, hv, f1, f2⟩ := strip (S := S) hq l
  rw [e2, f2]
  rw [e1] at e; rw [e1, f1] at h
  have long {k m : 𝔐.N} (hm : Mo m) : RR S k m ≠ fac := fun k => by
    have := congrArg leng k
    rw [(mo_rows hm), Skl.leng_app, Skl.leng_app, leng_fac] at this
    exact ((mo_fr1 hm _).2.2.trans_lt (lt_add_of_pos_right _ ((Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add))).ne this.symm
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · rw [cp_seed, cp_seed]
  · rw [RR_seed] at h; exact absurd h.symm (long hv)
  · rw [RR_seed] at h; exact absurd h (long hu)
  obtain ⟨a, b, d, A1, -, A3⟩ := move_eq (nb_all S _) hu hv le_rfl (by rw [h]) (.inl rfl) (.inl rfl) (congrArg (app · 0) h) (base_eq hu hv h)
  obtain ⟨-, -, -, -, -, B3⟩ := move_eq (nb_all S _) hv hu le_rfl (by rw [h]) (.inl rfl) (.inl rfl) (congrArg (app · 0) h.symm) (base_eq hu hv h).symm
  subst a
  have L0 {k P Q j : 𝔐.N} : ¬ leng (Lb S k P Q j) ≤ leng (0 : 𝔐.N) := by rw [leng_nil]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).not_ge
  have lw : leng (mpw u) = leng (mpw v) := le_antisymm (not_lt.mp fun r => L0 (A3 r).1) (not_lt.mp fun r => L0 (B3 r).1)
  have s1 : leng (P1 S k' u) < n := by
    rw [← e, (mo_rows hu), Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  have s2 : leng (P2 S k' u) < n := by
    rw [← e, (mo_rows hu), Skl.leng_app, Skl.leng_app, leng_Lb]
    exact lt_add_of_pos_of_le (pos_of (mo_fr1 hu _).2.2) (le_trans (le_add_self.trans le_add_self) (le_add_self.trans le_self_add))
  have s3 : ∀ r, r < leng (mpw u) → nth (mpw u) r < leng (mpk u) → leng (RR S k' (nth (mpk u) (nth (mpw u) r))) < n := fun r hr c => by
    have := kid_short (mo_ba (S := S) hu k') (K := Rl S k' (mpk u)) (mpw u) 0 r hr c
    rw [nth_Rl _ _ _ c] at this
    rw [← e, (mo_rows hu), Skl.leng_app, Skl.leng_app]
    exact lt_of_lt_of_le (by rw [Bk, blk]; exact this) (le_add_self.trans le_add_self : leng (Bk S k' u) ≤ _)
  have v1 := ih _ s1 _ _ k' k' hu.leg.1 hv.leg.1 b rfl
  have v2 := ih _ s2 _ _ k' k' hu.leg.2.1 hv.leg.2.1 d rfl
  have cl (l i : 𝔐.N) := cpl_nth k' l i
  have v3 : sm (cpl k' (mpk u)) (rd (leng (mpk u)) (mpw u)) = sm (cpl k' (mpk v)) (rd (leng (mpk v)) (mpw v)) := by
    rw [← (cl (mpk u) 0).1, ← (cl (mpk v) 0).1]
    refine sum_eq lw (by rw [(cl _ 0).1]; exact hu.leg.2.2.2) fun r hr => ?_
    rw [(cl _ 0).1, (cl _ 0).1]
    have q := A1 r hr (lw ▸ hr)
    unfold Lr at q ⊢
    refine q.imp_left fun ⟨c, c', g⟩ => ⟨c, c', ?_⟩
    rw [nth_Rl _ _ _ c, nth_Rl _ _ _ c'] at g
    rw [(cl _ _).2 c, (cl _ _).2 c']
    exact ih _ (s3 r hr c) _ _ _ _ (hu.leg.2.2.1 _ c) (hv.leg.2.2.1 _ c') g rfl
  rw [hu.2, hv.2, cp_mov, cp_mov, v1, v2, v3]
end

end LogicUnity.CrossRepo.WeakBase.Bat
