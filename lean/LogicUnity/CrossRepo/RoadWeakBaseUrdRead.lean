import LogicUnity.CrossRepo.RoadWeakBaseUrdSum

/-!
# WEAK BASE, unique reading, part 4: legal sources with the same rows have the same value, in every model of RCA₀ (sections 1 to 5 of the proof)

* `lev`, `bas` (U.3): two pieces L_{k,P,Q}(j) and L_{k′,P′,Q′}(j′) with the same first entries have k = k′, and P is not a proper beginning of P′.
* `snd_eq` (U.4), `kid_lt`: the end of a renamed tape is determined by the first entries of what follows.
* `blocks` (U.5): the blocks of two words on one tape agree, letter by letter.
* `no_other` (U.6): a section of a tape has no other beginning after its base.
* **`unique_reading`** (Theorem U): p, q legal and R_k(p) = R_l(q) give p⟨k⟩ = q⟨l⟩.
No rank occurs. Each induction is on a number, for a Π⁰₁ formula.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Urd
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local irreducible] Lr Lb Tb blk slo frs wr dat

section
variable {a b c d d' e i i' j j' k k' l m n o p q r s w w' x y z A A' K K' L P P' Q Q' R R' U V W X X' Y Z xs : 𝔐.N}

theorem strong5 {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3) (v 4)) (s : ∀ x, (∀ y, y < x → ∀ a b c d, R y a b c d) → ∀ a b c d, R x a b c d) : ∀ x a b c d, R x a b c d := by
  intro x a b c d
  have := strong2 (R := fun x p => R x (fst p) (fst (snd p)) (fst (snd (snd p))) (snd (snd (snd p))))
    (h.fn (σ := ![fun v => v 0, fun v => fst (v 1), fun v => fst (snd (v 1)), fun v => fst (snd (snd (v 1))), fun v => snd (snd (snd (v 1)))]) (by intro i; fin_cases i <;> simp <;> rdd))
    (fun x ih p => s x (fun y hy a b c d => by have := ih y hy (pair a (pair b (pair c d))); simpa only [fst_pair, snd_pair] using this) _ _ _ _) x (pair a (pair b (pair c d)))
  simpa only [fst_pair, snd_pair] using this

/-! ### Level and base (U.3) -/

theorem pos_of (h : nu 5 ≤ m) : 0 < m := (nu_lt (i := 0) (by decide)).trans_le h
/-- **U.3 (i)**, one direction. -/
theorem lev (hP : Fr P) (Q P' Q' j j' : 𝔐.N) (h : k < k') (e : fe (nth (Lb k P Q j) (tbl k + nu 4)) = 0 ↔ fe (nth (Lb k' P' Q' j') (tbl k + nu 4)) = 0) : False := by
  have a := (Lb_fst (pos_of hP.2.2.2) k Q j).mpr hP.first
  rw [RCA0.add_zero, e, Lb_low h] at a
  exact thr_ne a
/-- **U.3 (ii)**. -/
theorem bas (hQ : Fr Q) (Q' j j' : 𝔐.N) (h : leng P < leng P') (t : fe (nth P' (leng P)) = thr)
    (e : fe (nth (Lb k P Q j) (tbl k + (nu 4 + leng P))) = 0 ↔ fe (nth (Lb k P' Q' j') (tbl k + (nu 4 + leng P))) = 0) : False := by
  have a := (Lb_snd k P Q j 0).mpr hQ.first
  rw [RCA0.add_zero, e, Lb_fst h, t] at a
  exact thr_ne a

/-! ### The end of a renamed tape (U.4) -/

/-- X is closed: empty, or its first row has the first entry 3. -/
def Cs (X : 𝔐.N) : Prop := X = 0 ∨ fe (nth X 0) = thr
theorem sig_cs : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cs (v 0) := by unfold Cs fe; tdd [fn_nth.app2]
theorem cs_app (h : Cs a) (k : Cs b) : Cs (app a b) := by
  by_cases a0 : a = 0
  · rwa [a0, app_nil]
  · refine .inr ?_
    rw [Skl.nth_hd (app_ne0 a0 b), hd_app a0, ← Skl.nth_hd a0]; exact h.resolve_left a0
theorem cs_Lb (k P Q j X : 𝔐.N) : Cs (app (Lb k P Q j) X) := by
  refine .inr ?_
  rw [Skl.nth_hd (app_ne0 (Lb_ne0 _ _ _ _) _), hd_app (Lb_ne0 _ _ _ _), ← Skl.nth_hd (Lb_ne0 _ _ _ _), Lb_first]
theorem leng_app_eq (h : app A X = app A' X') : leng A + leng X = leng A' + leng X' := by rw [← Skl.leng_app, h, Skl.leng_app]
/-- At the row number |A|, if A is shorter than A′. -/
theorem at_end (h : app A X = app A' X') (l : leng A < leng A') : X ≠ 0 ∧ nth X 0 = nth A' (leng A) := by
  constructor
  · rintro rfl
    have := leng_app_eq h
    rw [leng_nil, RCA0.add_zero] at this
    exact (l.trans_le le_self_add).ne this
  · rw [← nth_app2 A X 0, RCA0.add_zero, h, nth_app1 l]
theorem snd_lt (hc : c ≠ 0) (hd : d ≠ 0) (h : app (trel c d Q) X = app (trel c d Q') X') (hX : Cs X) : ¬ leng Q < leng Q' := fun l => by
  obtain ⟨a, b⟩ := at_end h (by rwa [trel, trel, leng_act, leng_act])
  have := hX.resolve_left a
  rw [b, trel, nth_act, fe_rrow (rel_zero _ _)] at this
  exact rel_thr hc hd _ this
/-- **U.4**. -/
theorem snd_eq (hc : c ≠ 0) (hd : d ≠ 0) (wQ : Wt Q) (wQ' : Wt Q') (h : app (trel c d Q) X = app (trel c d Q') X') (hX : Cs X) (hX' : Cs X') : Q = Q' ∧ X = X' := by
  have l : leng Q = leng Q' := le_antisymm (not_lt.mp (snd_lt hc hd h.symm hX')) (not_lt.mp (snd_lt hc hd h hX))
  obtain ⟨a, b⟩ := app_inj (wt_rel wQ c d).1 (wt_rel wQ' c d).1 (by rw [trel, trel, leng_act, leng_act, l]) h
  exact ⟨rel_inj wQ wQ' a, b⟩
theorem big (hP : Fr P) {k Q j m : 𝔐.N} (h : m ≤ tbl k) : m + nu 4 < leng (Lb k P Q j) := by
  rw [leng_Lb]; exact add_lt_add_of_le_of_lt h (lt_add_of_pos_right _ ((pos_of hP.2.2.2).trans_le le_self_add))
/-- One place, one first piece: the level, the second piece and the rest are determined. -/
theorem piece_eq (hP : Fr P) (hQ : Fr Q) (hQ' : Fr Q') (hj : nu 4 ≤ j) (hX : Cs X) (hX' : Cs X') (h : app (Lb k P Q j) X = app (Lb k' P Q' j) X') : k = k' ∧ Q = Q' ∧ X = X' := by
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
  obtain ⟨a, b⟩ := snd_eq (nu_pos4 (hj.trans le_self_add)).2.2.1 d0 hQ.1 hQ'.1 (app_cl (app_cl h)) hX hX'
  exact ⟨rfl, a, b⟩

/-! ### The end of a kid -/

/-- What can follow a block with the number of rows before it W: nothing, a row that begins with 3, or a link to a place ≤ o + W. -/
def Fol (o W R : 𝔐.N) : Prop := R = 0 ∨ fe (nth R 0) = thr ∨ (fe (nth R 0) = 0 ∧ ∃ s, s ≤ W ∧ ff (nth R 0) = o + s)
theorem kid_lt (hA : Fr A) (hA' : Fr A') (ho : nu 4 ≤ o) (hl : l ≠ 0) (hR : Fol o W R)
    (h : app (tup o W (trel (mns o (nu 3)) (mns o (nu 4) + l) A)) R = app (tup o W (trel (mns o (nu 3)) (mns o (nu 4) + l) A')) R') : ¬ leng A < leng A' := fun q => by
  have o1 : thr < o := thr_lt4.trans_le ho
  have d0 : mns o (nu 4) + l ≠ 0 := fun e => hl (le_antisymm (le_add_self.trans e.le) _root_.zero_le)
  obtain ⟨R0, e⟩ := at_end h (by simpa only [tup, trel, leng_act] using q)
  simp only [tup, trel, leng_act, nth_act] at e
  rcases hR with hR | hR | ⟨f0, s, hs, f1⟩
  · exact R0 hR
  · rw [e, fe_rrow (up_zero (thr_pos.trans o1) _), up_low o1, fe_rrow (rel_zero _ _)] at hR
    exact rel_thr (nu_pos4 ho).2.2.1 d0 _ hR
  · rw [e, fe_rrow (up_zero (thr_pos.trans o1) _), up_low (thr_pos.trans o1), fe_rrow (rel_zero _ _), rel_eq0] at f0
    rw [e, ff_rrow (up_zero (thr_pos.trans o1) _), ff_rrow (rel_zero _ _)] at f1
    refine hA'.later (pos_of hA.2.2.2).ne' q f0 ?_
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

/-! ### The blocks (U.5) -/

/-- Each entry of the list xs is ≥ 1. -/
def Pos (xs : 𝔐.N) : Prop := ∀ i, i < leng xs → nth xs i ≠ 0
theorem sig_pos : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pos (v 0) := by unfold Pos; simp only [ne_eq]; rdd [fn_leng.app1, fn_nth.app2]
theorem pos_snc (h : Pos xs) (n0 : n ≠ 0) : Pos (snc xs n) := fun i hi => by
  rw [snc] at hi ⊢
  rcases lt_app hi with q | ⟨r, q, rfl⟩
  · rw [nth_app1 q]; exact h i q
  · rw [leng_cons, leng_nil, _root_.zero_add] at q
    have : r = 0 := le_antisymm ((lt_succ_le _ _).mp (by rwa [_root_.zero_add])) _root_.zero_le
    rw [nth_app2, this, nth_zero]; exact n0
theorem tak_snc (h : s ≤ leng xs) (n : 𝔐.N) : tak (snc xs n) s = tak xs s := by rw [snc, tak_app_le h]
theorem tot_ne (h : xs ≠ 0) : tot xs = hd xs + tot (tl xs) := by rw [tot, tot_ex.choose_spec.2, if_neg h]; rfl
theorem tot_tak_le (xs s : 𝔐.N) : tot (tak xs s) ≤ tot xs := by
  refine strong2 (R := fun xs s => tot (tak xs s) ≤ tot xs) (by rdd [fn_tot.app1, fn_tak.app2]) (fun xs ih s => ?_) xs s
  by_cases h : xs = 0
  · rw [h, tak_nil]
  rcases zero_or_succ s with rfl | ⟨s, rfl⟩
  · rw [tak_zero, tot_nil]; exact _root_.zero_le
  · rw [tak_ne h, tot_cons, tot_ne h]; exact add_le_add_right (ih _ (tl_lt h) _) _
/-- The place of an earlier block determines its number. -/
theorem tot_inj (h : Pos xs) (hs : s < leng xs) (hr : r < leng xs) (e : tot (tak xs s) = tot (tak xs r)) : s = r := by
  refine strong3 (R := fun xs s r => Pos xs → s < leng xs → r < leng xs → tot (tak xs s) = tot (tak xs r) → s = r) (by rdd [sig_pos.ap1, fn_leng.app1, fn_tot.app1, fn_tak.app2]) (fun xs ih s r h hs hr e => ?_) xs s r h hs hr e
  have x0 : xs ≠ 0 := fun k => by rw [k, leng_nil] at hs; exact not_lt_zero _ hs
  have h0 : hd xs ≠ 0 := by have := h 0 (Skl.zero_lt_leng x0); rwa [Skl.nth_hd x0] at this
  have h' : Pos (tl xs) := fun i hi => by have := h (i + 1) ((Skl.succ_lt_leng x0).mpr hi); rwa [nth_ne x0] at this
  have ne (a : 𝔐.N) : hd xs + a ≠ 0 := fun k => h0 (le_antisymm (le_self_add.trans k.le) _root_.zero_le)
  rcases zero_or_succ s with rfl | ⟨s, rfl⟩ <;> rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rfl
  · rw [tak_zero, tot_nil, tak_ne x0, tot_cons] at e; exact absurd e.symm (ne _)
  · rw [tak_zero, tot_nil, tak_ne x0, tot_cons] at e; exact absurd e (ne _)
  · rw [tak_ne x0, tak_ne x0, tot_cons, tot_cons] at e
    rw [ih _ (tl_lt x0) _ _ h' ((Skl.succ_lt_leng x0).mp hs) ((Skl.succ_lt_leng x0).mp hr) (add_left_cancel e)]

/-- What is used of the rows L and of the place o. -/
def Ba (L o : 𝔐.N) : Prop := L ≠ 0 ∧ Ls L ∧ fe (nth L 0) = thr ∧ nu 4 ≤ o
def Ks (d K : 𝔐.N) : Prop := ∀ i, i < d → Fr (nth K i)

theorem kid_rows (h : i < d) (L o K xs X : 𝔐.N) :
    app (pce (dat L o d K) xs i) X = app (tup o (tot xs) L) (app (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) (nth K i))) X) := by
  rw [pce_kid h, dbl, tup, act_app, app_as]; rfl
theorem kid_first (hB : Ba L o) (n W X : 𝔐.N) (hn : n < leng L) : fe (nth (app (tup o W L) X) n) = 0 ↔ fe (nth L n) = 0 := by
  have o1 : 0 < o := (nu_lt (i := 0) (j := 4) (by decide)).trans_le hB.2.2.2
  rw [nth_app1 (by rwa [tup, leng_act]), tup, nth_act, fe_rrow (up_zero o1 _), up_low o1]
theorem kid_thr (hB : Ba L o) (W X : 𝔐.N) : fe (nth (app (tup o W L) X) 0) = thr := by
  have o1 : thr < o := thr_lt4.trans_le hB.2.2.2
  rw [nth_app1 (by rw [tup, leng_act]; exact Skl.zero_lt_leng hB.1), tup, nth_act, fe_rrow (up_zero (thr_pos.trans o1) _), up_low o1]; exact hB.2.2.1
theorem link_first (h : d ≤ i) (L o K xs X : 𝔐.N) : fe (nth (app (pce (dat L o d K) xs i) X) 0) = 0 ∧ ff (nth (app (pce (dat L o d K) xs i) X) 0) = o + tot (tak xs (mns i d)) := by
  rw [pce_link h, app_cons, nth_zero, nod]
  exact ⟨fe_row _ _ _, by simp only [ff, row, li, hd_cons, tl_cons]⟩
theorem pce_ne (hB : Ba L o) (d K xs i : 𝔐.N) : leng (pce (dat L o d K) xs i) ≠ 0 := by
  rcases lt_or_ge i d with h | h
  · rw [leng_kid h]; exact fun e => hB.1 (leng_eq_zero.mp (le_antisymm (le_self_add.trans e.le) _root_.zero_le))
  · rw [leng_link h]; exact one_ne
/-- After a block comes the end, a row that begins with 3, or a link to a place that is at most that of the block. -/
theorem fol_wr (hB : Ba L o) (hw : Skl.Scp (d + leng (snc xs n)) w) (hX : Cs X) : Fol o (tot xs) (app (wr (dat L o d K) (snc xs n) w) X) := by
  by_cases w0 : w = 0
  · rw [w0, wr_nil, app_nil]; exact hX.imp_right .inl
  rw [wr_ne0 w0, app_as]
  rcases lt_or_ge (hd w) d with h | h
  · rw [kid_rows h]; exact .inr (.inl (kid_thr hB _ _))
  · obtain ⟨a, b⟩ := link_first h L o K (snc xs n) (app (wr (dat L o d K) (snc (snc xs n) (leng (pce (dat L o d K) (snc xs n) (hd w)))) (tl w)) X)
    refine .inr (.inr ⟨a, _, ?_, b⟩)
    have q := hw 0 (Skl.zero_lt_leng w0)
    rw [Skl.nth_hd w0, RCA0.add_zero, ← mns_add h, leng_snc] at q
    rw [tak_snc ((lt_succ_le _ _).mp (lt_of_add_lt_add_left q))]
    exact tot_tak_le _ _
theorem scp_tl (hw : Skl.Scp (d + leng xs) w) (w0 : w ≠ 0) (n : 𝔐.N) : Skl.Scp (d + leng (snc xs n)) (tl w) := by rw [leng_snc, ← add_assoc]; exact hw.tl w0

theorem sig_lr2 (d d' K K' : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lr d d' K K' (v 0) (v 1) := by unfold Lr; rdd [fn_nth.app2, fn_mns.app2]
/-- The letters agree as far as both words go; the longer word leaves the shorter rest; the shorter word is followed by a kid. -/
def Agr (L d d' K K' w w' X X' : 𝔐.N) : Prop := (∀ r, r < leng w → r < leng w' → Lr d d' K K' (nth w r) (nth w' r)) ∧ (leng w ≤ leng w' → leng X' ≤ leng X) ∧
  (leng w' < leng w → leng L ≤ leng X' ∧ ∀ n, n < leng L → (fe (nth X' n) = 0 ↔ fe (nth L n) = 0))
/-- **U.5**. -/
theorem blocks (hB : Ba L o) (hK : Ks d K) (hK' : Ks d' K') : ∀ w xs w' X X', Skl.Scp (d + leng xs) w → Skl.Scp (d' + leng xs) w' → Cs X → Cs X' → Pos xs →
    app (wr (dat L o d K) xs w) X = app (wr (dat L o d' K') xs w') X' → Agr L d d' K K' w w' X X' := by
  refine strong5 (by unfold Agr fe; tdd [Skl.sig_scp.ap2, sig_cs.ap1, sig_pos.ap1, fn_app.app2, fn_wr.app3, fn_leng.app1, (sig_lr2 d d' K K').ap2, fn_nth.app2]) fun w ih xs w' X X' hw hw' hX hX' hx e => ?_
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
      have l : leng (nth K (hd w)) = leng (nth K' (hd w')) :=
        le_antisymm (not_lt.mp (kid_lt a' a hB.2.2.2 l0 f' e.symm)) (not_lt.mp (kid_lt a a' hB.2.2.2 l0 f e))
      have := rel_inj a.1 a'.1 (up_inj (wt_rel a.1 _ _) (wt_rel a'.1 _ _) (app_inj (wt_up (wt_rel a.1 _ _) _ _).1 (wt_up (wt_rel a'.1 _ _) _ _).1 (by simp only [tup, trel, leng_act, l]) e).1)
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
  obtain ⟨a, b, c⟩ := ih _ (tl_lt w0) _ _ _ _ (scp_tl hw w0 _) (scp_tl hw' w0' _) hX hX' (pos_snc hx (pce_ne hB _ _ _ _)) (app_cl e)
  unfold Agr
  rw [Skl.leng_ne w0, Skl.leng_ne w0']
  refine ⟨fun r hr hr' => ?_, fun h => b (le_of_add_le_add_right h), fun h => c (lt_of_add_lt_add_right h)⟩
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rwa [Skl.nth_hd w0, Skl.nth_hd w0']
  · rw [nth_ne w0, nth_ne w0']; exact a r (lt_of_add_lt_add_right hr) (lt_of_add_lt_add_right hr')

/-- The rows of a kid that is named are fewer than the rows of the word. -/
theorem kid_short (hB : Ba L o) : ∀ w xs r : 𝔐.N, r < leng w → nth w r < d → leng (nth K (nth w r)) < leng (wr (dat L o d K) xs w) := by
  refine strong3 (by rdd [fn_leng.app1, fn_nth.app2, fn_wr.app3, fn_dat.app4]) fun w ih xs r hr h => ?_
  have w0 : w ≠ 0 := fun k => by rw [k, leng_nil] at hr; exact not_lt_zero _ hr
  rw [wr_ne0 w0, Skl.leng_app]
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [Skl.nth_hd w0] at h ⊢
    rw [leng_kid h]; exact (lt_add_of_pos_left _ (Skl.zero_lt_leng hB.1)).trans_le le_self_add
  · rw [nth_ne w0] at h ⊢; exact (ih _ (tl_lt w0) _ r ((Skl.succ_lt_leng w0).mp hr) h).trans_le le_add_self

/-! ### No other beginning (U.6) -/

/-- m is a move. -/
def Mo (m : 𝔐.N) : Prop := Leg m ∧ m = mov (mp1 m) (mp2 m) (mpk m) (mpw m)
theorem sig_mo : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mo (v 0) := by unfold Mo mov; tdd [sig_leg.ap1, Fn.mp1, Fn.mp2, Fn.mpk, Fn.mpw]
/-- The raises in front of a source, left out. -/
theorem strip (h : Leg p) (k : 𝔐.N) : ∃ k' m, (m = 0 ∨ Mo m) ∧ RR k p = RR k' m ∧ cp k p = cp k' m := by
  have : ∃ q, q < p + k + p + 1 ∧ ∃ m, m < p + 1 ∧ ((m = 0 ∨ Mo m) ∧ RR k p = RR q m ∧ cp k p = cp q m) := by
    refine strong2 (R := fun p k => Leg p → ∃ q, q < p + k + p + 1 ∧ ∃ m, m < p + 1 ∧ ((m = 0 ∨ Mo m) ∧ RR k p = RR q m ∧ cp k p = cp q m)) (by rdd [sig_leg.ap1, sig_mo.ap1, fn_RR.app2, fn_cp.app2]) (fun p ih k h => ?_) p k h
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
noncomputable def P1 (k m : 𝔐.N) : 𝔐.N := RR k (mp1 m)
noncomputable def P2 (k m : 𝔐.N) : 𝔐.N := RR k (mp2 m)
noncomputable def Bk (k m : 𝔐.N) : 𝔐.N := blk k (P1 k m) (P2 k m) (mpk m) (mpw m)
theorem Mo.leg (h : Mo m) : Leg (mp1 m) ∧ Leg (mp2 m) ∧ (∀ i, i < leng (mpk m) → Leg (nth (mpk m) i)) ∧ Skl.Scp (leng (mpk m)) (mpw m) := by
  have := h.1; rw [h.2, leg_mov] at this; exact ⟨this.1, this.2.1, this.2.2.1.2, this.2.2.2.2⟩
theorem Mo.rows (h : Mo m) (k : 𝔐.N) : RR k m = app (P1 k m) (app (Lb k (P1 k m) (P2 k m) (slo (P1 k m))) (Bk k m)) := by
  rw [Bk, P1, P2, ← RR_blk, ← h.2]
theorem Mo.fr1 (h : Mo m) (k : 𝔐.N) : Fr (P1 k m) := fr_RR _ h.leg.1 k
theorem Mo.fr2 (h : Mo m) (k : 𝔐.N) : Fr (P2 k m) := fr_RR _ h.leg.2.1 k
theorem Mo.ks (h : Mo m) (k : 𝔐.N) : Ks (leng (mpk m)) (Rl k (mpk m)) := fun i hi => by rw [nth_Rl _ _ _ hi]; exact fr_RR _ (h.leg.2.2.1 i hi) k
theorem Mo.ba (h : Mo m) (k : 𝔐.N) : Ba (Lb k (P1 k m) (P2 k m) (slo (frs k (P1 k m) (P2 k m)))) (slo (frs k (P1 k m) (P2 k m))) :=
  ⟨Lb_ne0 _ _ _ _, (gd_Lb (h.fr1 k).1 (h.fr2 k).1 (slo_ge _) k).1, Lb_first _ _ _ _, slo_ge _⟩
theorem Mo.cs (h : Mo m) (k : 𝔐.N) (hX : Cs X) : Cs (app (Bk k m) X) := by
  by_cases w0 : mpw m = 0
  · rw [Bk, blk, w0, wr_nil, app_nil]; exact hX
  · have q := h.leg.2.2.2 0 (Skl.zero_lt_leng w0)
    rw [Skl.nth_hd w0, RCA0.add_zero] at q
    rw [Bk, blk, wr_ne0 w0, app_as, kid_rows q]; exact .inr (kid_thr (h.ba k) _ _)
theorem pos_nil : Pos (0 : 𝔐.N) := fun _ h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)

/-- Two moves on one tape, with equal first pieces: the levels, the second pieces are equal, and the blocks agree. -/
theorem move_eq (hm : Mo m) (hn : Mo n) (hX : Cs X) (hY : Cs Y) (h : app (RR k m) X = app (RR l n) Y) (e : leng (P1 k m) = leng (P1 l n)) :
    k = l ∧ P1 k m = P1 l n ∧ P2 k m = P2 l n ∧ Agr (Lb k (P1 k m) (P2 k m) (slo (frs k (P1 k m) (P2 k m)))) (leng (mpk m)) (leng (mpk n)) (Rl k (mpk m)) (Rl l (mpk n)) (mpw m) (mpw n) X Y := by
  rw [hm.rows, hn.rows, app_as, app_as, app_as, app_as] at h
  obtain ⟨a, b⟩ := app_inj (hm.fr1 k).1.1 (hn.fr1 l).1.1 e h
  rw [← a] at b
  obtain ⟨c, c', c''⟩ := piece_eq (hm.fr1 k) (hm.fr2 k) (hn.fr2 l) (slo_ge _) (hm.cs k hX) (hn.cs l hY) b
  refine ⟨c, a, c', ?_⟩
  have s1 : Skl.Scp (leng (mpk m) + leng (0 : 𝔐.N)) (mpw m) := by rw [leng_nil, RCA0.add_zero]; exact hm.leg.2.2.2
  have s2 : Skl.Scp (leng (mpk n) + leng (0 : 𝔐.N)) (mpw n) := by rw [leng_nil, RCA0.add_zero]; exact hn.leg.2.2.2
  refine blocks (hm.ba k) (hm.ks k) (hn.ks l) _ 0 _ _ _ s1 s2 hX hY pos_nil ?_
  rw [Bk, Bk, blk, blk, ← a, ← c', ← c] at c''
  rw [← c]; exact c''

/-- P = R_l(p) is followed by L_{l,P,Q}, Q = R_l(q), on the tape R_c(m) ++ Y. -/
def Beg (l p q X c m Y : 𝔐.N) : Prop := Leg p ∧ Leg q ∧ Mo m ∧ Cs Y ∧ app (RR l p) (app (Lb l (RR l p) (RR l q) (slo (RR l p))) X) = app (RR c m) Y
theorem no_other_n : ∀ n z : 𝔐.N, Beg (fst z) (fst (snd z)) (fst (snd (snd z))) (fst (snd (snd (snd z)))) (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z)))))) (snd (snd (snd (snd (snd (snd z)))))) →
    leng (RR (fst z) (fst (snd z))) = n → leng (P1 (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z))))))) < n → n < leng (RR (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z)))))) ) → False := by
  refine strong2 (by unfold Beg P1; rdd [sig_leg.ap1, sig_mo.ap1, sig_cs.ap1, fn_app.app2, fn_RR.app2, fn_Lb.app4, fn_slo.app1, fn_leng.app1, Fn.mp1]) fun n ih z => ?_
  have IH (n' : 𝔐.N) (h' : n' < n) (l p q X c m Y : 𝔐.N) (h : Beg l p q X c m Y) (h1 : leng (RR l p) = n') (h2 : leng (P1 c m) < n') (h3 : n' < leng (RR c m)) : False := by
    have := ih n' h' (pair l (pair p (pair q (pair X (pair c (pair m Y))))))
    simp only [fst_pair, snd_pair] at this
    exact this h h1 h2 h3
  generalize fst z = l; generalize fst (snd z) = p; generalize fst (snd (snd z)) = q; generalize fst (snd (snd (snd z))) = X; generalize fst (snd (snd (snd (snd z)))) = c
  generalize fst (snd (snd (snd (snd (snd z))))) = m; generalize snd (snd (snd (snd (snd (snd z))))) = Y
  rintro ⟨hp, hq, hm, hY, E⟩ h1 h2 h3
  obtain ⟨k, u, hu, e, -⟩ := strip hp l
  have fP := fr_RR p hp l
  have fQ := fr_RR q hq l
  rcases hu with rfl | hu
  · rw [e, RR_seed, leng_fac] at h1
    exact ((hm.fr1 c).2.2.2.trans_lt h2).ne h1
  have hY1 : Cs (app (Lb l (RR l p) (RR l q) (slo (RR l p))) X) := cs_Lb _ _ _ _ _
  generalize hY' : app (Lb l (RR l p) (RR l q) (slo (RR l p))) X = Y1 at E hY1
  have E' : app (RR k u) Y1 = app (RR c m) Y := by rw [← e]; exact E
  have beg {k u Y c m Z : 𝔐.N} (hu : Mo u) (hm : Mo m) (hZ : Cs Z) (E : app (RR k u) Y = app (RR c m) Z) : Beg k (mp1 u) (mp2 u) (app (Bk k u) Y) c m Z :=
    ⟨hu.leg.1, hu.leg.2.1, hm, hZ, by rw [← E, hu.rows, app_as, app_as]; rfl⟩
  have lu : leng (P1 k u) < n := by
    rw [← h1, e, hu.rows, Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  rcases lt_trichotomy (leng (P1 c m)) (leng (P1 k u)) with g | g | g
  · exact IH _ lu _ _ _ _ _ _ _ (beg hu hm hY E') rfl g (lu.trans h3)
  · obtain ⟨a, b, d, A1, A2, A3⟩ := move_eq hm hu hY hY1 E'.symm g
    have len := leng_app_eq E
    rw [h1] at len
    rcases le_or_gt (leng (mpw m)) (leng (mpw u)) with r | r
    · have := A2 r
      exact absurd len ((add_lt_add_left h3 _).trans_le (add_le_add_right this _)).ne
    · obtain ⟨B1, B2⟩ := A3 r
      -- both pieces are at the row after P
      have fA := hm.fr1 c
      have hh {t : 𝔐.N} (h1 : t < leng (Lb l (RR l p) (RR l q) (slo (RR l p)))) (h2 : t < leng (Lb c (P1 c m) (P2 c m) (slo (frs c (P1 c m) (P2 c m))))) :
          fe (nth (Lb l (RR l p) (RR l q) (slo (RR l p))) t) = 0 ↔ fe (nth (Lb c (P1 c m) (P2 c m) (slo (frs c (P1 c m) (P2 c m)))) t) = 0 := by
        have := B2 t h2; rwa [← hY', nth_app1 h1] at this
      rcases lt_trichotomy l c with v | v | v
      · exact lev fP _ _ _ _ _ v (hh (big fP le_rfl) (big fA (tbl_mono v.le)))
      · subst v
        refine bas (hm.fr2 l) _ _ _ (h1.symm ▸ h2) ?_ (hh ?_ ?_).symm
        · rw [e, hu.rows, ← b, ← RCA0.add_zero (leng (P1 l m)), nth_app2, Skl.nth_hd (app_ne0 (Lb_ne0 _ _ _ _) _), hd_app (Lb_ne0 _ _ _ _), ← Skl.nth_hd (Lb_ne0 _ _ _ _), Lb_first]
        · rw [leng_Lb]; exact add_lt_add_right (add_lt_add_right ((h1.symm ▸ h2 : leng (P1 l m) < leng (RR l p)).trans_le le_self_add) _) _
        · rw [leng_Lb]; exact add_lt_add_right (add_lt_add_right (lt_add_of_pos_right _ (pos_of (hm.fr2 l).2.2.2)) _) _
      · exact lev fA _ _ _ _ _ v (hh (big fP (tbl_mono v.le)) (big fA le_rfl)).symm
  · exact IH _ h2 _ _ _ _ _ _ _ (beg hm hu hY1 E'.symm) rfl g (by rw [← e, h1]; exact h2)
/-- **U.6**: a section R_c(m) of a tape has no other beginning between its base and its end. -/
theorem no_other (h : Beg l p q X c m Y) : ¬ (leng (P1 c m) < leng (RR l p) ∧ leng (RR l p) < leng (RR c m)) := fun ⟨a, b⟩ => by
  have := no_other_n (leng (RR l p)) (pair l (pair p (pair q (pair X (pair c (pair m Y))))))
  simp only [fst_pair, snd_pair] at this
  exact this h trivial a b

/-! ### Theorem U -/

/-- The bases of two moves with the same rows have the same length. -/
theorem base_eq (hm : Mo m) (hn : Mo n) (h : RR k m = RR l n) : leng (P1 k m) = leng (P1 l n) := by
  have key {k l m n : 𝔐.N} (hm : Mo m) (hn : Mo n) (h : RR k m = RR l n) : ¬ leng (P1 l n) < leng (P1 k m) := fun a => by
    refine no_other (l := k) (p := mp1 m) (q := mp2 m) (X := app (Bk k m) 0) (c := l) (m := n) (Y := 0) ⟨hm.leg.1, hm.leg.2.1, hn, .inl rfl, ?_⟩ ⟨a, ?_⟩
    · rw [← h, hm.rows, app_as, app_as]; rfl
    · rw [← h, hm.rows, Skl.leng_app]
      exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  exact le_antisymm (not_lt.mp (key hm hn h)) (not_lt.mp (key hn hm h.symm))

/-- **Theorem U.** Legal sources with the same rows have the same value: R_k(p) = R_l(q) gives p⟨k⟩ = q⟨l⟩, also for different levels k, l. -/
theorem unique_reading (hp : Leg p) (hq : Leg q) (h : RR k p = RR l q) : cp k p = cp l q := by
  refine strong5 (R := fun n p q k l => Leg p → Leg q → RR k p = RR l q → leng (RR k p) = n → cp k p = cp l q) (by rdd [sig_leg.ap1, fn_RR.app2, fn_leng.app1, fn_cp.app2]) (fun n ih p q k l hp hq h e => ?_) _ p q k l hp hq h rfl
  obtain ⟨k', u, hu, e1, e2⟩ := strip hp k
  obtain ⟨l', v, hv, f1, f2⟩ := strip hq l
  rw [e2, f2]
  rw [e1] at e; rw [e1, f1] at h
  have long {k m : 𝔐.N} (hm : Mo m) : RR k m ≠ fac := fun k => by
    have := congrArg leng k
    rw [hm.rows, Skl.leng_app, Skl.leng_app, leng_fac] at this
    exact ((hm.fr1 _).2.2.2.trans_lt (lt_add_of_pos_right _ ((Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add))).ne this.symm
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · rw [cp_seed, cp_seed]
  · rw [RR_seed] at h; exact absurd h.symm (long hv)
  · rw [RR_seed] at h; exact absurd h (long hu)
  obtain ⟨a, b, d, A1, -, A3⟩ := move_eq hu hv (.inl rfl) (.inl rfl) (congrArg (app · 0) h) (base_eq hu hv h)
  obtain ⟨-, -, -, -, -, B3⟩ := move_eq hv hu (.inl rfl) (.inl rfl) (congrArg (app · 0) h.symm) (base_eq hu hv h).symm
  subst a
  have L0 {k P Q j : 𝔐.N} : ¬ leng (Lb k P Q j) ≤ leng (0 : 𝔐.N) := by rw [leng_nil]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).not_ge
  have lw : leng (mpw u) = leng (mpw v) := le_antisymm (not_lt.mp fun r => L0 (A3 r).1) (not_lt.mp fun r => L0 (B3 r).1)
  have s1 : leng (P1 k' u) < n := by
    rw [← e, hu.rows, Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  have s2 : leng (P2 k' u) < n := by
    rw [← e, hu.rows, Skl.leng_app, Skl.leng_app, leng_Lb]
    exact lt_add_of_pos_of_le (pos_of (hu.fr1 _).2.2.2) (le_trans (le_add_self.trans le_add_self) (le_add_self.trans le_self_add))
  have s3 : ∀ r, r < leng (mpw u) → nth (mpw u) r < leng (mpk u) → leng (RR k' (nth (mpk u) (nth (mpw u) r))) < n := fun r hr c => by
    have := kid_short (hu.ba k') (K := Rl k' (mpk u)) (mpw u) 0 r hr c
    rw [nth_Rl _ _ _ c] at this
    rw [← e, hu.rows, Skl.leng_app, Skl.leng_app]
    exact lt_of_lt_of_le (by rw [Bk, blk]; exact this) (le_add_self.trans le_add_self : leng (Bk k' u) ≤ _)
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

end LogicUnity.CrossRepo.WeakBase.Urd
