import LogicUnity.CrossRepo.RoadWeakBaseKpiThin
import LogicUnity.CrossRepo.RoadWeakBaseRcoCov
import LogicUnity.CrossRepo.RoadWeakBaseFnfAri

/-!
# WEAK BASE: ACA₀ derives that covering implies its finite form

* **`sb_RR`**: in the rows of a legal source every row is short (at most 6 entries, second component at most 3), and the entries of row number n are at most n + 5. This needs RCA₀ only and does not depend on the level k.
* **`rcg_cap`**: with Σ⁰₁ comprehension the codes of the recognized tapes with at most N rows are bounded in the model.
* **`konig`**: finite sequences of all lengths n with a hereditary condition, where the member number i is bounded for each i, give an infinite sequence.
* **`ffm_of_cov`**: in every model of ACA₀ covering gives the finite form, for any bound B(i) on the number of rows of the member number i. The sentences are in `RoadWeakBaseKpiFfm`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Kpi
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open LogicUnity.CrossRepo.WeakBase RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section rows
variable {t t' b c d j k o r x n W A L P Q V Z : 𝔐.N}

/-- A row with at most 6 entries, all ≤ b, and second component ≤ 3. -/
def Rb (b r : 𝔐.N) : Prop := Wr r ∧ tl r ≤ nu 3 ∧ leng (hd r) ≤ nu 6 ∧ ∀ i, i < leng (hd r) → nth (hd r) i ≤ b
/-- The row number n of Z has entries ≤ t + n. -/
def Sb (t Z : 𝔐.N) : Prop := Ls Z ∧ ∀ n, n < leng Z → Rb (t + n) (nth Z n)
theorem sig_rb : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rb (v 0) (v 1) := by unfold Rb; tdd [sig_wr.ap1, fn_leng.app1, fn_nth.app2]
theorem sig_sb : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Sb (v 0) (v 1) := by unfold Sb; rdd [sig_ls.ap1, sig_rb.ap2, fn_leng.app1, fn_nth.app2]

theorem Rb.mono (h : Rb b r) (l : b ≤ c) : Rb c r := ⟨h.1, h.2.1, h.2.2.1, fun i hi => (h.2.2.2 i hi).trans l⟩
theorem Sb.mono (h : Sb t Z) (l : t ≤ t') : Sb t' Z := ⟨h.1, fun n hn => (h.2 n hn).mono (add_le_add_left l n)⟩
theorem Sb.nil : Sb t (0 : 𝔐.N) := ⟨ls_nil, fun _ h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩
theorem Sb.app (h : Sb t A) (k : Sb (t + leng A) Z) : Sb t (app A Z) := ⟨ls_app h.1 k.1, fun n l => by
  rcases lt_app l with q | ⟨r, q, rfl⟩
  · rw [nth_app1 q]; exact h.2 n q
  · rw [nth_app2, ← add_assoc]; exact k.2 r q⟩
theorem Sb.cons (h : Rb t r) (k : Sb (t + 1) Z) : Sb t (cons r Z) := ⟨ls_cons.mpr k.1, fun n l => by
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [nth_zero, _root_.add_zero]; exact h
  · rw [nth_succ, add_comm n 1, ← add_assoc]; rw [leng_cons] at l; exact k.2 n (lt_of_add_lt_add_right l)⟩

theorem leng_li : ∀ l : List 𝔐.N, leng (li l) = nu l.length
  | [] => leng_nil
  | a :: l => by rw [li, leng_cons, leng_li l]; rfl
theorem nth_li : ∀ (l : List 𝔐.N) (i : 𝔐.N), i < leng (li l) → nth (li l) i ∈ l
  | [], i, h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)
  | a :: l, i, h => by
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [li, nth_zero]; exact List.mem_cons_self
    · rw [li, leng_cons] at h; rw [li, nth_succ]; exact List.mem_cons_of_mem _ (nth_li l i (lt_of_add_lt_add_right h))
theorem rb_row (l : List 𝔐.N) {m : 𝔐.N} (hl : l.length ≤ 6) (hm : m ≤ nu 3) (h : ∀ x ∈ l, x ≤ b) : Rb b (row l m) := by
  refine ⟨wr_row _ _, ?_, ?_, fun i hi => ?_⟩
  · rw [row, tl_cons]; exact hm
  · rw [row, hd_cons, leng_li]; exact nu_mono hl
  · rw [row, hd_cons] at hi ⊢; exact h _ (nth_li l i hi)

theorem ract_len (p w : 𝔐.N) : leng (ract p w) = leng w := by
  refine strong1 (R := fun w => leng (ract p w) = leng w) (by rdd [fn_leng.app1, fn_ract.app2]) (fun w ih => ?_) w
  by_cases h : w = 0
  · rw [h, ract_nil]
  · rw [ract_w p h, leng_cons, ih _ (tl_lt h), leng_ne h]
theorem ract_nth (p w i : 𝔐.N) (h : i < leng w) : nth (ract p w) i = eact p (nth w i) := by
  refine strong2 (R := fun w i => i < leng w → nth (ract p w) i = eact p (nth w i)) (by rdd [fn_leng.app1, fn_ract.app2, fn_nth.app2, fn_eact.app2]) (fun w ih i h => ?_) w i h
  by_cases w0 : w = 0
  · rw [w0, leng_nil] at h; exact absurd h (not_lt_zero _)
  rw [ract_w p w0]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [nth_zero, Skl.nth_hd w0]
  · rw [nth_succ, nth_ne w0]; rw [leng_ne w0] at h; exact ih _ (tl_lt w0) _ (lt_of_add_lt_add_right h)
theorem Sb.act (h : Sb t V) {p : 𝔐.N} (e : ∀ n x, x ≤ t + n → eact p x ≤ t' + n) : Sb t' (act p V) := by
  refine ⟨ls_act h.1 p, fun n l => ?_⟩
  rw [leng_act] at l
  obtain ⟨w, h1, h2, h3⟩ := h.2 n l
  rw [nth_act]
  refine ⟨wr_rrow w p, ?_, ?_, fun i hi => ?_⟩
  · rw [w.1, rrow_cons, tl_cons]; exact h1
  · rw [hd_rrow, ract_len]; exact h2
  · rw [hd_rrow, ract_len] at hi; rw [hd_rrow, ract_nth _ _ _ hi]; exact e n _ (h3 i hi)
theorem Sb.up (h : Sb t V) (o W : 𝔐.N) : Sb (t + W) (tup o W V) := by
  rw [tup]
  refine h.act fun n x l => ?_
  rw [eact_up, add_right_comm]
  split_ifs
  · exact l.trans le_self_add
  · exact add_le_add_left l W
theorem Sb.rel (h : Sb t V) (ht : thr ≤ t) (c d : 𝔐.N) : Sb (t + d) (trel c d V) := by
  rw [trel]
  refine h.act fun n x l => ?_
  rw [eact_rel, add_right_comm]
  split_ifs
  · exact l.trans le_self_add
  · exact add_le_add (ht.trans le_self_add) (min_le_right _ _)
  · exact add_le_add_left l d

/-- For sums of standard numbers and letters. -/
macro "nus" : tactic => `(tactic| (simp only [nu, _root_.zero_add, _root_.add_zero, ← add_assoc]))

theorem le_nu (i : ℕ) (x : 𝔐.N) : (nu i : 𝔐.N) ≤ x + nu i := le_add_self

theorem rb_nod (h : j ≤ k + 1) (h2 : nu 2 ≤ k + 1) : Rb (k + 1) (nod j k) := by
  rw [nod]
  refine rb_row _ (by simp) le_rfl fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [_root_.zero_le, le_add_self, h2, h, le_self_add, le_rfl]

/-- The block Bl at the place k. -/
theorem sb_Bl (hP : Sb (nu 5) P) (hj : j ≤ k) (hk : nu 4 ≤ k) : Sb (k + 1) (Bl P j k) := by
  have up (i : ℕ) : k ≤ k + nu i := le_self_add
  have low {i : ℕ} (l : i ≤ 4) (x : 𝔐.N) : nu i ≤ k + x := (nu_mono l).trans (hk.trans le_self_add)
  have e (i m : ℕ) (l : i ≤ m) : k + nu i ≤ k + nu m := add_le_add_right (nu_mono l) k
  have a1 : k + 1 = k + nu 1 := by nus
  have s (m : ℕ) : k + nu m + 1 = k + nu (m + 1) := by rw [add_assoc]; rfl
  rw [Bl]
  refine Sb.app ?_ ?_
  · simp only [li]
    rw [a1]
    refine .cons (rb_row _ (by simp) (nu_mono (by decide)) ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      exacts [low (by decide) _, low (by decide) _, hj.trans le_self_add, le_self_add, le_rfl]
    rw [s]
    refine .cons ?_ ?_
    · rw [← s]; exact rb_nod (hj.trans (le_self_add.trans le_self_add)) (by rw [s]; exact low (by decide) _)
    rw [s]
    refine .cons (rb_row _ (by simp) le_rfl ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [low (by decide) _, low (by decide) _, hj.trans le_self_add, le_self_add, e _ _ (by decide), le_rfl]
    rw [s]
    refine .cons ?_ .nil
    rw [← s]; exact rb_nod (hj.trans (le_self_add.trans le_self_add)) (by rw [s]; exact low (by decide) _)
  · rw [leng_li4, show k + 1 + nu 4 = nu 5 + k by rw [show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl]; ac_rfl]
    exact hP.rel (by rw [thr_nu]; exact nu_mono (by decide)) _ _

theorem sb_nil5 : Sb (nu 5) (0 : 𝔐.N) := .nil
theorem sb_Tb (hj : nu 5 ≤ j) (k : 𝔐.N) : Sb (j + 1) (Tb k j) := by
  refine strong1 (R := fun k => Sb (j + 1) (Tb k j)) (by rdd [sig_sb.ap2, fn_Tb.app2]) (fun k ih => ?_) k
  have h4 : nu 4 ≤ j := (nu_mono (by decide)).trans hj
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, T0]
    have : Sb (nu 6) (li [row [nu 3, nu 4, nu 5, nu 6] 1, nod (nu 5) (nu 6)] : 𝔐.N) := by
      simp only [li]
      refine .cons (rb_row _ (by simp) (by rw [show (1 : 𝔐.N) = nu 1 by nus]; exact nu_mono (by decide)) ?_) (.cons (rb_nod ((nu_mono (by decide)).trans le_self_add) ((nu_mono (by decide)).trans le_self_add)) .nil)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) <;> exact nu_mono (by decide)
    have e : j + 1 = nu 6 + mns j (nu 5) := by
      conv_lhs => rw [← mns_add hj]
      rw [show (nu 6 : 𝔐.N) = nu 5 + 1 from rfl]; ac_rfl
    rw [e]; exact this.up _ _
  · rw [Tb_succ, Tn]
    refine (ih _ (lt_succ_self _)).app ?_
    generalize leng (Tb k j) = a
    have h' : nu 4 ≤ j + a := h4.trans le_self_add
    have s (m : ℕ) : j + a + nu m + 1 = j + a + nu (m + 1) := by rw [add_assoc]; rfl
    have low {i : ℕ} (l : i ≤ 4) (x : 𝔐.N) : nu i ≤ j + a + x := (nu_mono l).trans (h'.trans le_self_add)
    rw [show j + 1 + a = j + a + 1 by ac_rfl]
    refine (sb_Bl sb_nil5 le_self_add h').app ?_
    rw [leng_Bl, leng_nil, _root_.add_zero, show j + a + 1 + nu 4 = j + a + nu 5 by rw [show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl]; ac_rfl]
    simp only [li]
    refine .cons (rb_row _ (by simp) le_rfl ?_) (.cons ?_ .nil)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [low (by decide) _, low (by decide) _, le_self_add.trans le_self_add, add_le_add_right (nu_mono (by decide)) _, add_le_add_right (nu_mono (by decide)) _, le_rfl]
    · exact rb_nod (le_self_add.trans (le_self_add.trans le_self_add)) (by rw [s]; exact low (by decide) _)

/-- V behind A, where A begins at the place o. -/
theorem sb_dbl (hA : Sb (o + 1) A) (hV : Sb (nu 5) V) (ho : nu 4 ≤ o) : Sb (o + 1) (dbl V A o) := by
  rw [dbl]
  refine hA.app ?_
  have := hV.rel (by rw [thr_nu]; exact nu_mono (by decide)) (mns o (nu 3)) (mns o (nu 4) + leng A)
  have e : o + 1 + leng A = nu 5 + (mns o (nu 4) + leng A) := by
    conv_lhs => rw [← mns_add ho]
    rw [show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl]; ac_rfl
  rw [e]; exact this
theorem sb_Lb (hP : Sb (nu 5) P) (hQ : Sb (nu 5) Q) (hj : nu 5 ≤ j) (k : 𝔐.N) : Sb (j + 1) (Lb k P Q j) := by
  have h4 : nu 4 ≤ j := (nu_mono (by decide)).trans hj
  rw [Lb]
  refine (sb_Tb hj k).app ?_
  rw [show j + 1 + leng (Tb k j) = j + leng (Tb k j) + 1 by ac_rfl]
  exact sb_dbl (sb_Bl hP le_self_add (h4.trans le_self_add)) hQ (h4.trans le_self_add)

theorem tot_ne {l : 𝔐.N} (l0 : l ≠ 0) : tot l = hd l + tot (tl l) := by
  conv_lhs => rw [tot, tot_ex.choose_spec.2, if_neg l0]
  rfl
theorem tot_tak (l i : 𝔐.N) : tot (tak l i) ≤ tot l := by
  refine strong2 (R := fun l i => tot (tak l i) ≤ tot l) (by rdd [fn_tot.app1, fn_tak.app2]) (fun l ih i => ?_) l i
  by_cases l0 : l = 0
  · rw [l0, tak_nil]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [tak_zero, tot_nil]; exact _root_.zero_le
  · rw [tak_ne l0, tot_cons]
    have : tot l = hd l + tot (tl l) := tot_ne l0
    rw [this]; exact add_le_add_right (ih _ (tl_lt l0) i) _
theorem tot_snc (l a : 𝔐.N) : tot (snc l a) = tot l + a := by
  refine strong1 (R := fun l => tot (snc l a) = tot l + a) (by rdd [fn_tot.app1, fn_snc.app2]) (fun l ih => ?_) l
  rw [snc]
  by_cases l0 : l = 0
  · rw [l0, app_nil, tot_cons]; simp
  · have : tot l = hd l + tot (tl l) := tot_ne l0
    have k := ih _ (tl_lt l0)
    rw [snc] at k
    rw [app_cs l0, tot_cons, k, this, add_assoc]

theorem sb_wr {K : 𝔐.N} (hL : Sb (o + 1) L) (ho : nu 4 ≤ o) (hK : ∀ i, i < d → Sb (nu 5) (nth K i)) (w xs : 𝔐.N) : Sb (o + 1 + tot xs) (wr (dat L o d K) xs w) := by
  refine strong2 (R := fun w xs => Sb (o + 1 + tot xs) (wr (dat L o d K) xs w)) (by rdd [sig_sb.ap2, fn_wr.app3, fn_tot.app1]) (fun w ih xs => ?_) w xs
  by_cases w0 : w = 0
  · rw [w0, wr_nil]; exact .nil
  rw [wr_ne0 w0]
  refine Sb.app ?_ ?_
  · rcases lt_or_ge (hd w) d with h | h
    · rw [pce_kid h]; exact (sb_dbl hL (hK _ h) ho).up _ _
    · rw [pce_link h, show o + 1 + tot xs = o + tot xs + 1 by ac_rfl]
      exact .cons (rb_nod ((add_le_add_right (tot_tak _ _) o).trans le_self_add) ((nu_mono (by decide)).trans (ho.trans (le_self_add.trans le_self_add)))) .nil
  · have := ih _ (tl_lt w0) (snc xs (leng (pce (dat L o d K) xs (hd w))))
    rwa [tot_snc, ← add_assoc] at this

theorem sb_fac : Sb (nu 5) (fac : 𝔐.N) := by
  have s (m : ℕ) : (nu m + 1 : 𝔐.N) = nu (m + 1) := rfl
  have o1 : (1 : 𝔐.N) = nu 1 := by nus
  simp only [fac, li]
  refine .cons (rb_row _ (by simp) (nu_mono (by decide)) ?_) (.cons (rb_row _ (by simp) (by rw [o1]; exact nu_mono (by decide)) ?_) (.cons (rb_row _ (by simp) (nu_mono (by decide)) ?_)
    (.cons (rb_row _ (by simp) (by rw [o1]; exact nu_mono (by decide)) ?_) (.cons (rb_row _ (by simp) (nu_mono (by decide)) ?_) .nil))))
  all_goals
    simp only [List.forall_mem_cons, s, ← nu_zero]
    repeat' apply And.intro
    all_goals first | exact nu_mono (by decide) | (rw [o1]; exact nu_mono (by decide)) | exact fun _ h => absurd h List.not_mem_nil

/-- **The entries of row number n of R_k(p) are at most n + 5**, for each level k. -/
theorem sb_RR (p : 𝔐.N) (h : Leg p) (k : 𝔐.N) : Sb (nu 5) (RR k p) := by
  refine strong2 (R := fun p k => Leg p → Sb (nu 5) (RR k p)) (by rdd [sig_leg.ap1, sig_sb.ap2, fn_RR.app2]) (fun p ih k h => ?_) p k h
  rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, -⟩
  · rw [RR_seed]; exact sb_fac
  · have : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    rw [e, RR_rai]; exact ih _ (tl_lt this) _ l
  · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    obtain ⟨a, b, c, -⟩ := mp_lt p0
    have h1 := ih _ a k l1
    have h2 := ih _ b k l2
    have g : nu 5 ≤ slo (RR k (mp1 p)) := by rw [slo]; exact (fr_RR _ l1 k).2.2.2.trans le_self_add
    have z (U : 𝔐.N) : nu 5 + leng U = slo U + 1 := by rw [slo, show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl]; ac_rfl
    have hF : Sb (nu 5) (frs k (RR k (mp1 p)) (RR k (mp2 p))) := by rw [frs]; exact h1.app (by rw [z]; exact sb_Lb h1 h2 g k)
    have g' : nu 5 ≤ slo (frs k (RR k (mp1 p)) (RR k (mp2 p))) := by
      refine g.trans ?_
      rw [slo, slo, frs, Skl.leng_app]; exact add_le_add_left le_self_add _
    rw [e, RR_mov, mvR]
    refine hF.app ?_
    have := sb_wr (d := leng (mpk p)) (K := Rl k (mpk p)) (sb_Lb h1 h2 g' k) ((nu_mono (by decide)).trans g') (fun i hi => ?_) (mpw p) 0
    · rwa [tot_nil, _root_.add_zero, ← z] at this
    · rw [nth_Rl _ _ _ hi]; exact ih _ ((nth_le _ i).trans_lt c) k (l3 i hi)
end rows

/-! ### The codes of the recognized tapes with at most N rows are bounded -/

/-- Lists with at most m entries, all ≤ c, have bounded codes. The induction is over a formula with set parameters. -/
theorem list_cap (A : SigmaCA 𝔐) (c m : 𝔐.N) : ∃ b, ∀ Z, Ls Z → leng Z ≤ m → (∀ n, n < leng Z → nth Z n ≤ c) → Z ≤ b := by
  let G (m b Z : 𝔐.N) : Prop := Ls Z → leng Z ≤ m → (∀ n, n < leng Z → nth Z n ≤ c) → Z ≤ b
  have hG : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2) := by simp only [G]; rdd [sig_ls.ap1, fn_leng.app1, fn_nth.app2]
  let H (m b : 𝔐.N) : Prop := ∀ Z, G m b Z
  have hH : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => H (v 0) (v 1) := all_sig0 A (R := fun v Z => G (v 0) (v 1) Z) (by rdd [hG.ap3])
  refine strong1 (R := fun m => ∃ b, H m b) (ex_sig0 A (R := fun v b => H (v 0) b) (by rdd [hH.ap2])) (fun m ih => ?_) m
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact ⟨0, fun Z _ l _ => (leng_eq_zero.mp (le_antisymm l _root_.zero_le)).le⟩
  · obtain ⟨b, hb⟩ := ih m (lt_succ_self m)
    refine ⟨cons c b, fun Z h l k => ?_⟩
    by_cases Z0 : Z = 0
    · rw [Z0]; exact _root_.zero_le
    have e := leng_ne Z0
    rw [(ls_ne h Z0).1]
    refine cons_mono ?_ (hb _ (ls_ne h Z0).2 (le_of_add_le_add_right (e ▸ l)) fun n hn => ?_)
    · rw [← Skl.nth_hd Z0]; exact k 0 (by rw [e]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _))
    · rw [← nth_ne Z0]; exact k _ (by rw [e]; exact add_lt_add_left hn 1)

/-- **What bounds the codes**: a recognized tape is the stem and the rows of a legal source, so its rows are short and the entries are at most the number of the row + 5. -/
theorem rcg_cap (A : SigmaCA 𝔐) (N : 𝔐.N) : ∃ b, ∀ U, Ls U → Rcg U → leng U ≤ N → U ≤ b := by
  obtain ⟨b₁, h₁⟩ := list_cap A (nu 5 + N) (nu 6)
  obtain ⟨b, hb⟩ := list_cap A (cons b₁ (nu 3)) N
  obtain ⟨s, hs⟩ : ∃ s : 𝔐.N, ∀ Z : 𝔐.N, Z ≤ b → app stm Z ≤ s := by
    refine ⟨app stm b, fun Z h => ?_⟩
    have c (x : 𝔐.N) {y y' : 𝔐.N} (h : y ≤ y') : cons x y ≤ cons x y' := cons_mono le_rfl h
    simp only [stm, li, app_cons, app_nil]
    exact c _ (c _ (c _ h))
  refine ⟨s, fun U l h k => ?_⟩
  have e := (Rco.rcg_rows l h).1
  have B := sb_RR (srcT U) (srcT_leg U) 0
  have q : leng (RR 0 (srcT U)) ≤ N := by
    refine le_trans ?_ k
    conv_rhs => rw [← e, Skl.leng_app]
    exact le_add_self
  rw [← e]
  refine hs _ (hb _ B.1 q fun n hn => ?_)
  obtain ⟨w, h1, h2, h3⟩ := B.2 n hn
  rw [w.1]
  exact cons_mono (h₁ _ w.2 h2 fun i hi => (h3 i hi).trans (add_le_add_right (hn.le.trans q) _)) h1

/-! ### An infinite sequence from finite ones -/

/-- **König's argument with arithmetical comprehension.** P i U: U is allowed at the place i; the allowed U are bounded for each i. If for each n there is a sequence with n members that has no pair i < j with C, then there is an infinite one. -/
theorem konig (A : SigmaCA 𝔐) {P C : 𝔐.N → 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) (hC : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) (cap : ∀ i, ∃ b, ∀ U, P i U → U ≤ b)
    (H : ∀ n, ∃ s, (∀ i, i < n → P i (ent s i)) ∧ ∀ i j, i < j → j < n → ¬ C (ent s i) (ent s j)) : ∃ F, ∃ f : IsFun F, (∀ i, P i (f.val i)) ∧ ∀ i j, i < j → ¬ C (f.val i) (f.val j) := by
  let Q (m t : 𝔐.N) : Prop := (∀ i, i < m → P i (ent t i)) ∧ ∀ j, j < m → ∀ i, i < j → ¬ C (ent t i) (ent t j)
  have hQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := by simp only [Q]; rdd [hP.ap2, hC.ap2]
  have Qm {m m' t : 𝔐.N} (h : Q m' t) (l : m ≤ m') : Q m t := ⟨fun i k => h.1 i (k.trans_le l), fun j k => h.2 j (k.trans_le l)⟩
  let K (n s m t : 𝔐.N) : Prop := Q m t ∧ ∀ i, i < n → ent t i = ent s i
  have hK : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => K (v 0) (v 1) (v 2) (v 3) := by simp only [K]; rdd [hQ.ap2]
  let K' (n s m : 𝔐.N) : Prop := ∃ t, K n s m t
  have hK' : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => K' (v 0) (v 1) (v 2) :=
    ex_sig0 A (R := fun v t => K (v 0) (v 1) (v 2) t) (by simp only [K]; rdd [hQ.ap2])
  -- s has continuations of all lengths
  let Lg (n s : 𝔐.N) : Prop := ∀ m, K' n s m
  have hL : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lg (v 0) (v 1) := all_sig0 A (R := fun v m => K' (v 0) (v 1) m) (by rdd [hK'.ap3])
  have step (n s : 𝔐.N) (h : Lg n s) : ∃ s', len s' = n + 1 ∧ (∀ i, i < n → ent s' i = ent s i) ∧ Lg (n + 1) s' := by
    obtain ⟨b, hb⟩ := cap n
    obtain ⟨y, hy⟩ : ∃ y, ∀ m, ∃ t, K n s m t ∧ ent t n = y := by
      by_contra c
      push Not at c
      let Z (y m : 𝔐.N) : Prop := ∀ t, K n s m t → ent t n ≠ y
      have hZ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Z (v 1) (v 0) :=
        all_sig0 A (R := fun v t => K n s (v 0) t → ent t n ≠ v 1) (by simp only [K, ne_eq]; rdd [hQ.ap2])
      obtain ⟨M, hM⟩ := bounding (R := Z) hZ.sig1 (b + 1) fun y _ => c y
      obtain ⟨t, ht⟩ := h (M + (n + 1))
      obtain ⟨m, lm, k⟩ := hM (ent t n) ((lt_succ_le _ _).mpr (hb _ (ht.1.1 n ((lt_succ_self n).trans_le le_add_self))))
      exact k t ⟨Qm ht.1 (lm.le.trans le_self_add), ht.2⟩ rfl
    obtain ⟨s', l, e, a⟩ := snoc s n y
    refine ⟨s', l, a, fun m => ?_⟩
    obtain ⟨t, ht, k⟩ := hy m
    refine ⟨t, ht.1, fun i hi => ?_⟩
    rcases (lt_succ _ _).mp hi with q | rfl
    · rw [a i q, ht.2 i q]
    · rw [e, k]
  let R (n s s' : 𝔐.N) : Prop := len s = n → len s' = n + 1 ∧ ∀ i, i < n → ent s' i = ent s i
  obtain ⟨z, z0⟩ : ∃ z : 𝔐.N, len z = 0 := ⟨mkS 0 fun x => x, (mkS_spec (g := fun x => x) (.var 0) 0).2.1⟩
  obtain ⟨F, q, q0, h⟩ := rec_ex (R := R) (P := fun s => Lg (len s) s) (a := z) (by simp only [R]; rdd) (by rdd [hL.ap2])
    (fun m => by
      obtain ⟨t, h1, h2⟩ := H m
      exact ⟨t, ⟨h1, fun j k i l => h2 i j l k⟩, fun i hi => absurd hi (by rw [z0]; exact not_lt_zero i)⟩) fun n s hs => by
    by_cases l : len s = n
    · subst l
      obtain ⟨s', a, b, c⟩ := step _ s hs
      exact ⟨s', by rwa [a], fun _ => ⟨a, b⟩⟩
    · exact ⟨s, hs, fun h => absurd h l⟩
  have hq := fun_fn q
  have len_q : ∀ n, len (q.val n) = n := by
    refine strong1 (by rdd [hq.app1]) fun n ih => ?_
    rcases zero_or_succ n with rfl | ⟨m, rfl⟩
    · rw [q0]; exact z0
    · exact ((h m).2 (ih m (lt_succ_self m))).1
  let L (i : 𝔐.N) : 𝔐.N := ent (q.val (i + 1)) i
  have hLf : Fn fun v : Fin 1 → 𝔐.N => L (v 0) := by simp only [L]; rdd [hq.app1]
  have stay : ∀ n i, i < n → ent (q.val n) i = L i := by
    refine strong2 (R := fun n i => i < n → ent (q.val n) i = L i) (by rdd [hq.app1, hLf.app1]) fun n ih i l => ?_
    rcases zero_or_succ n with rfl | ⟨m, rfl⟩
    · exact absurd l (not_lt_zero i)
    rcases (lt_succ _ _).mp l with k | rfl
    · rw [((h m).2 (len_q m)).2 i k]; exact ih m (lt_succ_self m) i k
    · rfl
  have ok (n : 𝔐.N) : ∃ t, Q n t ∧ ∀ i, i < n → ent t i = L i := by
    have := (h n).1
    rw [len_q] at this
    obtain ⟨t, ht, e⟩ := this n
    exact ⟨t, ht, fun i l => (e i l).trans (stay n i l)⟩
  obtain ⟨G, g, eg⟩ := fn_fun hLf
  refine ⟨G, g, fun i => ?_, fun i j l => ?_⟩
  · obtain ⟨t, ht, e⟩ := ok (i + 1)
    rw [eg, ← e i (lt_succ_self i)]; exact ht.1 i (lt_succ_self i)
  · obtain ⟨t, ht, e⟩ := ok (j + 1)
    rw [eg, eg, ← e i (l.trans (lt_succ_self j)), ← e j (lt_succ_self j)]; exact ht.2 j (lt_succ_self j) i l

/-- **Covering gives its finite form**, in every model of ACA₀, for any bound B(i) of the model on the number of rows. -/
theorem ffm_of_cov (A : SigmaCA 𝔐) (h : GoodPairs {U : 𝔐.N | Rcg U} Cov) {B : 𝔐.N → 𝔐.N} (hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0)) :
    ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ B i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j) := by
  by_contra c
  push Not at c
  obtain ⟨F, f, h1, h2⟩ := konig A (P := fun i U => Ls U ∧ Rcg U ∧ leng U ≤ B i) (C := Cov) (by rdd [sig_ls.ap1, sig_rcg.ap1, fn_leng.app1, hB.app1]) sig_cov
    (fun i => (rcg_cap A (B i)).imp fun b hb U k => hb U k.1 k.2.1 k.2.2) c
  obtain ⟨i, j, l, k⟩ := h F f fun i => (h1 i).2.1
  exact h2 i j l k

end LogicUnity.CrossRepo.WeakBase.Kpi
