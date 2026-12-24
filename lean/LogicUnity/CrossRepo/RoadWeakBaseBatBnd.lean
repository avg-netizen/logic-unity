import LogicUnity.CrossRepo.RoadWeakBaseBatOrd

/-!
# WEAK BASE, tapes over any base step, part 4: a reader, and the set of the canonical tapes, in every model of RCA₀

S is a base step of the model (`Base`). `RoadWeakBaseBatOrd` defines the canonical tapes over S by "there is a legal source p with prt S p = U". Here the source is bounded by a function of the tape, so the canonical tapes are a set of the model.

* `bnd n`: a function of the model that does not depend on S. **`can_le`**: the canonical source of a legal source p has a code ≤ bnd |RR S k (can p)|, for every S and k. The reason: each kid of a canonical source is written on the tape at least once, and each raise adds rows.
* **`rdS S U`**: the reader. It is the least legal source ≤ bnd |U| whose tape over S is U, and 0 if there is none. `rdS_leg`: its values are legal. `rdS_prt`: at the tape of p it gives a source with this tape.
* **`tp_iff`**: U is a canonical tape over S iff U is the tape of `rdS S U`. **`tp_set`**: they are a set of the model.
* **`tp_Lin`, `tp_WO`**: with the order `tLt S` they are a linear order `Lin`, and a well-order `WO` if KT(Σ) holds.

The reader searches; it is not the parser of the paper proof, which goes through the tape from left to right. No bound for its running time is stated.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Bat
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {a b c d e i j k l m n o p q r s u w x y z t K L P Q U V W xs p' : 𝔐.N} {S : Base 𝔐}

/-! ### Lists with bounded entries -/

open Classical in
theorem rep_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ x n, A x n = if n = 0 then 0 else cons x (A x (pd n)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun x n s => if n = 0 then 0 else cons x (ent s (pair x (pd n)))) (by tdd)
  refine ⟨F, hF, fun x n => ?_⟩
  obtain ⟨s, h, val⟩ := e x n
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) x)]
/-- The list x, …, x with n entries. -/
noncomputable def rep (x n : 𝔐.N) : 𝔐.N := rep_ex.choose x n
theorem fn_rep : Fn fun v : Fin 2 → 𝔐.N => rep (v 0) (v 1) := rep_ex.choose_spec.1
theorem rep_succ (x n : 𝔐.N) : rep x (n + 1) = cons x (rep x n) := by rw [rep, rep_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
/-- A list with at most n entries, all ≤ x, has a code ≤ that of x, …, x. -/
theorem le_rep (h : Ls l) (hn : leng l ≤ n) (hx : ∀ i, i < leng l → nth l i ≤ x) : l ≤ rep x n := by
  refine strong2 (R := fun l n => Ls l → leng l ≤ n → (∀ i, i < leng l → nth l i ≤ x) → l ≤ rep x n) (by rdd [sig_ls.ap1, fn_leng.app1, fn_nth.app2, fn_rep.app2]) (fun l ih n h hn hx => ?_) l n h hn hx
  by_cases l0 : l = 0
  · rw [l0]; exact _root_.zero_le
  obtain ⟨e, h'⟩ := ls_ne h l0
  rw [leng_ne l0] at hn
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · exact absurd (le_antisymm hn _root_.zero_le) (succ_ne_zero _)
  rw [e, rep_succ]
  refine cons_mono ?_ (ih _ (tl_lt l0) n h' (le_of_add_le_add_right hn) fun i hi => ?_)
  · have := hx 0 (Skl.zero_lt_leng l0); rwa [Skl.nth_hd l0] at this
  · have := hx (i + 1) ((Skl.succ_lt_leng l0).mpr hi); rwa [Skl.nth_tl l0] at this

/-! ### The bound -/

theorem le_rais (p k : 𝔐.N) : p ≤ rais p k := by
  refine strong1 (R := fun k => p ≤ rais p k) (by rdd [fn_rais.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [rais_zero]
  · rw [rais_succ]; exact (ih _ (lt_succ_self k)).trans ((tl_rai (rais p k)).symm.le.trans (tl_le _))
theorem rais_mono (h : p ≤ q) (k : 𝔐.N) (hr : r ≤ k) : rais p r ≤ rais q k := by
  refine strong2 (R := fun k r => r ≤ k → rais p r ≤ rais q k) (by rdd [fn_rais.app2]) (fun k ih r hr => ?_) k r hr
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [rais_zero]; exact h.trans (le_rais _ _)
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · exact absurd (le_antisymm hr _root_.zero_le) (succ_ne_zero _)
  · rw [rais_succ, rais_succ]; exact cons_mono le_rfl (ih _ (lt_succ_self k) _ (le_of_add_le_add_right hr))
theorem mov_mono (h1 : a ≤ x) (h2 : b ≤ x) (h3 : K ≤ L) (h4 : w ≤ z) : mov a b K w ≤ mov x x L z := cons_mono le_rfl (cons_mono h1 (cons_mono h2 (cons_mono h3 h4)))

/-- From a bound x for the parts to a bound for the source, on a tape with n rows. -/
noncomputable def stp (n x : 𝔐.N) : 𝔐.N := rais (mov x x (rep x n) (rep (n + n) n)) n
theorem fn_stp : Fn fun v : Fin 2 → 𝔐.N => stp (v 0) (v 1) := by unfold stp mov; tdd [fn_rais.app2, fn_rep.app2]
open Classical in
theorem bnd_ex : ∃ A : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => A (v 0)) ∧ ∀ n, A n = if n = 0 then 0 else stp n (A (pd n)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun n s => if n = 0 then 0 else stp n (ent s (pd n))) (by tdd [fn_stp.app2])
  refine ⟨F, hF, fun n => ?_⟩
  obtain ⟨s, h, val⟩ := e n
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (pd_lt h)]
/-- **The bound for the canonical sources whose tapes have at most n rows.** -/
noncomputable def bnd (n : 𝔐.N) : 𝔐.N := bnd_ex.choose n
theorem fn_bnd : Fn fun v : Fin 1 → 𝔐.N => bnd (v 0) := bnd_ex.choose_spec.1
theorem bnd_succ (n : 𝔐.N) : bnd (n + 1) = stp (n + 1) (bnd n) := by rw [bnd, bnd_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
theorem le_stp (n x : 𝔐.N) : x ≤ stp n x := by
  refine (?_ : x ≤ mov x x (rep x n) (rep (n + n) n)).trans (le_rais _ _)
  have := (hd_le (tl (mov x x (rep x n) (rep (n + n) n)))).trans (tl_le _)
  have e : hd (tl (mov x x (rep x n) (rep (n + n) n))) = x := by rw [mov, tl_cons, hd_cons]
  rwa [e] at this
theorem bnd_mono (h : m ≤ n) : bnd m ≤ bnd n := by
  refine strong1 (R := fun n => m ≤ n → bnd m ≤ bnd n) (by rdd [fn_bnd.app1]) (fun n ih h => ?_) n h
  rcases h.lt_or_eq with h | rfl
  · obtain ⟨n, rfl⟩ := (zero_or_succ n).resolve_left (_root_.zero_le.trans_lt h).ne'
    rw [bnd_succ]; exact (ih _ (lt_succ_self n) ((lt_succ_le _ _).mp h)).trans (le_stp _ _)
  · exact le_rfl

/-! ### Words: each kid of a canonical source occurs -/

theorem nth_wsh (a n w i : 𝔐.N) (hw : Ls w) (h : nth w i < a) (hi : i < leng w) : i < leng (wsh a n w) ∧ nth (wsh a n w) i = nth w i := by
  classical
  refine strong2 (R := fun w i => Ls w → nth w i < a → i < leng w → i < leng (wsh a n w) ∧ nth (wsh a n w) i = nth w i) (by rdd [sig_ls.ap1, fn_leng.app1, fn_nth.app2, fn_wsh.app3]) (fun w ih i hw h hi => ?_) w i hw h hi
  have w0 : w ≠ 0 := fun k => by rw [k, leng_nil] at hi; exact not_lt_zero _ hi
  have e : wsh a n w = cons (if hd w < a then hd w else hd w + n) (wsh a n (tl w)) := by
    conv_lhs => rw [(ls_ne hw w0).1, wsh_cons]
  rw [e, leng_cons]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [Skl.nth_hd w0] at h ⊢
    rw [nth_zero, if_pos h]; exact ⟨(succ_ne_zero _).symm.lt_of_le _root_.zero_le, rfl⟩
  · rw [Skl.nth_tl w0] at h ⊢
    obtain ⟨p, q⟩ := ih _ (tl_lt w0) i (ls_ne hw w0).2 h ((Skl.succ_lt_leng w0).mp hi)
    rw [nth_succ]; exact ⟨add_lt_add_left p 1, q⟩
/-- Each letter i, …, i + |s| − 1 occurs in the word of the sum s, the letter i + k not before the place k. -/
theorem digs_occ (d e s i k : 𝔐.N) (hd' : d ≤ leng e) (g : Go s) (h : i + leng s ≤ d) (hs : ∀ k, k < leng s → hd (nth s k) = nth e (i + k) + 1) (hk : k < leng s) : ∃ r, r < leng (digs d i s) ∧ (nth (digs d i s) r = i + k ∧ k ≤ r) := by
  refine strong3 (R := fun s i k => Go s → i + leng s ≤ d → (∀ k, k < leng s → hd (nth s k) = nth e (i + k) + 1) → k < leng s → ∃ r, r < leng (digs d i s) ∧ (nth (digs d i s) r = i + k ∧ k ≤ r)) (by tdd [sig_go.ap1, fn_leng.app1, fn_nth.app2, fn_digs.app3]) (fun s ih i k g h hs hk => ?_) s i k g h hs hk
  have s0 : s ≠ 0 := fun k => by rw [k, leng_nil] at hk; exact not_lt_zero _ hk
  have D : digs d i s = wjoin d (dig d i (xp s)) (digs d (i + 1) (tl s)) := by rw [digs, digs_ex.choose_spec.2, if_neg s0]; rfl
  rw [D, wjoin, Skl.leng_app]
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · refine ⟨0, ?_, ?_, le_rfl⟩
    · rw [dig, leng_cons]; exact (lt_of_le_of_ne _root_.zero_le (succ_ne_zero _).symm).trans_le le_self_add
    · rw [dig, nth_app1 (by rw [leng_cons]; exact lt_of_le_of_ne _root_.zero_le (succ_ne_zero _).symm), nth_zero, RCA0.add_zero]
  · have e1 : i + (k + 1) = i + 1 + k := by ring
    have hk' := (Skl.succ_lt_leng s0).mp hk
    have h' : i + 1 + leng (tl s) ≤ d := by rw [leng_ne s0] at h; rwa [show i + 1 + leng (tl s) = i + (leng (tl s) + 1) by ring]
    have hs' : ∀ k, k < leng (tl s) → hd (nth (tl s) k) = nth e (i + 1 + k) + 1 := fun k lk => by
      rw [← Skl.nth_tl s0, hs _ ((Skl.succ_lt_leng s0).mpr lk), show i + (k + 1) = i + 1 + k by ring]
    obtain ⟨r, r1, r2, r3⟩ := ih _ (tl_lt s0) (i + 1) k (g.ne s0).2.2 h' hs' hk'
    obtain ⟨a, b⟩ := nth_wsh d (leng (dig d i (xp s))) (digs d (i + 1) (tl s)) r (ls_of_wl (Skl.digs_spec hd' (g.ne s0).2.2 h' hs').1.1) (by rw [r2]; exact (add_lt_add_right hk' _).trans_le h') r1
    exact ⟨_, add_lt_add_right a _, by rw [nth_app2, b, r2, e1], by rw [add_comm, dig, leng_cons]; exact add_le_add le_add_self r3⟩

/-! ### The rows of a word -/

/-- Each letter of a word gives at least one row; the rows of a kid that occurs are there. -/
theorem wr_long (L0 : L ≠ 0) (o d K w xs : 𝔐.N) : leng w ≤ leng (wr (dat L o d K) xs w) ∧ ∀ r, r < leng w → nth w r < d → leng (nth K (nth w r)) ≤ leng (wr (dat L o d K) xs w) := by
  refine strong2 (R := fun w xs => leng w ≤ leng (wr (dat L o d K) xs w) ∧ ∀ r, r < leng w → nth w r < d → leng (nth K (nth w r)) ≤ leng (wr (dat L o d K) xs w))
    (by rdd [fn_leng.app1, fn_nth.app2, fn_wr.app3]) (fun w ih xs => ?_) w xs
  by_cases w0 : w = 0
  · rw [w0, leng_nil]; exact ⟨_root_.zero_le, fun r h => absurd h (not_lt_zero _)⟩
  obtain ⟨a, b⟩ := ih _ (tl_lt w0) (snc xs (leng (pce (dat L o d K) xs (hd w))))
  rw [wr_ne0 w0, Skl.leng_app, leng_ne w0]
  have one : 1 ≤ leng (pce (dat L o d K) xs (hd w)) := by
    rcases lt_or_ge (hd w) d with h | h
    · rw [leng_kid h]; exact (one_le_of (mt leng_eq_zero.mp L0)).trans le_self_add
    · rw [leng_link h]
  refine ⟨by rw [add_comm]; exact add_le_add one a, fun r hr h => ?_⟩
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [Skl.nth_hd w0] at h ⊢
    rw [leng_kid h]; exact le_add_self.trans le_self_add
  · rw [Skl.nth_tl w0] at h ⊢
    exact (b r (lt_of_add_lt_add_right hr) h).trans le_add_self

/-! ### Canonical sources are bounded by their tapes -/

theorem RR_rais (S : Base 𝔐) (p k r : 𝔐.N) : RR S k (rais p r) = RR S (k + r) p := by
  refine strong2 (R := fun r k => RR S k (rais p r) = RR S (k + r) p) (by rdd [(fn_RR S).app2, fn_rais.app2]) (fun r ih k => ?_) r k
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [rais_zero, RCA0.add_zero]
  · rw [rais_succ, RR_rai, ih _ (lt_succ_self r), show k + 1 + r = k + (r + 1) by ring]
theorem le_tbl (k : 𝔐.N) : k + 1 ≤ tbl S k := by
  have h : 1 ≤ leng (S.T 0) := one_le_of S.ne
  rw [tbl]; refine add_le_add ?_ h
  have e : k * nu 6 = k + k * nu 5 := by simp only [nu]; ring
  rw [e]; exact le_self_add

theorem rea_bd (S : Base 𝔐) (u : 𝔐.N) : ∀ z : 𝔐.N, (HP (fst z) u → rea (fst z) u ≤ bnd (leng (RR S (snd z) (rea (fst z) u)))) ∧
    (HS (fst z) u → ∀ j, j < leng (real (fst z) u) → nth (real (fst z) u) j ≤ bnd (leng (RR S (snd z) (nth (real (fst z) u) j)))) := by
  refine strong2 (R := fun u z => (HP (fst z) u → rea (fst z) u ≤ bnd (leng (RR S (snd z) (rea (fst z) u)))) ∧
    (HS (fst z) u → ∀ j, j < leng (real (fst z) u) → nth (real (fst z) u) j ≤ bnd (leng (RR S (snd z) (nth (real (fst z) u) j)))))
    (by rdd [sig_hp.ap2, sig_hs.ap2, fn_rea.app2, fn_real.app2, fn_leng.app1, fn_nth.app2, (fn_RR S).app2, fn_bnd.app1]) (fun u ih z => ?_) u
  have IH {v : 𝔐.N} (h : v < u) (i k : 𝔐.N) := ih v h (pair i k)
  simp only [fst_pair, snd_pair] at IH
  generalize fst z = i; generalize snd z = k
  by_cases u0 : u = 0
  · subst u0; rw [rea_seed, real_nil, leng_nil]; exact ⟨fun _ => _root_.zero_le, fun _ j h => absurd h (not_lt_zero _)⟩
  constructor
  · intro h
    obtain ⟨-, -, h1, h2, h3, g⟩ := (hp_iff.mp h).resolve_left u0
    have E (j : 𝔐.N) := (rea_real (t3 u) (hd u) j).2 h3
    obtain ⟨l0, l1, -⟩ := E 0
    have sp := Skl.digs_spec (E := cpl (hd u) (real (hd u) (t3 u))) (d := leng (t3 u)) (i := 0) (s := t3 u) l1.ge g (by rw [_root_.zero_add]) fun k hk => by rw [_root_.zero_add]; exact (E k).2.2 hk
    have oc (k : 𝔐.N) := digs_occ (leng (t3 u)) (cpl (hd u) (real (hd u) (t3 u))) (t3 u) 0 k l1.ge g (by rw [_root_.zero_add]) fun k hk => by rw [_root_.zero_add]; exact (E k).2.2 hk
    obtain ⟨⟨w1, w2⟩, -⟩ := sp
    have w1 := ls_of_wl w1
    obtain ⟨K1, K2⟩ := (leg_rea_real (t3 u) (hd u)).2 h3
    rw [rea_ne u0, RR_rais]
    generalize mns (hd u) i = r
    have B1 := (IH (t1_lt u0) (hd u) (k + r)).1 h1
    have B2 := (IH (t2_lt u0) (hd u) (k + r)).1 h2
    have B3 := (IH (t3_lt u0) (hd u) (k + r)).2 h3
    generalize real (hd u) (t3 u) = K at *
    generalize digs (leng (t3 u)) 0 (t3 u) = w at *
    generalize rea (hd u) (t1 u) = p at *
    generalize rea (hd u) (t2 u) = q at *
    rw [← l0] at w2 oc
    rw [RR_blk]
    generalize hP : RR S (k + r) p = P at *
    generalize hQ : RR S (k + r) q = Q at *
    have W := wr_long (Lb_ne0 (S := S) (k + r) P Q (slo (frs S (k + r) P Q))) (slo (frs S (k + r) P Q)) (leng K) (Rl S (k + r) K) w 0
    rw [Skl.leng_app, Skl.leng_app, leng_Lb]
    generalize hB : blk S (k + r) P Q K w = B at *
    rw [blk] at hB; rw [hB] at W
    -- the tape has n + 1 rows, and each part has at most n
    have T := le_tbl (S := S) (k + r)
    obtain ⟨t, ht⟩ := (le_iff_exists_add).mp T
    have e : leng P + (tbl S (k + r) + (nu 4 + (leng P + leng Q)) + leng B) = (leng P + (k + r) + t + nu 4 + leng P + leng Q + leng B) + 1 := by rw [ht]; ring
    rw [e, bnd_succ]
    generalize hn : leng P + (k + r) + t + nu 4 + leng P + leng Q + leng B = n
    have nP : leng P ≤ n := by rw [← hn, show leng P + (k + r) + t + nu 4 + leng P + leng Q + leng B = leng P + ((k + r) + t + nu 4 + leng P + leng Q + leng B) by ring]; exact le_self_add
    have nQ : leng Q ≤ n := by rw [← hn, show leng P + (k + r) + t + nu 4 + leng P + leng Q + leng B = leng Q + (leng P + (k + r) + t + nu 4 + leng P + leng B) by ring]; exact le_self_add
    have nB : leng B ≤ n := by rw [← hn]; exact le_add_self
    have nr : r ≤ n := by rw [← hn, show leng P + (k + r) + t + nu 4 + leng P + leng Q + leng B = r + (leng P + k + t + nu 4 + leng P + leng Q + leng B) by ring]; exact le_self_add
    have n1 : n ≤ n + 1 := le_self_add
    have nw : leng w ≤ n := W.1.trans nB
    have nK (j : 𝔐.N) (hj : j < leng K) : leng (RR S (k + r) (nth K j)) ≤ n := by
      obtain ⟨s, s1, s2, -⟩ := oc j hj
      rw [_root_.zero_add] at s2
      have := W.2 s s1 (s2 ▸ hj)
      rw [s2, nth_Rl _ _ _ hj] at this
      exact this.trans nB
    have lK : leng K ≤ n := by
      rcases zero_or_succ (leng K) with c | ⟨j, c⟩
      · rw [c]; exact _root_.zero_le
      · obtain ⟨s, s1, -, s3⟩ := oc j (by rw [c]; exact lt_succ_self j)
        rw [c]; exact ((succ_le _ _).mpr (s3.trans_lt s1)).trans nw
    rw [stp]
    refine rais_mono (mov_mono (B1.trans (bnd_mono nP)) (B2.trans (bnd_mono nQ)) (le_rep K1 (lK.trans n1) fun j hj => (B3 j hj).trans (bnd_mono (nK j hj))) (le_rep w1 (nw.trans n1) fun j hj => ?_)) _ (nr.trans n1)
    exact (w2 j hj).le.trans (add_le_add (lK.trans n1) ((hj.le.trans nw).trans n1))
  · intro h j hj
    obtain ⟨o, h1, h2⟩ := (hs_iff.mp h).resolve_left u0
    rw [real_ne u0, if_neg o] at hj ⊢
    rcases zero_or_succ j with rfl | ⟨j, rfl⟩
    · rw [nth_zero]; exact (IH (ato_lt u0) i k).1 h1
    · rw [nth_succ]; rw [leng_cons] at hj; exact (IH (tl_lt u0) i k).2 h2 j (lt_of_add_lt_add_right hj)
/-- **The canonical source of a legal source is bounded by a function of the length of its tape**, over every step S and at every level k. -/
theorem can_le (h : Leg p) (S : Base 𝔐) (k : 𝔐.N) : can p ≤ bnd (leng (RR S k (can p))) := by
  have := (rea_bd S (tid (cp 0 p)) (pair 0 k)).1
  rw [fst_pair, snd_pair] at this
  exact this (hp_tid (hp_cp h 0))

/-! ### The reader -/

open Classical in
/-- p + 1 if p is a legal source with the tape U over S, and 0 if not. -/
noncomputable def tst (S : Base 𝔐) (U p : 𝔐.N) : 𝔐.N := if Leg p ∧ prt S p = U then p + 1 else 0
open Classical in
theorem fn_tst (S : Base 𝔐) : Fn fun v : Fin 2 → 𝔐.N => tst S (v 0) (v 1) := by unfold tst; exact .ite (by rdd [sig_leg.ap1, (fn_prt S).app1]) (by rdd) (.const _)
theorem fn_tst1 (S : Base 𝔐) (U : 𝔐.N) : Fn fun v : Fin 1 → 𝔐.N => tst S U (v 0) := (fn_tst S).app2 (.const U) (.var 0)
theorem tst_ne (h : tst S U p ≠ 0) : (Leg p ∧ prt S p = U) ∧ tst S U p = p + 1 := by
  classical
  by_cases c : Leg p ∧ prt S p = U
  · exact ⟨c, by rw [tst, if_pos c]⟩
  · exact absurd (by rw [tst, if_neg c]) h
theorem tst_eq (h : Leg p) (e : prt S p = U) : tst S U p = p + 1 := by rw [tst, if_pos ⟨h, e⟩]
/-- **The reader over S**: the least legal source ≤ bnd |U| with the tape U over S; 0 if there is none. -/
noncomputable def rdS (S : Base 𝔐) (U : 𝔐.N) : 𝔐.N := pd (fir (bnd (leng U) + 1) (tst S U))
theorem fn_rdS (S : Base 𝔐) : Fn fun v : Fin 1 → 𝔐.N => rdS S (v 0) := by
  unfold rdS
  exact .pd (Fn.fir (g := fun v p => tst S (v 0) p) (by rdd [fn_bnd.app1, fn_leng.app1]) ((fn_tst S).app2 (.var 1) (.var 0)))
/-- If the search succeeds, the reader gives a legal source with the tape U. -/
theorem rdS_ne (h : fir (bnd (leng U) + 1) (tst S U) ≠ 0) : Leg (rdS S U) ∧ prt S (rdS S U) = U := by
  obtain ⟨p, -, e⟩ := fir_mem (fn_tst1 S U) h
  rw [← e] at h
  obtain ⟨c, k⟩ := tst_ne h
  rw [rdS, ← e, k, pd_succ]; exact c
/-- **The reader returns legal sources**, for all numbers U. -/
theorem rdS_leg (S : Base 𝔐) (U : 𝔐.N) : Leg (rdS S U) := by
  by_cases h : fir (bnd (leng U) + 1) (tst S U) = 0
  · rw [rdS, h, pd_zero]; exact leg_seed
  · exact (rdS_ne h).1
theorem can_can (h : Leg p) : can (can p) = can p := can_unique (leg_can h) h (can_eq h)
/-- **At the tape of a legal source the reader finds a source with this tape.** -/
theorem rdS_prt (h : Leg p) (S : Base 𝔐) : prt S (rdS S (prt S p)) = prt S p := by
  refine (rdS_ne fun c => ?_).2
  have l : can p < bnd (leng (prt S p)) + 1 := (lt_succ_le _ _).mpr ((can_le h S 0).trans (bnd_mono (by rw [prt, Skl.leng_app]; exact le_add_self)))
  rcases fir_spec (fn_tst1 S (prt S p)) (bnd (leng (prt S p)) + 1) with ⟨i, -, e, ne, -⟩ | ⟨-, e⟩
  · exact ne c
  · have := e _ l
    rw [tst_eq (leg_can h) (prt_congr (can_can h))] at this
    exact succ_ne_zero _ this
/-- The reader finds the canonical source of p, up to `can`. -/
theorem rdS_can (h : Leg p) (S : Base 𝔐) : can (rdS S (prt S p)) = can p := (prt_can (rdS_leg _ _) h).mp (rdS_prt h S)

/-! ### The canonical tapes over S are a set, a linear order, a well-order -/

/-- **U is a canonical tape over S iff it is the tape of its reading.** -/
theorem tp_iff (S : Base 𝔐) : Tp S U ↔ prt S (rdS S U) = U := ⟨fun ⟨_, h, e⟩ => e ▸ rdS_prt h S, fun e => ⟨_, rdS_leg _ _, e⟩⟩
theorem tLt_iff (S : Base 𝔐) : tLt S U V ↔ (Tp S U ∧ Tp S V) ∧ sLt (rdS S U) (rdS S V) := by
  constructor
  · rintro ⟨p, q, h, k, rfl, rfl, l⟩
    exact ⟨⟨⟨p, h, rfl⟩, q, k, rfl⟩, by rw [← sLt_can (rdS_leg _ _) (rdS_leg _ _), rdS_can h, rdS_can k, sLt_can h k]; exact l⟩
  · rintro ⟨⟨a, b⟩, l⟩
    exact ⟨_, _, rdS_leg _ _, rdS_leg _ _, (tp_iff S).mp a, (tp_iff S).mp b, l⟩
/-- "U is a canonical tape over S" is decided in the model. -/
theorem sig_tp (S : Base 𝔐) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Tp S (v 0) := by simp only [tp_iff]; rdd [(fn_prt S).app1, (fn_rdS S).app1]
theorem sig_tLt (S : Base 𝔐) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => tLt S (v 0) (v 1) := by simp only [tLt_iff]; rdd [(sig_tp S).ap1, sig_sLt.ap2, (fn_rdS S).app1]
/-- **The canonical tapes over S are a set of the model**, and so is their order. -/
theorem tp_set (S : Base 𝔐) : {U | Tp S U} ∈ 𝔐.sets ∧ relSet (tLt S) ∈ 𝔐.sets := ⟨set0 (sig_tp S), relSet_mem (sig_tLt S)⟩
/-- **The canonical tapes over S are a linear order** in the sense of the model, for every base step S. -/
theorem tp_Lin (S : Base 𝔐) : Lin {U | Tp S U} (relSet (tLt S)) := by
  have L {U V : 𝔐.N} : Less (relSet (tLt S)) U V ↔ tLt S U V := mem_relSet
  obtain ⟨a, b, c⟩ := tp_lin S
  exact ⟨(tp_set S).1, (tp_set S).2, fun U _ h => a U (L.mp h), fun U V W _ _ _ h k => L.mpr (b U V W (L.mp h) (L.mp k)), fun U V h k => by rw [L, L]; exact c U V h k⟩
/-- **KT(Σ) ⇒ the canonical tapes over S are a well-order**, in every model of RCA₀, for every base step S. -/
theorem tp_WO (w : KT 𝔐 sig4 sig4) (S : Base 𝔐) : WO {U | Tp S U} (relSet (tLt S)) :=
  { tp_Lin S with nd := fun ⟨F, f, _, d⟩ => tp_wo w S ⟨F, f, fun n => mem_relSet.mp (d n)⟩ }
end
end LogicUnity.CrossRepo.WeakBase.Bat

section
open LogicUnity.CrossRepo.WeakBase.Bat
#print axioms can_le
#print axioms rdS_prt
#print axioms tp_iff
#print axioms tp_set
#print axioms tp_Lin
#print axioms tp_WO
end
