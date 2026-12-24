import LogicUnity.CrossRepo.RoadWeakBaseBasRow

/-!
# WEAK BASE, tapes over any base step, part 2: unique reading over the step S, in every model of RCA₀

* **`unique_reading`**: p, q legal and R_k(p) = R_l(q) over one step S give p⟨k⟩ = q⟨l⟩.

The proofs are those of `RoadWeakBaseUrdRead`. U.4 (`Urd.snd_eq`), U.5 (`Urd.blocks`) and U.7 (`Urd.sum_eq`) do not mention the step and are used from there.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Bas
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local irreducible] Lr Lb Tb blk slo frs wr dat

section
variable {a b c d e i j k l m n o p q r w x y z t K L P Q U V W X Y Z xs i' k' d' w' A A' K' L' P' Q' R R' X' : 𝔐.N} {S : Stp 𝔐}

/-- **U.3 (i)**, one direction. -/
theorem lev (hP : Fr P) (Q P' Q' j j' : 𝔐.N) (h : k < k') (e : fe (nth (Lb S k P Q j) (tbl S k + nu 4)) = 0 ↔ fe (nth (Lb S k' P' Q' j') (tbl S k + nu 4)) = 0) : False := by
  have a := (Lb_fst (S := S) (pos_of hP.2.2.2) k Q j).mpr hP.first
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
  rw [leng_Lb]; exact add_lt_add_of_le_of_lt h (lt_add_of_pos_right _ ((pos_of hP.2.2.2).trans_le le_self_add))
/-- One place, one first piece: the level, the second piece and the rest are determined. -/
theorem piece_eq (hP : Fr P) (hQ : Fr Q) (hQ' : Fr Q') (hj : nu 4 ≤ j) (hX : Cs X) (hX' : Cs X') (h : app (Lb S k P Q j) X = app (Lb S k' P Q' j) X') : k = k' ∧ Q = Q' ∧ X = X' := by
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
noncomputable def P1 (S : Stp 𝔐) (k m : 𝔐.N) : 𝔐.N := RR S k (mp1 m)
noncomputable def P2 (S : Stp 𝔐) (k m : 𝔐.N) : 𝔐.N := RR S k (mp2 m)
noncomputable def Bk (S : Stp 𝔐) (k m : 𝔐.N) : 𝔐.N := blk S k (P1 S k m) (P2 S k m) (mpk m) (mpw m)
theorem mo_rows (h : Mo m) (k : 𝔐.N) : RR S k m = app (P1 S k m) (app (Lb S k (P1 S k m) (P2 S k m) (slo (P1 S k m))) (Bk S k m)) := by
  rw [Bk, P1, P2, ← RR_blk, ← h.2]
theorem mo_fr1 (h : Mo m) (k : 𝔐.N) : Fr (P1 S k m) := fr_RR _ h.leg.1 k
theorem mo_fr2 (h : Mo m) (k : 𝔐.N) : Fr (P2 S k m) := fr_RR _ h.leg.2.1 k
theorem mo_ks (h : Mo m) (k : 𝔐.N) : Ks (leng (mpk m)) (Rl S k (mpk m)) := fun i hi => by rw [nth_Rl _ _ _ hi]; exact fr_RR _ (h.leg.2.2.1 i hi) k
theorem mo_ba (h : Mo m) (k : 𝔐.N) : Ba (Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m)))) (slo (frs S k (P1 S k m) (P2 S k m))) :=
  ⟨Lb_ne0 _ _ _ _, (gd_Lb ((mo_fr1 h k)).1 ((mo_fr2 h k)).1 (slo_ge _) k).1, Lb_first _ _ _ _, slo_ge _⟩
theorem mo_cs (h : Mo m) (k : 𝔐.N) (hX : Cs X) : Cs (app (Bk S k m) X) := by
  by_cases w0 : mpw m = 0
  · rw [Bk, blk, w0, wr_nil, app_nil]; exact hX
  · have q := h.leg.2.2.2 0 (Skl.zero_lt_leng w0)
    rw [Skl.nth_hd w0, RCA0.add_zero] at q
    rw [Bk, blk, wr_ne0 w0, app_as, kid_rows q]; exact .inr (kid_thr ((mo_ba h k)) _ _)
/-- Two moves on one tape, with equal first pieces: the levels, the second pieces are equal, and the blocks agree. -/
theorem move_eq (hm : Mo m) (hn : Mo n) (hX : Cs X) (hY : Cs Y) (h : app (RR S k m) X = app (RR S l n) Y) (e : leng (P1 S k m) = leng (P1 S l n)) :
    k = l ∧ P1 S k m = P1 S l n ∧ P2 S k m = P2 S l n ∧ Agr (Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m)))) (leng (mpk m)) (leng (mpk n)) (Rl S k (mpk m)) (Rl S l (mpk n)) (mpw m) (mpw n) X Y := by
  rw [(mo_rows hm), (mo_rows hn), app_as, app_as, app_as, app_as] at h
  obtain ⟨a, b⟩ := app_inj (mo_fr1 hm k).1.1 (mo_fr1 hn l).1.1 e h
  rw [← a] at b
  obtain ⟨c, c', c''⟩ := piece_eq (mo_fr1 hm k) (mo_fr2 hm k) (mo_fr2 hn l) (slo_ge _) (mo_cs hm k hX) (mo_cs hn l hY) b
  refine ⟨c, a, c', ?_⟩
  have s1 : Skl.Scp (leng (mpk m) + leng (0 : 𝔐.N)) (mpw m) := by rw [leng_nil, RCA0.add_zero]; exact hm.leg.2.2.2
  have s2 : Skl.Scp (leng (mpk n) + leng (0 : 𝔐.N)) (mpw n) := by rw [leng_nil, RCA0.add_zero]; exact hn.leg.2.2.2
  refine blocks (mo_ba hm k) (mo_ks hm k) (mo_ks hn l) _ 0 _ _ _ s1 s2 hX hY pos_nil ?_
  rw [Bk, Bk, blk, blk, ← a, ← c', ← c] at c''
  rw [← c]; exact c''
/-- P = R_l(p) is followed by L_{l,P,Q}, Q = R_l(q), on the tape R_c(m) ++ Y. -/
def Beg (S : Stp 𝔐) (l p q X c m Y : 𝔐.N) : Prop := Leg p ∧ Leg q ∧ Mo m ∧ Cs Y ∧ app (RR S l p) (app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X) = app (RR S c m) Y
theorem no_other_n : ∀ n z : 𝔐.N, Beg S (fst z) (fst (snd z)) (fst (snd (snd z))) (fst (snd (snd (snd z)))) (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z)))))) (snd (snd (snd (snd (snd (snd z)))))) →
    leng (RR S (fst z) (fst (snd z))) = n → leng (P1 S (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z))))))) < n → n < leng (RR S (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z)))))) ) → False := by
  refine strong2 (by unfold Beg P1; rdd [sig_leg.ap1, sig_mo.ap1, sig_cs.ap1, fn_app.app2, (fn_RR S).app2, (fn_Lb S).app4, fn_slo.app1, fn_leng.app1, Fn.mp1]) fun n ih z => ?_
  have IH (n' : 𝔐.N) (h' : n' < n) (l p q X c m Y : 𝔐.N) (h : Beg S l p q X c m Y) (h1 : leng (RR S l p) = n') (h2 : leng (P1 S c m) < n') (h3 : n' < leng (RR S c m)) : False := by
    have := ih n' h' (pair l (pair p (pair q (pair X (pair c (pair m Y))))))
    simp only [fst_pair, snd_pair] at this
    exact this h h1 h2 h3
  generalize fst z = l; generalize fst (snd z) = p; generalize fst (snd (snd z)) = q; generalize fst (snd (snd (snd z))) = X; generalize fst (snd (snd (snd (snd z)))) = c
  generalize fst (snd (snd (snd (snd (snd z))))) = m; generalize snd (snd (snd (snd (snd (snd z))))) = Y
  rintro ⟨hp, hq, hm, hY, E⟩ h1 h2 h3
  obtain ⟨k, u, hu, e, -⟩ := strip (S := S) hp l
  have fP := fr_RR (S := S) p hp l
  have fQ := fr_RR (S := S) q hq l
  rcases hu with rfl | hu
  · rw [e, RR_seed, leng_fac] at h1
    exact ((mo_fr1 hm c).2.2.2.trans_lt h2).ne h1
  have hY1 : Cs (app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X) := cs_Lb _ _ _ _ _
  generalize hY' : app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X = Y1 at E hY1
  have E' : app (RR S k u) Y1 = app (RR S c m) Y := by rw [← e]; exact E
  have beg {k u Y c m Z : 𝔐.N} (hu : Mo u) (hm : Mo m) (hZ : Cs Z) (E : app (RR S k u) Y = app (RR S c m) Z) : Beg S k (mp1 u) (mp2 u) (app (Bk S k u) Y) c m Z :=
    ⟨hu.leg.1, hu.leg.2.1, hm, hZ, by rw [← E, (mo_rows hu), app_as, app_as]; rfl⟩
  have lu : leng (P1 S k u) < n := by
    rw [← h1, e, (mo_rows hu), Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  rcases lt_trichotomy (leng (P1 S c m)) (leng (P1 S k u)) with g | g | g
  · exact IH _ lu _ _ _ _ _ _ _ (beg hu hm hY E') rfl g (lu.trans h3)
  · obtain ⟨a, b, d, A1, A2, A3⟩ := move_eq hm hu hY hY1 E'.symm g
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
        · rw [leng_Lb]; exact add_lt_add_right (add_lt_add_right (lt_add_of_pos_right _ (pos_of (mo_fr2 hm l).2.2.2)) _) _
      · exact lev fA _ _ _ _ _ v (hh (big fP (tbl_mono v.le)) (big fA le_rfl)).symm
  · exact IH _ h2 _ _ _ _ _ _ _ (beg hm hu hY1 E'.symm) rfl g (by rw [← e, h1]; exact h2)
/-- **U.6**: a section R_c(m) of a tape has no other beginning between its base and its end. -/
theorem no_other (h : Beg S l p q X c m Y) : ¬ (leng (P1 S c m) < leng (RR S l p) ∧ leng (RR S l p) < leng (RR S c m)) := fun ⟨a, b⟩ => by
  have := no_other_n (S := S) (leng (RR S l p)) (pair l (pair p (pair q (pair X (pair c (pair m Y))))))
  simp only [fst_pair, snd_pair] at this
  exact this h trivial a b
/-- The bases of two moves with the same rows have the same length. -/
theorem base_eq (hm : Mo m) (hn : Mo n) (h : RR S k m = RR S l n) : leng (P1 S k m) = leng (P1 S l n) := by
  have key {k l m n : 𝔐.N} (hm : Mo m) (hn : Mo n) (h : RR S k m = RR S l n) : ¬ leng (P1 S l n) < leng (P1 S k m) := fun a => by
    refine no_other (l := k) (p := mp1 m) (q := mp2 m) (X := app (Bk S k m) 0) (c := l) (m := n) (Y := 0) ⟨hm.leg.1, hm.leg.2.1, hn, .inl rfl, ?_⟩ ⟨a, ?_⟩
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
    exact ((mo_fr1 hm _).2.2.2.trans_lt (lt_add_of_pos_right _ ((Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add))).ne this.symm
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · rw [cp_seed, cp_seed]
  · rw [RR_seed] at h; exact absurd h.symm (long hv)
  · rw [RR_seed] at h; exact absurd h (long hu)
  obtain ⟨a, b, d, A1, -, A3⟩ := move_eq hu hv (.inl rfl) (.inl rfl) (congrArg (app · 0) h) (base_eq hu hv h)
  obtain ⟨-, -, -, -, -, B3⟩ := move_eq hv hu (.inl rfl) (.inl rfl) (congrArg (app · 0) h.symm) (base_eq hu hv h).symm
  subst a
  have L0 {k P Q j : 𝔐.N} : ¬ leng (Lb S k P Q j) ≤ leng (0 : 𝔐.N) := by rw [leng_nil]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).not_ge
  have lw : leng (mpw u) = leng (mpw v) := le_antisymm (not_lt.mp fun r => L0 (A3 r).1) (not_lt.mp fun r => L0 (B3 r).1)
  have s1 : leng (P1 S k' u) < n := by
    rw [← e, (mo_rows hu), Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  have s2 : leng (P2 S k' u) < n := by
    rw [← e, (mo_rows hu), Skl.leng_app, Skl.leng_app, leng_Lb]
    exact lt_add_of_pos_of_le (pos_of (mo_fr1 hu _).2.2.2) (le_trans (le_add_self.trans le_add_self) (le_add_self.trans le_self_add))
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

end LogicUnity.CrossRepo.WeakBase.Bas
