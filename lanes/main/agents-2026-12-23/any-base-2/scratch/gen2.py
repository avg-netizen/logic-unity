exec(open('gen.py').read().split('# ---------------- rows')[0])
U=rd('RoadWeakBaseUrdRead')
def cutout(s,a,b): return s[s.index(a):s.index(b)]
kid=cutout(U,'theorem kid_lt','/-! ### The blocks (U.5) -/')
kid=sub(kid,'theorem kid_lt (hA : Fr A) (hA\' : Fr A\')','theorem kid_lt (hA : Wt A) (hA\' : Wt A\') (nb : tak A\' (leng A) = A → leng A < leng A\' → ¬ Bad (nth A\' (leng A)))')
kid=sub(kid,"  obtain ⟨R0, e⟩ := at_end h","  have T := tak_eq hA hA' q.le h\n  obtain ⟨R0, e⟩ := at_end h")
kid=sub(kid,"    refine hA'.later (pos_of hA.2.2.2).ne' q f0 ?_\n","    refine nb T q ⟨f0, ?_⟩\n")
tk='''/-- If the renamed copy of A′ with R′ after it begins with that of A, and |A| ≤ |A′|, then A′ begins with A. -/
theorem tak_eq (hA : Wt A) (hA' : Wt A') (l : leng A ≤ leng A') (h : app (tup o W (trel c d A)) R = app (tup o W (trel c d A')) R') : tak A' (leng A) = A := by
  have e := tak_drp hA'.1 (leng A)
  have w : Wt (tak A' (leng A)) := ⟨ls_tak hA'.1 _, fun n hn => by have := hA'.2 n (hn.trans_le (leng_tak _ _).1); rwa [← e, nth_app1 hn] at this⟩
  have k : leng (tak A' (leng A)) = leng A := leng_tak_eq hA'.1 l
  rw [← e, trel, trel, tup, tup, act_app, act_app, app_as] at h
  exact (rel_inj hA w (up_inj (wt_rel hA c d) (wt_rel w c d) (app_inj (wt_up (wt_rel hA c d) o W).1 (wt_up (wt_rel w c d) o W).1 (by simp only [tup, trel, leng_act, k]) h).1)).symm
'''
blk=cutout(U,'/-- **U.5**. -/','/-- The rows of a kid that is named')
blk=sub(blk,"theorem blocks (hB : Ba L o) (hK : Ks d K) (hK' : Ks d' K') : ∀ w xs w' X X', ","theorem blocks (hB : Ba L o) (hK : Ks d K) (hK' : Ks d' K') : ∀ w xs w' X X', Nk d d' K K' w w' → ")
blk=sub(blk,"tdd [Skl.sig_scp.ap2,","tdd [(sig_nk d d' K K').ap2, Skl.sig_scp.ap2,")
blk=sub(blk,"fun w ih xs w' X X' hw hw'","fun w ih xs w' X X' hN hw hw'")
blk=sub(blk,"      have a := hK _ h; have a' := hK' _ h'\n","      have a := hK _ h; have a' := hK' _ h'\n      obtain ⟨N1, N2⟩ := hN 0 (Skl.zero_lt_leng w0) 0 (Skl.zero_lt_leng w0') (by rwa [Skl.nth_hd w0]) (by rwa [Skl.nth_hd w0'])\n      rw [Skl.nth_hd w0, Skl.nth_hd w0'] at N1 N2\n")
blk=sub(blk,"(kid_lt a' a hB","(kid_lt a' a N2 hB"); blk=sub(blk,"(kid_lt a a' hB","(kid_lt a a' N1 hB")
blk=blk.replace("a.1","a").replace("a'.1","a'")
blk=sub(blk,"ih _ (tl_lt w0) _ _ _ _ (scp_tl","ih _ (tl_lt w0) _ _ _ _ (hN.tl w0 w0') (scp_tl")
nk='''/-- Each kid is a tape of rows. -/
def Ks (d K : 𝔐.N) : Prop := ∀ i, i < d → Wt (nth K i)
/-- If a kid A of one word is a proper beginning of a kid A′ of the other, the row number |A| of A′ is not bad. -/
def Nk (d d' K K' w w' : 𝔐.N) : Prop := ∀ r, r < leng w → ∀ r', r' < leng w' → nth w r < d → nth w' r' < d' →
  (tak (nth K' (nth w' r')) (leng (nth K (nth w r))) = nth K (nth w r) → leng (nth K (nth w r)) < leng (nth K' (nth w' r')) → ¬ Bad (nth (nth K' (nth w' r')) (leng (nth K (nth w r))))) ∧
  (tak (nth K (nth w r)) (leng (nth K' (nth w' r'))) = nth K' (nth w' r') → leng (nth K' (nth w' r')) < leng (nth K (nth w r)) → ¬ Bad (nth (nth K (nth w r)) (leng (nth K' (nth w' r')))))
theorem sig_nk (d d' K K' : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Nk d d' K K' (v 0) (v 1) := by unfold Nk; rdd [sig_bad.ap1, fn_leng.app1, fn_nth.app2, fn_tak.app2]
theorem Nk.tl (h : Nk d d' K K' w w') (w0 : w ≠ 0) (w0' : w' ≠ 0) : Nk d d' K K' (tl w) (tl w') := fun r hr r' hr' => by
  have := h (r + 1) ((Skl.succ_lt_leng w0).mpr hr) (r' + 1) ((Skl.succ_lt_leng w0').mpr hr')
  rwa [Skl.nth_tl w0, Skl.nth_tl w0'] at this
'''
s=ren(rd('RoadWeakBaseBasRead'))
s=s[s.index('universe u'):]
s=re.sub(r'\b(hP)\.2\.2\.2',r'\1.2.2',s); s=re.sub(r'(\(mo_fr[12] (?:\(S := S\) )?\w+ \w+\))\.2\.2\.2',r'\1.2.2',s)
s=sub(s,'(gd_Lb ((mo_fr1 h k)).1 ((mo_fr2 h k)).1 (slo_ge _) k).1','(gt_Lb ((mo_fr1 h k)).1 ((mo_fr2 h k)).1 (slo_ge _) k).1.1')
s=s.replace("variable {a b c d e i j k l m n o p q r w x y z t K L P Q U V W X Y Z xs i' k' d' w' A A' K' L' P' Q' R R' X' : 𝔐.N}","variable {a b c d e i j k l m n o p q r w x y z t K L M P Q U V W X Y Z xs i' k' d' w' A A' K' L' P' Q' R R' X' : 𝔐.N}")
s=sub(s,'(hQ : Fr Q) (hQ\' : Fr Q\') (hj','(hQ : Wt Q) (hQ\' : Wt Q\') (hj')
s=sub(s,'hQ.1 hQ\'.1 (app_cl (app_cl h))','hQ hQ\' (app_cl (app_cl h))')
s=sub(s,'exact fr_RR _ (h.leg.2.2.1 i hi) k\n','exact (fr_RR _ (h.leg.2.2.1 i hi) k).1\n')
# U.5 before the raises
s=sub(s,'/-- The raises in front of a source, left out. -/','/-! ### The blocks (U.5), with the condition on bad rows as a hypothesis -/\n\n'+tk+kid+nk+blk+'\n/-! ### Moves -/\n\n/-- The raises in front of a source, left out. -/')
nb='''/-- Below M: if R_c(a) is a proper beginning of R_{c'}(a'), the next row of R_{c'}(a') is not bad. Proved for all M in `nb_all`. -/
def NB (S : Base 𝔐) (M : 𝔐.N) : Prop := ∀ c a c' a', Leg a → Leg a' → leng (RR S c a) < M → tak (RR S c' a') (leng (RR S c a)) = RR S c a → leng (RR S c a) < leng (RR S c' a') → ¬ Bad (nth (RR S c' a') (leng (RR S c a)))
theorem mo_kid (h : Mo m) (k : 𝔐.N) (hr : r < leng (mpw m)) (c : nth (mpw m) r < leng (mpk m)) : leng (nth (Rl S k (mpk m)) (nth (mpw m) r)) < leng (RR S k m) := by
  rw [(mo_rows h), Skl.leng_app, Skl.leng_app]
  exact lt_of_lt_of_le (by rw [Bk, blk]; exact kid_short (mo_ba (S := S) h k) (K := Rl S k (mpk m)) (mpw m) 0 r hr c) (le_add_self.trans le_add_self : leng (Bk S k m) ≤ _)
theorem mo_nk (N : NB S M) (hm : Mo m) (hn : Mo n) (lm : leng (RR S k m) ≤ M) (ln : leng (RR S l n) ≤ M) : Nk (leng (mpk m)) (leng (mpk n)) (Rl S k (mpk m)) (Rl S l (mpk n)) (mpw m) (mpw n) := fun r hr r' hr' c c' => by
  have a := (mo_kid (S := S) hm k hr c).trans_le lm; have b := (mo_kid (S := S) hn l hr' c').trans_le ln
  rw [nth_Rl _ _ _ c] at a ⊢; rw [nth_Rl _ _ _ c'] at b ⊢
  exact ⟨N _ _ _ _ (hm.leg.2.2.1 _ c) (hn.leg.2.2.1 _ c') a, N _ _ _ _ (hn.leg.2.2.1 _ c') (hm.leg.2.2.1 _ c) b⟩
'''
s=sub(s,'/-- Two moves on one tape, with equal first pieces',nb+'/-- Two moves on one tape, with equal first pieces')
s=sub(s,'theorem move_eq (hm : Mo m) (hn : Mo n)','theorem move_eq (N : NB S M) (hm : Mo m) (hn : Mo n) (lm : leng (RR S k m) ≤ M) (ln : leng (RR S l n) ≤ M)')
s=sub(s,'piece_eq (mo_fr1 hm k) (mo_fr2 hm k) (mo_fr2 hn l)','piece_eq (mo_fr1 hm k) (mo_fr2 hm k).1 (mo_fr2 hn l).1')
s=sub(s,'(mo_ks hn l) _ 0 _ _ _ s1','(mo_ks hn l) _ 0 _ _ _ (mo_nk N hm hn lm ln) s1')
s=sub(s,'theorem no_other_n : ∀ n z','theorem no_other_n (N : NB S M) : ∀ n z')
s=sub(s,'''(fst (snd (snd (snd (snd (snd z)))))) ) → False := by''','''(fst (snd (snd (snd (snd (snd z)))))) ) → leng (RR S (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z))))))) ≤ M → False := by''')
s=sub(s,'(h3 : n\' < leng (RR S c m)) : False','(h3 : n\' < leng (RR S c m)) (h4 : leng (RR S c m) ≤ M) : False')
s=sub(s,'exact this h h1 h2 h3\n','exact this h h1 h2 h3 h4\n')
s=sub(s,'rintro ⟨hp, hq, hm, hY, E⟩ h1 h2 h3\n','rintro ⟨hp, hq, hm, hY, E⟩ h1 h2 h3 h4\n')
s=sub(s,"rfl g (lu.trans h3)\n","rfl g (lu.trans h3) h4\n")
s=sub(s,"move_eq hm hu hY hY1 E'.symm g","move_eq N hm hu h4 (by rw [← e, h1]; exact h3.le.trans h4) hY hY1 E'.symm g")
s=sub(s,"rfl g (by rw [← e, h1]; exact h2)\n","rfl g (by rw [← e, h1]; exact h2) (by rw [← e, h1]; exact h3.le.trans h4)\n")
s=sub(s,'theorem no_other (h : Beg S l p q X c m Y)','theorem no_other (N : NB S M) (h : Beg S l p q X c m Y) (hM : leng (RR S c m) ≤ M)')
s=sub(s,'no_other_n (S := S) (leng','no_other_n N (leng'); s=sub(s,'exact this h trivial a b\n','exact this h trivial a b hM\n')
main='''/-- **B.2 (ii)**: if R_c(a) is a proper beginning of R_{c'}(a'), the next row of R_{c'}(a') is not bad. The statement is Π⁰₁, by induction on |R_c(a)|. -/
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
'''
s=sub(s,'/-- The bases of two moves with the same rows have the same length. -/',main+'/-- The bases of two moves with the same rows have the same length. -/')
s=sub(s,'refine no_other (l := k) (p := mp1 m)','refine no_other (nb_all S _) (l := k) (p := mp1 m)')
s=sub(s,'hn, .inl rfl, ?_⟩ ⟨a, ?_⟩\n','hn, .inl rfl, ?_⟩ le_rfl ⟨a, ?_⟩\n')
s=sub(s,'move_eq hu hv (.inl rfl)','move_eq (nb_all S _) hu hv le_rfl (by rw [h]) (.inl rfl)')
s=sub(s,'move_eq hv hu (.inl rfl)','move_eq (nb_all S _) hv hu le_rfl (by rw [h]) (.inl rfl)')
head='''import RoadWeakBaseBatRow

/-!
# WEAK BASE, tapes over any base step without a condition on the rows, part 2: unique reading, in every model of RCA₀

* `Nk`, `kid_lt`, `blocks`: U.5 for words whose kids satisfy: if a kid A is a proper beginning of a kid A′, the row number |A| of A′ is not bad.
* **`nb_all`** (B.2, B.3): this holds for the rows of legal sources, over each base step S. The induction is on the length of the shorter tape, for a Π⁰₁ statement.
* **`unique_reading`**: p, q legal and R_k(p) = R_l(q) over one step S give p⟨k⟩ = q⟨l⟩.

The other proofs are those of `RoadWeakBaseUrdRead` and `RoadWeakBaseBasRead`.
-/

'''
open('RoadWeakBaseBatRead.lean','w').write(head+s)
