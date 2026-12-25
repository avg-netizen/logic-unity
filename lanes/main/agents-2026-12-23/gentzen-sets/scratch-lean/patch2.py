s=open('mkred.py').read()
for n in ("fn_hdL","fn_hdI"):
    a="theorem "+n+" :"; assert s.count(a)==1; s=s.replace(a,"open Classical in\n"+a)
open('mkred.py','w').write(s)
s=open('red_r.txt').read()
def r(a,b,c=1):
    global s
    assert s.count(a)==c,(s.count(a),a); s=s.replace(a,b)
r("⟨H1, H2 ▸ t, by","⟨H1, by rw [H2]; exact t, by"); r("⟨H1, H2 ▸ t', by","⟨H1, by rw [H2]; exact t', by"); r("⟨H1, H2 ▸ cP, by","⟨H1, by rw [H2]; exact cP, by"); r("⟨H1, H2 ▸ c.ng, by","⟨H1, by rw [H2]; exact c.ng, by")
r("exact vk_lt (add_lt_add_of_lt_of_le l ((lt_succ_le _ _).mp ((lt_succ_le _ _).mpr (succ_le_of_lt' l))))","exact vk_lt (add_lt_add_of_lt_of_le l (by rcases zero_or_succ (fr C) with e | ⟨z, e⟩; exacts [absurd (e ▸ l) (not_lt_zero _), by rw [e] at l ⊢; exact add_le_add_left ((lt_succ_le _ _).mp l) 1]))")
i=s.index("    rcases hk with ⟨k, -⟩ | ⟨k, -⟩")
s=s[:i]+"""    rcases hk with ⟨c, -⟩ | ⟨c, -⟩
    · rw [if_pos c, if_pos c]
    · have c' : ¬ k = L 1 := by rw [c]; exact one_ne' (by norm_num)
      rw [if_neg c', if_neg c', if_pos c]
  refine ⟨?_, fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, o]; exact lt_vS (vn_dO e he).1, by rw [tb_L, tb_L, b], fun q => ?_⟩⟩
  · unfold StH; rw [H1, H2]; rcases hk with ⟨c, c'⟩ | ⟨c, c'⟩; exacts [.inr (.inl ⟨c, c', I⟩), .inr (.inr (.inl ⟨c, c', I⟩))]
  · refine (in_leaf (Z := Adf m _) (fun Y q => ?_) q).imp id fun c => ⟨?_, c⟩
    · by_cases c : Y = U
      · exact .inr (by rw [c, A])
      · exact .inl ⟨(n Y).mpr (.inr ⟨q, c⟩), r Y q c⟩
    · rw [H1]; rcases hk with ⟨c, -⟩ | ⟨c, -⟩ <;> (rw [c]; exact one_ne' (by norm_num))

/-- **The step at a leaf.** -/
theorem step_L {d : 𝔐.N} (h : Der d) (ρ m X : 𝔐.N) : StH false (sL d ρ) ∧ (¬ kd (sL d ρ) = L 0 → StC false (sL d ρ) m X (ch m (sL d ρ))) := by
  classical
  have H := hdr_L (d := d) (ρ := ρ)
  have n21 : ¬ (L 2 : 𝔐.N) = L 1 := one_ne' (by norm_num)
  rw [ch_L]
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ <;>
    simp only [hdL, chL, hd_dn, L_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, need_ax] at H ⊢ <;> norm_num [-ev_Or, -ev_An, -ev_Ex, -ev_Al, -ev_Es, -ev_As, -ev_El, -ev_Nl, -ev_Ne, -ev_Cm] at H ⊢
  · obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨T1, Y, T2, T3⟩ := ftl_spec (ax_true (ρ := ρ) h) (ax_short j s t u v)
    refine ⟨.inl ⟨H1, H2 ▸ T1, ?_⟩, fun c => absurd H1 c⟩
    rw [H2, T3]; exact in_L.mpr ⟨T3 ▸ T1.nfls, Y, by rw [need_ax]; exact T2, rfl⟩
  · obtain ⟨hi, -, he⟩ := der_or.mp h
    refine step_one H (.inr ⟨rfl, by rw [ev_Or]; exact dj_Or⟩) he (dO_or _ _ _ _) (dh_or _ _ _ _) (fun _ => need_or) ?_ fun _ _ _ => rfl
    rw [if_neg n21, ev_Or, sub_Or]; split_ifs <;> rfl
  · obtain ⟨-, he, hf⟩ := der_and.mp h
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    have o := (vn_dO e he).1
    have o' := (vn_dO f hf).1
    have l := lt_vS (vn_vs o o')
    have cd : Cj (ev ρ (An A B)) := by rw [ev_An]; exact cj_An
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact cd, by rw [H2]; exact in_prin (need_and.mpr (.inl rfl)) (.inl cd)⟩), fun _ => ?_⟩
    have nz : ¬ kd (sL (dAnd A B e f) ρ) = L 3 := by rw [H1]; exact one_ne' (by norm_num)
    by_cases m0 : m = 0
    · rw [if_pos m0]
      refine ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_and]; exact le_vLt (le_vs o o') l, by rw [tb_L, tb_L, dh_and]; exact le_max_left _ _, fun k => ?_⟩
      refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨nz, c⟩
      by_cases c : Y = A
      · right; rw [Adf, H1, H2, if_pos rfl, ev_An, sub_An, if_pos m0, c]
      · exact .inl ⟨need_and.mpr (.inr (.inl ⟨n, c⟩)), rfl⟩
    · rw [if_neg m0]
      refine ⟨gd_L.mpr hf, by rw [tO_L, tO_L, dO_and]; exact le_vLt (le_vs' o o') l, by rw [tb_L, tb_L, dh_and]; exact le_max_right _ _, fun k => ?_⟩
      refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨nz, c⟩
      by_cases c : Y = B
      · right; rw [Adf, H1, H2, if_pos rfl, ev_An, sub_An, if_neg m0, c]
      · exact .inl ⟨need_and.mpr (.inr (.inr ⟨n, c⟩)), rfl⟩
  · obtain ⟨-, ht, he⟩ := der_ex.mp h
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) ht
    refine step_one H (.inr ⟨rfl, by rw [ev_Ex]; exact dj_Ex⟩) he (dO_exi _ _ _) (dh_exi _ _ _) (fun _ => need_exi) ?_ fun _ _ _ => rfl
    rw [if_neg n21, ev_Ex, sub_Ex, ev_ins hv, hv, p1_cst]
  · obtain ⟨-, he, hA, fr⟩ := der_all.mp h
    refine step_one H (.inl ⟨rfl, by rw [ev_Al]; exact cj_Al⟩) he (dO_all _ _ _) (dh_all _ _ _) (fun _ => need_all) ?_ fun Y n c => ev_upd Y (fr Y n c)
    rw [if_pos rfl, ev_Al, sub_Al, ev_ins (by rw [ev_fv, get_same]), ev_upd A hA]
  · obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) (der_ind.mp h).2.1
    obtain ⟨c1, c2, c3, c4⟩ := chn_spec (ρ := ρ) (X := X) h v
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ?_⟩
    rw [hv, p1_cst]
    refine ⟨c1, by rw [tO_L]; exact c2, by rw [tb_L]; exact c3, fun k => .inl ?_⟩
    refine (c4 k).elim id fun c => in_L.mpr ⟨in_nfls c1 k, ins false t 0 A, need_ind.mpr (.inl rfl), by rw [c, ev_ins hv]⟩
  · obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨-, he, hf⟩ := der_cut.mp h
    have o := (vn_dO e he).1
    have o' := (vn_dO f hf).1
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨.inr rfl, gd_L.mpr he, gd_L.mpr hf⟩, ?_, ?_, fun k => .inl ?_⟩⟩
    · rw [tO_K, tO_L, tO_L, tO_L, dO_cut]; exact lt_vS (vn_vs o o')
    · rw [tb_K, tb_L, tb_L, tb_L, dh_cut, show rk' false (ev ρ C) = sh C from sh_ev _ _]
    · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
      · refine (in_leaf (Z := ev ρ C) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = C; exacts [.inr (by rw [c]), .inl ⟨need_cut.mpr (.inl ⟨m, c⟩), rfl⟩]
      · refine (in_leaf (Z := ng (ev ρ C)) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = ng C; exacts [.inr (by rw [c, ev_ng]), .inl ⟨need_cut.mpr (.inr ⟨m, c⟩), rfl⟩]
  · -- the axiom for sets: a true literal, or the premise C, ¬C
    obtain ⟨hs, ht, hY⟩ := der_xs.mp h
    by_cases c : Tru (ev ρ (Ne' s t))
    · rw [if_pos c] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
      exact ⟨.inl ⟨H1, by rw [H2]; exact c, by rw [H2]; exact in_L.mpr ⟨c.nfls, _, need_xs.mpr (.inl rfl), rfl⟩⟩, fun c => absurd H1 c⟩
    · rw [if_neg c] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
      have e : ev ρ s = ev ρ t := by
        obtain ⟨a, ha⟩ := ev_tm (ρ := ρ) hs; obtain ⟨b, hb⟩ := ev_tm (ρ := ρ) ht
        rw [ev_Ne, ha, hb, tru_Ne] at c; rw [ha, hb, not_not.mp c]
      refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_I.mpr ⟨cl_ev _ _ _ (w_El.mpr ⟨ht, hY⟩), by rw [sh_ev]; exact sh_lab (hd_nd _ _ _) (by norm_num)⟩, by rw [tO_I, tO_L, dO_xs]; exact vk_om _, by rw [tb_I]; exact zero_le, fun k => .inl ?_⟩⟩
      obtain ⟨k, c | c⟩ := in_I.mp k
      · exact in_L.mpr ⟨k, _, need_xs.mpr (.inr (.inr rfl)), c⟩
      · exact in_L.mpr ⟨k, _, need_xs.mpr (.inr (.inl rfl)), by rw [c, ev_El, ev_Nl, ng_El, e]⟩
  · obtain ⟨hf, he⟩ := der_me.mp h
    have k := cl_ev (ρ := ρ) _ _ _ hf
    refine step_one H (.inl ⟨rfl, by rw [ev_El] at k ⊢; exact cj_El k⟩) he (dO_me _ _ _) (dh_me _ _ _) (fun _ => need_me) ?_ fun _ _ _ => rfl
    rw [ev_El, ev_Cm, sub_El, ev_ins rfl]
  · obtain ⟨hf, he⟩ := der_nm.mp h
    have k := cl_ev (ρ := ρ) _ _ _ hf
    refine step_one H (.inr ⟨rfl, by rw [ev_Nl] at k ⊢; exact dj_Nl k⟩) he (dO_nm _ _ _) (dh_nm _ _ _) (fun _ => need_nm) ?_ fun _ _ _ => rfl
    rw [ev_Nl, ev_Cm, sub_Nl, ev_ng, ev_ins rfl]
  · -- ∃ for sets: the witness is the value of the set term
    obtain ⟨-, hT, he⟩ := der_es.mp h
    have k : Vs (ev ρ T) := by
      have := cl_ev (ρ := ρ) (El (cst 0) T) 0 0 (w_El.mpr ⟨tm_zero, hT⟩); rw [ev_El] at this; exact (w_El.mp this).2
    refine step_one H (.inr ⟨rfl, by rw [ev_Es]; exact dj_Es⟩) he (dO_es _ _ _) (dh_es _ _ _) (fun _ => need_es) ?_ fun _ _ _ => rfl
    rw [if_neg n21, ev_Es, sub_Es, ev_ins rfl, nrm_vs k]
  · -- ∀ for sets: the value m goes to this leaf only
    obtain ⟨-, he, hA, fr⟩ := der_as.mp h
    refine step_one H (.inl ⟨rfl, by rw [ev_As]; exact cj_As⟩) he (dO_as _ _ _) (dh_as _ _ _) (fun _ => need_as) ?_ fun Y n c => ev_upd Y (fr Y n c)
    rw [if_pos rfl, ev_As, sub_As, ev_ins (by rw [ev_fX, get_same]), ev_upd F hA]

/-! ### The step at every tree -/

/-- **The step**: the last rule of T is correct, and its premises are smaller; for both sorts of trees. -/
theorem step {s : Bool} : ∀ T : 𝔐.N, Gd s T → ∀ m X, StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T)) := by
  have K {s : Bool} (E : s = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → ∀ m X, StH s (sE U) ∧ (¬ kd (sE U) = L 0 → StC s (sE U) m X (ch m (sE U)))) :
      ∀ T : 𝔐.N, Gd s T → ∀ m X, StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T)) := by
    refine tree_ind3 (R := fun T m X => StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T))) (by gdd [(sig_StH _).ap1, fn_kd.app1, fn_ch.app2, sig_StC]) ?_ ?_ ?_ E ?_ ?_
    · rintro rfl d ρ h m X; exact step_L h ρ m X
    · rintro rfl C h c m X; exact step_I h c m X
    · rintro rfl C n h c c' m X; exact step_J h c c' m X
    · intro U h i m X; exact step_R h i m X
    · intro C U V c h h' i j m X; exact step_K c h h' i j m X
  refine K ?_
  rintro rfl U h b; exact step_E h b (K (s := false) (fun h => by cases h) U h)

/-- **The step for the empty end sequent**: in a lower tree with bound 0 and without a formula in the end sequent the last rule is a repetition. -/
theorem step_empty {T : 𝔐.N} (h : Gd true T) (e : ∀ X, ¬ In T X) (g : tb true T = 0) : Gd true (ch 0 T) ∧ (∀ X, ¬ In (ch 0 T) X) ∧ tb true (ch 0 T) = 0 ∧ vLt (tO (ch 0 T)) (tO T) := by
  have k : kd T = L 3 := by
    rcases (step T h 0 0).1 with h | h | h | h | h
    exacts [absurd h.2.2 (e _), absurd h.2.2 (e _), absurd h.2.2 (e _), h, absurd (show fr (pr T) < tb true T from h.2.2) (by rw [g]; exact not_lt_zero _)]
  have s X := (step T h 0 X).2 (by rw [k]; exact one_ne' (by norm_num))
  exact ⟨(s 0).1, fun X c => ((s X).2.2.2 c).elim (e X) fun c => c.1 k, le_antisymm (g ▸ (s 0).2.2.1) zero_le, (s 0).2.1⟩

/-! ### No derivation of the empty sequent -/

/-- **If no sequence of these notations descends, then no derivation of S has the empty end sequent**, in every model of RCA₀. -/
theorem s_of_gam (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n) ∧ Z1 (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n)) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  -- the lower tree at the start: `sE` over `sR` taken dh d times
  have gd : Gd false (sL d 0) := gd_L.mpr hd
  have r X := rn_spec (X := X) gd (lt_ve (vn_tO _ gd).1) (dh d)
  have b : tb false (Rn (sL d 0) (dh d)) = 0 := by have := rn_tb gd; rwa [tb_L] at this
  -- the sequence of the reductions
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (sE (Rn (sL d 0) (dh d)))
  have p (n : 𝔐.N) : ∀ X, Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0 := by
    refine strong2 (R := fun n X => Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0) (by gdd [(sig_gd _).ap1, sig_in.ap2, (fn_tb _).app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨gd_E.mpr ⟨(r 0).1, b⟩, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp ((r X).2.1.mp (in_E.mp k)); rw [h0] at m; exact mem_nil m, tb_E⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  have f : IsFun (relSet fun n y : 𝔐.N => y = tO (F n)) := ⟨relSet_mem (by rdd [fn_tO.app1, hF.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (n : 𝔐.N) : f.val n = tO (F n) := (mem_relSet (R := fun n y : 𝔐.N => y = tO (F n))).mp (f.pair_val n)
  refine w ⟨_, f, fun n => by rw [v]; exact (vn_tO _ (p n 0).1).1, fun n => ?_⟩
  rw [v, v, Fs]; exact (step_empty (p n 0).1 (fun X => (p n X).2.1) (p n 0).2.2).2.2.2
"""
open('red_r.txt','w').write(s)
