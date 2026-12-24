import LogicUnity.CrossRepo.RoadWeakBaseSklApp

/-!
# WEAK BASE, finite objects: the words of notations and of sums, in every model of RCA₀ (section 8, fourth part)

Finite proof, section 8: (JOIN), (RAISE), (PW), (S2), (DIG), (S4), for the words of `RoadWeakBaseFinCanon`.
* `Wl w`: w is a list; `Pu w`: w is pure (letter number k is 0, or ≥ 3 and < 3 + k).
* **(JOIN)** `cf_join`, `sm_join`, `pu_join`; the first two for all words read at any d, with the second word scoped at d. **(RAISE)** `raise_spec`.
* (N5) `cps_spec`: k + 1 copies of a word with the notation ω^e have ω^e·(k+1). **(PW)** `pwW_spec`: `cf (rd 3 (pwW x)) = x` for x in normal form.
* **(S2)** `sm_dig`. **(S4)** `sadd_first`: a sorted sum is its first term ⊕ the rest.
* **(DIG) with (S4)**: `digs_spec`, and **`sm_digs`**, the form that (8b) uses: `sm E (rd (leng E) (digs (leng E) i s)) = s` for a sorted sum s whose atom number k is the entry number i + k of E.
All inductions are for Π⁰₁ formulas.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Skl
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {q p i j s t t' x x' y E w w' d Z a b c e f k r u v z : 𝔐.N}

/-! ### Lists -/

/-- w is a list: it is built by `cons` from 0. -/
def Wl (w : 𝔐.N) : Prop := app w 0 = w
theorem sig_wl : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Wl (v 0) := by unfold Wl; rdd [fn_app.app2]
@[simp] theorem wl_nil : Wl (0 : 𝔐.N) := app_nil _
@[simp] theorem wl_cons : Wl (cons a w) ↔ Wl w := by unfold Wl; rw [app_cons, cons_inj]; simp
theorem Wl.eq (h : Wl w) (w0 : w ≠ 0) : w = cons (hd w) (tl w) ∧ Wl (tl w) := by
  have e : w = cons (hd w) (app (tl w) 0) := by rw [← app_ne w0]; exact h.symm
  have k : tl w = app (tl w) 0 := by conv_lhs => rw [e, tl_cons]
  exact ⟨by rw [← k] at e; exact e, k.symm⟩
theorem wl_app (h : Wl z) (w : 𝔐.N) : Wl (app w z) := by
  refine strong1 (R := fun w => Wl (app w z)) (by rdd [sig_wl.ap1, fn_app.app2]) (fun w ih => ?_) w
  by_cases w0 : w = 0
  · rwa [w0, app_nil]
  · rw [app_ne w0, wl_cons]; exact ih _ (tl_lt w0)
theorem nth_app1 (h : k < leng w) (z : 𝔐.N) : nth (app w z) k = nth w k := by
  refine strong2 (R := fun w k => k < leng w → nth (app w z) k = nth w k) (by rdd [fn_leng.app1, fn_nth.app2, fn_app.app2]) (fun w ih k h => ?_) w k h
  by_cases w0 : w = 0
  · rw [w0, leng_nil] at h; exact absurd h _root_.zero_le.not_gt
  · by_cases k0 : k = 0
    · rw [k0, app_ne w0, nth_zero, nth_hd w0]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨_, (pd_add k0).symm⟩
      rw [app_ne w0, nth_succ, nth_tl w0]; exact ih _ (tl_lt w0) _ ((succ_lt_leng w0).mp h)
theorem nth_app2 (w z r : 𝔐.N) : nth (app w z) (leng w + r) = nth z r := by
  refine strong1 (R := fun w => nth (app w z) (leng w + r) = nth z r) (by rdd [fn_leng.app1, fn_nth.app2, fn_app.app2]) (fun w ih => ?_) w
  by_cases w0 : w = 0
  · rw [w0, app_nil, leng_nil, _root_.zero_add]
  · rw [app_ne w0, leng_ne w0, show leng (tl w) + 1 + r = leng (tl w) + r + 1 by ac_rfl, nth_succ]; exact ih _ (tl_lt w0)
/-- A function on the letters, applied to a list. -/
theorem map_spec {A g : 𝔐.N → 𝔐.N} (hA : Fn fun v : Fin 1 → 𝔐.N => A (v 0)) (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (h0 : A 0 = 0) (h1 : ∀ a w, A (cons a w) = cons (g a) (A w)) (h : Wl w) :
    Wl (A w) ∧ leng (A w) = leng w ∧ ∀ k, k < leng w → nth (A w) k = g (nth w k) := by
  refine strong1 (R := fun w => Wl w → Wl (A w) ∧ leng (A w) = leng w ∧ ∀ k, k < leng w → nth (A w) k = g (nth w k)) (by rdd [sig_wl.ap1, fn_leng.app1, fn_nth.app2, hA.app1, hg.app1]) (fun w ih h => ?_) w h
  by_cases w0 : w = 0
  · rw [w0, h0]; exact ⟨wl_nil, rfl, fun k h => by rw [leng_nil] at h; exact absurd h _root_.zero_le.not_gt⟩
  · obtain ⟨e, h'⟩ := h.eq w0
    obtain ⟨a, b, c⟩ := ih _ (tl_lt w0) h'
    have E : A w = cons (g (hd w)) (A (tl w)) := by conv_lhs => rw [e, h1]
    refine ⟨by rwa [E, wl_cons], by rw [E, leng_cons, b, leng_ne w0], fun k l => ?_⟩
    by_cases k0 : k = 0
    · rw [k0, E, nth_zero, nth_hd w0]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨_, (pd_add k0).symm⟩
      rw [E, nth_succ, nth_tl w0]; exact c _ ((succ_lt_leng w0).mp l)

/-! ### (JOIN) -/

open Classical in
/-- The letters ≥ d raised by n. -/
noncomputable def lsh (d n q : 𝔐.N) : 𝔐.N := if q < d then q else q + n
theorem fn_lsh (d n : 𝔐.N) : Fn fun v : Fin 1 → 𝔐.N => lsh d n (v 0) := by unfold lsh; rdd
theorem wsh_spec (d n : 𝔐.N) (h : Wl w) : Wl (wsh d n w) ∧ leng (wsh d n w) = leng w ∧ ∀ k, k < leng w → nth (wsh d n w) k = lsh d n (nth w k) :=
  map_spec (A := wsh d n) (g := lsh d n) (by rdd [fn_wsh.app3]) (fn_lsh d n) (wsh_nil _ _) (fun _ _ => wsh_cons _ _ _ _) h
theorem lsh_let (d n p : 𝔐.N) : Let (lsh d n) d (d + n) p := by
  unfold Let lsh; rcases lt_or_ge p d with h | h
  · rw [if_pos h]; exact .inl ⟨h, h.trans_le le_self_add⟩
  · rw [if_neg h.not_gt]; exact .inr ⟨h, by ac_rfl⟩
theorem sk_wsh (h : Wl z) (d n : 𝔐.N) : sk (fn_lsh d n) (rd d z) = sk fn_ident (rd (d + n) (wsh d n z)) :=
  sk_rd (fn_lsh d n) (wsh_spec d n h).2.1 fun k l => ⟨(wsh_spec d n h).2.2 k l, lsh_let _ _ _⟩
theorem scp_wsh (h : Wl z) (s : Scp d z) (n : 𝔐.N) : Scp (d + n) (wsh d n z) := fun k l => by
  rw [(wsh_spec d n h).2.1] at l; rw [(wsh_spec d n h).2.2 k l, lsh]; split_ifs with c
  · exact c.trans_le (le_self_add.trans le_self_add)
  · rw [show d + n + k = d + k + n by ac_rfl]; exact add_lt_add_left (s k l) n
theorem oc_wsh (h : Wl z) (s : Scp d z) (n : 𝔐.N) (o : Oc q (rd (d + n) (wsh d n z))) : q < d := by
  have a := oc_rd_lt (scp_wsh h s n) o
  obtain ⟨k, l, rfl⟩ := oc_rd o
  rw [(wsh_spec d n h).2.1] at l; rw [(wsh_spec d n h).2.2 k l, lsh] at a ⊢; split_ifs at a ⊢ with c
  · exact c
  · exact absurd (lt_of_add_lt_add_right a) c
/-- The word `wjoin d w z` is read by an append. -/
theorem rd_join (w0 : w ≠ 0) (h : Wl z) (s : Scp d z) : rd d (wjoin d w z) = sap (rd d w) (rd (d + leng w) (wsh d (leng w) z)) := rd_app w0 _ fun _ => oc_wsh h s _
/-- **(JOIN)** for cnf. -/
theorem cf_join (h : Wl z) (s : Scp d z) (w : 𝔐.N) : cf (rd d (wjoin d w z)) = ad (cf (rd d w)) (cf (rd d z)) := by
  have e : cf (rd (d + leng w) (wsh d (leng w) z)) = cf (rd d z) := (cf_sk _ _ (ws_rd _ _) (ws_rd _ _) (sk_wsh h d (leng w))).symm
  by_cases w0 : w = 0
  · subst w0; rw [leng_nil, _root_.add_zero] at e; rw [wjoin, app_nil, leng_nil, e, rd_nil, cf_nil, ad_zero]
  · rw [rd_join w0 h s, cf_sap (ws_rd _ _), e]
/-- **(JOIN)** for sums. -/
theorem sm_join (h : Wl z) (s : Scp d z) (E w : 𝔐.N) : sm E (rd d (wjoin d w z)) = sadd (sm E (rd d w)) (sm E (rd d z)) := by
  have e : sm E (rd (d + leng w) (wsh d (leng w) z)) = sm E (rd d z) := by
    refine (sm_sk (ws_rd _ _) (ws_rd _ _) ?_).symm
    rw [← sk_wsh h, sk_fix (fn_lsh d (leng w)) (ws_rd _ _) fun q o => if_pos (oc_rd_lt s o)]
  by_cases w0 : w = 0
  · subst w0; rw [leng_nil, _root_.add_zero] at e; rw [wjoin, app_nil, leng_nil, e, rd_nil, sm_nil, nil_sadd]
  · rw [rd_join w0 h s, sm_sap (ws_rd _ _), e]
theorem wl_join (h : Wl z) (d w : 𝔐.N) : Wl (wjoin d w z) := wl_app (wsh_spec _ _ h).1 _
/-- The letters of `wjoin d w z`. -/
theorem nth_join (h : Wl z) (d w : 𝔐.N) (l : k < leng (wjoin d w z)) : (k < leng w ∧ nth (wjoin d w z) k = nth w k) ∨ ∃ r, r < leng z ∧ k = leng w + r ∧ nth (wjoin d w z) k = lsh d (leng w) (nth z r) := by
  rcases lt_or_ge k (leng w) with c | c
  · exact .inl ⟨c, nth_app1 c _⟩
  · obtain ⟨r, rfl⟩ := exists_add_of_le c
    rw [wjoin, leng_app, (wsh_spec _ _ h).2.1] at l
    have l' := lt_of_add_lt_add_left l
    exact .inr ⟨r, l', rfl, by rw [wjoin, nth_app2, (wsh_spec _ _ h).2.2 r l']⟩
theorem scp_join (h : Wl z) (s : Scp d w) (s' : Scp d z) : Scp d (wjoin d w z) := fun k l => by
  rcases nth_join h d w l with ⟨a, e⟩ | ⟨r, a, rfl, e⟩
  · rw [e]; exact s k a
  · rw [e, lsh]; split_ifs with c
    · exact c.trans_le le_self_add
    · rw [show d + (leng w + r) = d + r + leng w by ac_rfl]; exact add_lt_add_left (s' r a) _

/-! ### Pure words, (RAISE) and (PW) -/

/-- w is pure. -/
def Pu (w : 𝔐.N) : Prop := Wl w ∧ Scp thr w ∧ ∀ k, k < leng w → nth w k = 0 ∨ thr ≤ nth w k
theorem sig_pu : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pu (v 0) := by unfold Pu; rdd [sig_wl.ap1, sig_scp.ap2, fn_leng.app1, fn_nth.app2]
theorem thr_pos : (0 : 𝔐.N) < thr := lt_of_le_of_ne _root_.zero_le (succ_ne_zero _).symm
theorem not_lt_nil (h : k < leng (0 : 𝔐.N)) : False := by rw [leng_nil] at h; exact _root_.zero_le.not_gt h
theorem pu_nil : Pu (0 : 𝔐.N) := ⟨wl_nil, fun _ h => (not_lt_nil h).elim, fun _ h => (not_lt_nil h).elim⟩
theorem pu_join (h : Pu u) (h' : Pu v) : Pu (wjoin thr u v) := by
  refine ⟨wl_join h'.1 _ _, scp_join h'.1 h.2.1 h'.2.1, fun k l => ?_⟩
  rcases nth_join h'.1 thr u l with ⟨a, e⟩ | ⟨r, a, rfl, e⟩
  · rw [e]; exact h.2.2 k a
  · rw [e, lsh]; split_ifs with c
    · exact (h'.2.2 r a).imp_right fun c' => absurd c c'.not_gt
    · exact .inr ((not_lt.mp c).trans le_self_add)

open Classical in
/-- The change of the letters in `whi`. -/
noncomputable def lhi (q : 𝔐.N) : 𝔐.N := if q = 0 then thr else thr + 1 + mns q thr
theorem fn_lhi : Fn fun v : Fin 1 → 𝔐.N => lhi (v 0) := by unfold lhi; rdd [fn_mns.app2]
theorem whi_spec (h : Wl w) : Wl (whi w) ∧ leng (whi w) = leng w ∧ ∀ k, k < leng w → nth (whi w) k = lhi (nth w k) :=
  map_spec (A := whi) (g := lhi) (by rdd [fn_whi.app1]) fn_lhi whi_nil (fun _ _ => whi_cons _ _) h
open Classical in
/-- The change of the letters in `wtg`. -/
noncomputable def ltg (d q : 𝔐.N) : 𝔐.N := if q < thr then d else d + 1 + mns q thr
theorem fn_ltg (d : 𝔐.N) : Fn fun v : Fin 1 → 𝔐.N => ltg d (v 0) := by unfold ltg; rdd [fn_mns.app2]
theorem wtg_spec (d : 𝔐.N) (h : Wl w) : Wl (wtg d w) ∧ leng (wtg d w) = leng w ∧ ∀ k, k < leng w → nth (wtg d w) k = ltg d (nth w k) :=
  map_spec (A := wtg d) (g := ltg d) (by rdd [fn_wtg.app2]) (fn_ltg d) (wtg_nil _) (fun _ _ => wtg_cons _ _ _) h
theorem lhi_eq (h : p = 0 ∨ thr ≤ p) : lhi p = ltg thr p := by
  unfold lhi ltg; rcases h with h | h
  · rw [if_pos h, if_pos (by rw [h]; exact thr_pos)]
  · rw [if_neg (thr_pos.trans_le h).ne', if_neg h.not_gt]
theorem ltg_let (d p : 𝔐.N) : Let (ltg d) thr (d + 1) p := by
  unfold Let ltg; rcases lt_or_ge p thr with h | h
  · rw [if_pos h]; exact .inl ⟨h, lt_succ_self _⟩
  · rw [if_neg h.not_gt]; refine .inr ⟨h, ?_⟩
    conv_rhs => rw [← mns_add h]
    ac_rfl
theorem le_ltg (d p : 𝔐.N) : d ≤ ltg d p := by unfold ltg; split_ifs; exacts [le_rfl, le_self_add.trans le_self_add]
theorem ltg_lt (h : p < thr + k) (d : 𝔐.N) : ltg d p < d + 1 + k := by
  unfold ltg; split_ifs with c
  · exact (lt_succ_self d).trans_le le_self_add
  · rw [← mns_add (not_lt.mp c)] at h; exact add_lt_add_right (lt_of_add_lt_add_left h) _
/-- A word w′ with the letters `ltg d p`, p in the pure word w: its reading at d + 1 has the notation of w, and only the base letter d. -/
theorem tag_spec (h : Pu w) (l : leng w' = leng w) (e : ∀ k, k < leng w → nth w' k = ltg d (nth w k)) :
    Scp (d + 1) w' ∧ On d (rd (d + 1) w') ∧ cf (rd (d + 1) w') = cf (rd thr w) := by
  have s : Scp (d + 1) w' := fun k lk => by rw [l] at lk; rw [e k lk]; exact ltg_lt (h.2.1 k lk) d
  refine ⟨s, (on_iff (ws_rd _ _)).mpr fun q o => ?_, (cf_sk (fn_ltg d) _ (ws_rd _ _) (ws_rd _ _) (sk_rd (fn_ltg d) l fun k lk => ⟨e k lk, ltg_let _ _⟩)).symm⟩
  have a := (lt_succ_le _ _).mp (oc_rd_lt s o)
  obtain ⟨k, lk, rfl⟩ := oc_rd o
  rw [l] at lk; rw [e k lk] at a ⊢; exact le_antisymm a (le_ltg _ _)
/-- **(RAISE)** -/
theorem raise_spec (h : Pu u) : Pu (cons 0 (whi u)) ∧ cf (rd thr (cons 0 (whi u))) = om (cf (rd thr u)) 0 0 := by
  obtain ⟨a, b, c⟩ := whi_spec h.1
  have c' (k : 𝔐.N) (l : k < leng u) : nth (whi u) k = ltg thr (nth u k) := (c k l).trans (lhi_eq (h.2.2 k l))
  obtain ⟨s, o, e⟩ := tag_spec h b c'
  have key (k : 𝔐.N) (l : k < leng (cons 0 (whi u))) : nth (cons 0 (whi u)) k = 0 ∨ thr ≤ nth (cons 0 (whi u)) k ∧ nth (cons 0 (whi u)) k < thr + k := by
    by_cases k0 : k = 0
    · rw [k0, nth_zero]; exact .inl rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨_, (pd_add k0).symm⟩
      have l' : j < leng (whi u) := by rw [leng_cons] at l; exact lt_of_add_lt_add_right l
      rw [nth_succ]; refine .inr ⟨by rw [c' j (b ▸ l')]; exact le_ltg _ _, ?_⟩
      rw [show (thr : 𝔐.N) + (j + 1) = thr + 1 + j by ac_rfl]; exact s j l'
  refine ⟨⟨wl_cons.mpr a, fun k l => ?_, fun k l => (key k l).imp_right And.left⟩, ?_⟩
  · rcases key k l with e | e
    · rw [e]; exact thr_pos.trans_le le_self_add
    · exact e.2
  · rw [rd_cons, cf_proc (ws_rd _ _) o, cf_say, e]
    exact congrArg Subtype.val (NT.one_mw ⟨_, nf_cf (rd thr u)⟩)

theorem ins_nil (e k : 𝔐.N) : ins e k 0 = om e k 0 := if_pos rfl
theorem ins_same (e k n r : 𝔐.N) : ins e k (om e n r) = om e (k + n + 1) r := by rw [ins, if_neg (om_ne _ _ _), ex_om, cN_refl, sel_eq, co_om, re_om]
theorem ins_top (h : Below e r) : ins e k r = om e k r := by
  rcases h with rfl | h
  · exact ins_nil _ _
  · by_cases r0 : r = 0
    · rw [r0]; exact ins_nil _ _
    · rw [ins, if_neg r0, cN_swap, h]; rfl
/-- **(N5)** for words: k + 1 copies. -/
theorem cps_spec (h : Pu w) (hw : cf (rd thr w) = om e 0 0) (k : 𝔐.N) : Pu (cps w (k + 1)) ∧ cf (rd thr (cps w (k + 1))) = om e k 0 := by
  refine pi_induction (P := fun k => Pu (cps w (k + 1)) ∧ cf (rd thr (cps w (k + 1))) = om e k 0) (Sig0.pi1 (by rdd [sig_pu.ap1, fn_cps.app2, fn_cf.app1, fn_rd.app2, Fn.om])) ?_ (fun k ih => ?_) k
  · rw [cps_succ, cps_zero]; exact ⟨pu_join pu_nil h, by rw [cf_join h.1 h.2.1, rd_nil, cf_nil, ad_zero, hw]⟩
  · rw [cps_succ]; exact ⟨pu_join ih.1 h, by rw [cf_join h.1 h.2.1, ih.2, hw, ad_om, ad_zero, ins_same, _root_.add_zero]⟩
/-- **(PW)**: the word of a notation is pure and has this notation. -/
theorem pwW_spec (h : NF x) : Pu (pwW x) ∧ cf (rd thr (pwW x)) = x := by
  refine strong1 (R := fun x => NF x → Pu (pwW x) ∧ cf (rd thr (pwW x)) = x) (by rdd [sig_pu.ap1, sig_nf.ap1, fn_pwW.app1, fn_cf.app1, fn_rd.app2]) (fun x ih h => ?_) x h
  by_cases x0 : x = 0
  · rw [x0, pwW_zero, rd_nil, cf_nil]; exact ⟨pu_nil, rfl⟩
  obtain ⟨e, he, hr, hb⟩ := (nf_iff.mp h).resolve_left x0
  obtain ⟨a1, a2⟩ := ih _ (ex_lt x0) he
  obtain ⟨b1, b2⟩ := ih _ (re_lt x0) hr
  obtain ⟨c1, c2⟩ := raise_spec a1
  rw [a2] at c2
  obtain ⟨d1, d2⟩ := cps_spec c1 c2 (co x)
  rw [e, pwW_om, ← e]
  refine ⟨pu_join d1 b1, ?_⟩
  rw [cf_join b1.1 b1.2.1, d2, b2, ad_om, ad_zero, ins_top hb, ← e]

/-! ### (S2), (DIG), (S4) -/

/-- **(S2)** -/
theorem sm_dig (h : NF f) (hk : k < leng E) (d : 𝔐.N) : sm E (rd d (dig d k f)) = tm (nth E k + 1) f 0 := by
  obtain ⟨a, b⟩ := pwW_spec h
  obtain ⟨-, w2, w3⟩ := wtg_spec d a.1
  obtain ⟨-, o, e⟩ := tag_spec a w2 w3
  rw [dig, rd_cons, sm_proc (ws_rd _ _) o, e, b, sm_say, if_pos hk]
  by_cases f0 : f = 0
  · rw [f0, smul_zero']
  · rw [smul_pos f0, ad_zero]
theorem dig_spec (h : NF f) (hk : k < d) : Wl (dig d k f) ∧ Scp d (dig d k f) := by
  obtain ⟨a, b⟩ := pwW_spec h
  obtain ⟨w1, w2, w3⟩ := wtg_spec d a.1
  obtain ⟨s, -, -⟩ := tag_spec a w2 w3
  refine ⟨wl_cons.mpr w1, fun j l => ?_⟩
  by_cases j0 : j = 0
  · rw [j0, dig, nth_zero, _root_.add_zero]; exact hk
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨_, (pd_add j0).symm⟩
    rw [dig, leng_cons] at l
    rw [dig, nth_succ, show d + (j + 1) = d + 1 + j by ac_rfl]; exact s j (lt_of_add_lt_add_right l)
/-- **(S4)**: a sorted sum is its first term ⊕ the rest. -/
theorem sadd_first {o e s : 𝔐.N} (h : Go (tm o e s)) : sadd (tm o e 0) s = tm o e s := by
  by_cases s0 : s = 0
  · rw [s0, sadd_nil]
  · have k := (h.ne (tm_ne _ _ _)).2.1
    rw [tl_tm] at k
    have k := k.resolve_left s0
    rw [ST_swap, ST_congr (x' := tm o e 0) (y' := s) (by simp [tm]) rfl] at k
    rw [sadd_cons s0, son_tm]; revert k
    cases ST cE (tm o e 0) s <;> simp
/-- **(DIG) with (S4)**, together with the form of the word. -/
theorem digs_spec (hd' : d ≤ leng E) (h : Go s) (l : i + leng s ≤ d) (a : ∀ k, k < leng s → hd (nth s k) = nth E (i + k) + 1) :
    (Wl (digs d i s) ∧ Scp d (digs d i s)) ∧ sm E (rd d (digs d i s)) = s := by
  refine strong2 (R := fun s i => Go s → i + leng s ≤ d → (∀ k, k < leng s → hd (nth s k) = nth E (i + k) + 1) → (Wl (digs d i s) ∧ Scp d (digs d i s)) ∧ sm E (rd d (digs d i s)) = s)
    (by tdd [sig_go.ap1, sig_wl.ap1, sig_scp.ap2, fn_leng.app1, fn_nth.app2, fn_digs.app3, fn_sm.app2, fn_rd.app2]) (fun s ih i h l a => ?_) s i h l a
  by_cases s0 : s = 0
  · rw [s0, digs_nil, rd_nil, sm_nil]; exact ⟨⟨wl_nil, fun _ h => (not_lt_nil h).elim⟩, rfl⟩
  have e := h.eq s0
  obtain ⟨hx, -, ht⟩ := h.ne s0
  have l' : i + 1 + leng (tl s) ≤ d := by rwa [leng_ne s0, show i + (leng (tl s) + 1) = i + 1 + leng (tl s) by ac_rfl] at l
  have id : i < d := (lt_succ_self i).trans_le (le_self_add.trans l')
  obtain ⟨⟨a1, a2⟩, a3⟩ := ih _ (tl_lt s0) (i + 1) ht l' fun k lk => by
    rw [← nth_tl s0, a _ ((succ_lt_leng s0).mpr lk), show i + (k + 1) = i + 1 + k by ac_rfl]
  have o : op s = nth E i + 1 := by
    have := a 0 (zero_lt_leng s0); rwa [nth_hd s0, _root_.add_zero] at this
  obtain ⟨b1, b2⟩ := dig_spec hx id
  have D : digs d i s = wjoin d (dig d i (xp s)) (digs d (i + 1) (tl s)) := by conv_lhs => rw [e, digs_tm]
  rw [D]
  refine ⟨⟨wl_join a1 _ _, scp_join a1 b2 a2⟩, ?_⟩
  rw [sm_join a1 a2, sm_dig hx (id.trans_le hd'), a3, ← o, sadd_first (e ▸ h), ← e]
/-- **(DIG), (S4)** in the form of (8b): the word of a sorted sum s, read with the kids E, gives s, if the atom number k of s is the entry number i + k of E. -/
theorem sm_digs (h : Go s) (l : i + leng s ≤ leng E) (a : ∀ k, k < leng s → hd (nth s k) = nth E (i + k) + 1) : sm E (rd (leng E) (digs (leng E) i s)) = s := (digs_spec le_rfl h l a).2
end

end LogicUnity.CrossRepo.WeakBase.Skl
