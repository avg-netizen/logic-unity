import LogicUnity.CrossRepo.RoadWeakBaseTapParse

/-!
# WEAK BASE, finite objects: what the parser returns is legal; canonical codes, in every model of RCA₀ (sections 2 "Codes", 8 "Legality")

* `Ls l`: l is built by `cons` from 0. `Leg p`: p is a legal source: built by the constructors, and in each move with d kids the letter number i of the word is below d + i. `leg_rai`, `leg_mov`.
* **`prs_leg`**: each value of the parser is legal. The induction is on the fuel, for all k and P; inside it one on the code of the rest V, for all xs. Both formulas are Π⁰₁.
* `Cod U`: canonical codes, `cLt`: their order, `Cov`: covering. They are sets of the model (`cod_mem`, `clt_mem`). **`cod_eq`**: canonical codes with the same canonical source are equal.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Lists -/

open Classical in
theorem ls_ex : ∃ T : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ ∀ l, T l ↔ l = 0 ∨ l = cons (hd l) (tl l) ∧ T (tl l) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun l s => if l = 0 ∨ l = cons (hd l) (tl l) ∧ ent s (tl l) = 1 then 1 else 0) (by tdd)
  refine ⟨fun l => F l = 1, by rdd [hF.app1], fun l => ?_⟩
  obtain ⟨s, h, val⟩ := e l
  beta_reduce
  by_cases l0 : l = 0
  · rw [h, if_pos (.inl l0)]; exact iff_of_true rfl (.inl l0)
  rw [h, val _ (tl_lt l0)]
  split_ifs with c
  · exact iff_of_true rfl c
  · exact iff_of_false (fun h => one_ne h.symm) c
/-- l is a list: built by `cons` from 0. -/
def Ls (l : 𝔐.N) : Prop := ls_ex.choose l
theorem sig_ls : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ls (v 0) := ls_ex.choose_spec.1
theorem ls_iff {l : 𝔐.N} : Ls l ↔ l = 0 ∨ l = cons (hd l) (tl l) ∧ Ls (tl l) := ls_ex.choose_spec.2 l
@[simp] theorem ls_nil : Ls (0 : 𝔐.N) := ls_iff.mpr (.inl rfl)
@[simp] theorem ls_cons {a l : 𝔐.N} : Ls (cons a l) ↔ Ls l := by rw [ls_iff]; simp

theorem nth_ne {l i : 𝔐.N} (h : l ≠ 0) : nth l (i + 1) = nth (tl l) i := by rw [nth_def, if_neg h, if_neg (succ_ne_zero _), pd_succ]
theorem nth_le (l i : 𝔐.N) : nth l i ≤ l := by
  refine strong2 (R := fun l i => nth l i ≤ l) (by rdd [fn_nth.app2]) (fun l ih i => ?_) l i
  rw [nth_def]; split_ifs with h k
  · exact _root_.zero_le
  · exact hd_le l
  · exact (ih _ (tl_lt h) _).trans (tl_le l)
theorem leng_snc (l a : 𝔐.N) : leng (snc l a) = leng l + 1 := by
  refine strong1 (R := fun l => leng (snc l a) = leng l + 1) (by rdd [fn_leng.app1, fn_snc.app2]) (fun l ih => ?_) l
  by_cases k : l = 0
  · subst k; rw [snc, app_nil, leng_cons, leng_nil]
  · have e : snc l a = cons (hd l) (snc (tl l) a) := by rw [snc, app, app_ex.choose_spec.2, if_neg k]; rfl
    rw [e, leng_cons, ih _ (tl_lt k), leng_ne k]

/-! ### Legal sources -/

theorem leg_ex : ∃ T : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ ∀ x, T x ↔ x = 0 ∨ (x = rai (tl x) ∧ T (tl x)) ∨
    (x = mov (mp1 x) (mp2 x) (mpk x) (mpw x) ∧ T (mp1 x) ∧ T (mp2 x) ∧ (Ls (mpk x) ∧ ∀ i, i < leng (mpk x) → T (nth (mpk x) i)) ∧ Ls (mpw x) ∧ ∀ i, i < leng (mpw x) → nth (mpw x) i < leng (mpk x) + i) := by
  classical
  let C (T : 𝔐.N → Prop) (x : 𝔐.N) : Prop := x = 0 ∨ (x = rai (tl x) ∧ T (tl x)) ∨
    (x = mov (mp1 x) (mp2 x) (mpk x) (mpw x) ∧ T (mp1 x) ∧ T (mp2 x) ∧ (Ls (mpk x) ∧ ∀ i, i < leng (mpk x) → T (nth (mpk x) i)) ∧ Ls (mpw x) ∧ ∀ i, i < leng (mpw x) → nth (mpw x) i < leng (mpk x) + i)
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if C (fun y => ent s y = 1) x then 1 else 0)
    (by simp only [C, rai, mov]; tdd [Fn.mp1, Fn.mp2, Fn.mpk, Fn.mpw, fn_leng.app1, fn_nth.app2, sig_ls.ap1])
  refine ⟨fun l => F l = 1, by rdd [hF.app1], fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  beta_reduce
  change _ ↔ C (fun y => F y = 1) x
  have k : C (fun y => ent s y = 1) x ↔ C (fun y => F y = 1) x := by
    by_cases x0 : x = 0
    · exact iff_of_true (.inl x0) (.inl x0)
    obtain ⟨a, b, c, -⟩ := mp_lt x0
    simp only [C, val _ (tl_lt x0), val _ a, val _ b, fun i => val _ ((nth_le (mpk x) i).trans_lt c)]
  rw [h, ← k]
  split_ifs with c
  · exact iff_of_true rfl c
  · exact iff_of_false (fun h => one_ne h.symm) c
/-- **p is a legal source.** -/
def Leg (p : 𝔐.N) : Prop := leg_ex.choose p
theorem sig_leg : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Leg (v 0) := leg_ex.choose_spec.1
theorem leg_iff {x : 𝔐.N} : Leg x ↔ x = 0 ∨ (x = rai (tl x) ∧ Leg (tl x)) ∨ (x = mov (mp1 x) (mp2 x) (mpk x) (mpw x) ∧ Leg (mp1 x) ∧ Leg (mp2 x) ∧ (Ls (mpk x) ∧ ∀ i, i < leng (mpk x) → Leg (nth (mpk x) i)) ∧
    Ls (mpw x) ∧ ∀ i, i < leng (mpw x) → nth (mpw x) i < leng (mpk x) + i) := leg_ex.choose_spec.2 x
@[simp] theorem leg_seed : Leg (0 : 𝔐.N) := leg_iff.mpr (.inl rfl)
theorem rai_ne_mov (t p q K w : 𝔐.N) : rai t ≠ mov p q K w := fun h => one_ne (cons_inj.mp h).1.symm
@[simp] theorem leg_rai {t : 𝔐.N} : Leg (rai t) ↔ Leg t := by
  rw [leg_iff, tl_rai]
  exact ⟨fun h => h.elim (fun h => absurd h (cons_ne _ _)) fun h => h.elim (fun h => h.2) fun h => absurd h.1 (rai_ne_mov _ _ _ _ _), fun h => .inr (.inl ⟨rfl, h⟩)⟩
theorem leg_mov {p q K w : 𝔐.N} : Leg (mov p q K w) ↔ Leg p ∧ Leg q ∧ (Ls K ∧ ∀ i, i < leng K → Leg (nth K i)) ∧ Ls w ∧ ∀ i, i < leng w → nth w i < leng K + i := by
  rw [leg_iff, mp1_mov, mp2_mov, mpk_mov, mpw_mov]
  exact ⟨fun h => h.elim (fun h => absurd h (cons_ne _ _)) fun h => h.elim (fun h => absurd h.1.symm (rai_ne_mov _ _ _ _ _)) fun h => h.2, fun h => .inr (.inr ⟨rfl, h⟩)⟩

/-! ### The events -/

/-- The event e at the place j: a link points to a place before j, a kid is legal. -/
def Evo (e j : 𝔐.N) : Prop := (hd e = 0 → tl e < j) ∧ (hd e ≠ 0 → Leg (tl e))
theorem sig_evo : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Evo (v 0) (v 1) := by unfold Evo; simp only [ne_eq]; tdd [sig_leg.ap1]

theorem kun_le (c xs V i : 𝔐.N) : kun c xs V i ≤ V := by
  rw [kun, kpc]; exact (tunr_le _ _).trans ((tdn_le _ _ _).trans ((tak_le _ _).trans (drp_le _ _)))
theorem evt_ok {c U V : 𝔐.N} (ht : ∀ Q, Q ≤ U → ent (fst c) Q ≠ 0 → Leg (pd (ent (fst c) Q))) (hV : V ≤ U) (xs i : 𝔐.N) (h : evt c xs V i ≠ 0) : Evo (pd (evt c xs V i)) (leng xs) := by
  rw [evt] at h ⊢
  by_cases l : i < leng xs
  · rw [if_pos l] at h ⊢
    by_cases k : tak V 1 = cons (nod (snd (snd c) + tot (tak xs i)) (snd (snd c) + tot xs)) 0
    · rw [if_pos k, pd_succ, elk, Evo, hd_cons, tl_cons]; exact ⟨fun _ => l, fun h => absurd rfl h⟩
    · exact absurd (if_neg k) h
  · rw [if_neg l] at h ⊢
    split_ifs at h ⊢ with k
    · rw [pd_succ, ekd, Evo, hd_cons, tl_cons]; exact ⟨fun h => absurd h one_ne, fun _ => ht _ ((kun_le _ _ _ _).trans hV) k.2.2⟩
    · exact absurd rfl h

/-- **The events of a stream are links to earlier events, or legal kids.** -/
theorem St_ok {c U : 𝔐.N} (hc : fst (snd c) ≠ 0) (ht : ∀ Q, Q ≤ U → ent (fst c) Q ≠ 0 → Leg (pd (ent (fst c) Q))) :
    ∀ V xs, V ≤ U → St c xs V ≠ 0 → Ls (pd (St c xs V)) ∧ ∀ i, i < leng (pd (St c xs V)) → Evo (nth (pd (St c xs V)) i) (leng xs + i) := by
  refine strong2 (R := fun V xs => V ≤ U → St c xs V ≠ 0 → Ls (pd (St c xs V)) ∧ ∀ i, i < leng (pd (St c xs V)) → Evo (nth (pd (St c xs V)) i) (leng xs + i))
    (by simp only [ne_eq]; tdd [fn_St.app3, sig_ls.ap1, sig_evo.ap2, fn_leng.app1, fn_nth.app2]) fun V ih xs hV h => ?_
  by_cases v0 : V = 0
  · have p1 : pd (1 : 𝔐.N) = 0 := by have := pd_succ (0 : 𝔐.N); rwa [_root_.zero_add] at this
    subst v0; rw [St_nil, p1, leng_nil]; exact ⟨ls_nil, fun i hi => absurd hi (not_lt_zero _)⟩
  rw [St_def hc xs v0] at h ⊢
  obtain ⟨i, hi, e⟩ := fir_mem (g := fun i => ecn (evt c xs V i) (St c (snc xs (wid c xs i)) (drp V (wid c xs i)))) (by rdd [fn_ecn.app2, fn_evt.app4, fn_St.app3, fn_snc.app2, fn_wid.app3, fn_drp.app2]) h
  rw [← e] at h ⊢
  have k : evt c xs V i ≠ 0 ∧ St c (snc xs (wid c xs i)) (drp V (wid c xs i)) ≠ 0 := by
    rw [ecn] at h; by_contra k; exact h (if_pos (by tauto))
  obtain ⟨a, b⟩ := ih _ (drp_lt v0 (wid_ne hc xs i)) (snc xs (wid c xs i)) ((drp_le _ _).trans hV) k.2
  rw [ecn, if_neg (by tauto), pd_succ, ls_cons, leng_cons]
  refine ⟨a, fun j hj => ?_⟩
  rcases zero_or_succ j with rfl | ⟨j, rfl⟩
  · rw [nth_zero, RCA0.add_zero]; exact evt_ok ht hV xs i k.1
  · have := b j (lt_of_add_lt_add_right hj)
    rw [nth_succ]; rwa [leng_snc, add_assoc, add_comm 1 j] at this

theorem pkK_ne {s : 𝔐.N} (h : s ≠ 0) : open Classical in pkK s = cons (if hd (hd s) = 0 then 0 else tl (hd s)) (pkK (tl s)) := pkK_ex.choose_spec.2.2 _ _ h
theorem pkW_ne (d i : 𝔐.N) {s : 𝔐.N} (h : s ≠ 0) : open Classical in pkW d i s = cons (if hd (hd s) = 0 then d + tl (hd s) else i) (pkW d (i + 1) (tl s)) := by
  rw [pkW, pkW_ex.choose_spec.2, if_neg h]; rfl
theorem pkK_ok : ∀ s j : 𝔐.N, (∀ i, i < leng s → Evo (nth s i) (j + i)) → (Ls (pkK s) ∧ leng (pkK s) = leng s) ∧ ∀ i, i < leng s → Leg (nth (pkK s) i) := by
  refine strong2 (by tdd [sig_ls.ap1, sig_evo.ap2, sig_leg.ap1, fn_leng.app1, fn_nth.app2, fn_pkK.app1]) fun s ih j h => ?_
  by_cases s0 : s = 0
  · subst s0; rw [pkK_nil, leng_nil]; exact ⟨⟨ls_nil, rfl⟩, fun i hi => absurd hi (not_lt_zero _)⟩
  rw [leng_ne s0] at h ⊢
  obtain ⟨⟨a, b⟩, c⟩ := ih _ (tl_lt s0) (j + 1) fun i hi => by have := h (i + 1) (add_lt_add_left hi 1); rwa [nth_ne s0, add_comm i 1, ← add_assoc] at this
  rw [pkK_ne s0, ls_cons, leng_cons, b]
  refine ⟨⟨a, rfl⟩, fun i hi => ?_⟩
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · have := (h 0 hi).2
    rw [nth_def, if_neg s0, if_pos rfl] at this
    rw [nth_zero]; split_ifs with q
    · exact leg_seed
    · exact this q
  · rw [nth_succ]; exact c i (lt_of_add_lt_add_right hi)
theorem pkW_ok {d : 𝔐.N} (hd0 : d ≠ 0) : ∀ s j : 𝔐.N, (∀ i, i < leng s → Evo (nth s i) (j + i)) → Ls (pkW d j s) ∧ ∀ i, i < leng (pkW d j s) → nth (pkW d j s) i < d + (j + i) := by
  refine strong2 (by tdd [sig_ls.ap1, sig_evo.ap2, fn_leng.app1, fn_nth.app2, fn_pkW.app3]) fun s ih j h => ?_
  by_cases s0 : s = 0
  · subst s0; rw [pkW_nil, leng_nil]; exact ⟨ls_nil, fun i hi => absurd hi (not_lt_zero _)⟩
  rw [leng_ne s0] at h
  obtain ⟨a, c⟩ := ih _ (tl_lt s0) (j + 1) fun i hi => by have := h (i + 1) (add_lt_add_left hi 1); rwa [nth_ne s0, add_comm i 1, ← add_assoc] at this
  rw [pkW_ne d j s0, ls_cons, leng_cons]
  refine ⟨a, fun i hi => ?_⟩
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · have := (h 0 ((lt_succ_le _ _).mpr _root_.zero_le)).1
    rw [nth_def, if_neg s0, if_pos rfl, RCA0.add_zero] at this
    rw [nth_zero, RCA0.add_zero]; split_ifs with q
    · exact add_lt_add_right (this q) d
    · exact lt_add_of_pos_left _ (pos_iff_ne_zero.mpr hd0)
  · rw [nth_succ]; have := c i (lt_of_add_lt_add_right hi); rwa [add_assoc, add_comm 1 i] at this

/-- **The move made of a list of good events is legal.** -/
theorem pak_leg {p q s : 𝔐.N} (hp : Leg p) (hq : Leg q) (h : ∀ i, i < leng s → Evo (nth s i) (0 + i)) : Leg (pak p q s) := by
  rw [pak, leg_mov]
  obtain ⟨⟨a, b⟩, c⟩ := pkK_ok s 0 h
  refine ⟨hp, hq, ⟨a, b ▸ c⟩, ?_⟩
  by_cases s0 : s = 0
  · subst s0; rw [pkW_nil, leng_nil]; exact ⟨ls_nil, fun i hi => absurd hi (not_lt_zero _)⟩
  · obtain ⟨a', c'⟩ := pkW_ok (d := leng s) (mt leng_eq_zero.mp s0) s 0 h
    exact ⟨a', fun i hi => by have := c' i hi; rw [_root_.zero_add] at this; rwa [b]⟩

/-! ### The parser -/

theorem app_ne {l k : 𝔐.N} (h : k ≠ 0) : app l k ≠ 0 := by
  rw [app, app_ex.choose_spec.2]; split_ifs
  · exact h
  · exact cons_ne _ _
theorem Lb_ne (k P Q j : 𝔐.N) : Lb k P Q j ≠ 0 := by
  rw [Lb]; refine app_ne ?_
  rw [dbl, app, app_ex.choose_spec.2, if_neg]
  · exact cons_ne _ _
  · rw [Bl]; simp only [li, app_cons]; exact cons_ne _ _
theorem mdt_ne (t k p q : 𝔐.N) : fst (snd (mdt t k p q)) ≠ 0 := by rw [mdt, std, snd_pair, fst_pair]; exact Lb_ne _ _ _ _
theorem fst_mdt (t k p q : 𝔐.N) : fst (mdt t k p q) = t := by rw [mdt, std, fst_pair]

theorem Mv_leg {t U : 𝔐.N} (ht : ∀ Q, Q ≤ U → ent t Q ≠ 0 → Leg (pd (ent t Q))) (k : 𝔐.N) (h : Mv t k U ≠ 0) : Leg (pd (Mv t k U)) := by
  rw [Mv] at h ⊢
  obtain ⟨i, -, e⟩ := fir_mem (g := fun i => mvO t k U (tak U i)) (fn_mvO.app4 (.const t) (.const k) (.const U) (by rdd [fn_tak.app2])) h
  rw [← e] at h ⊢
  have hP := tak_le U i
  generalize tak U i = P at h hP ⊢
  rw [mvO] at h ⊢
  by_cases c : tak U (leng (fxd k P)) = fxd k P ∧ ent t P ≠ 0
  swap; · exact absurd (if_neg c) h
  rw [if_pos c] at h ⊢
  have hZ := drp_le U (leng (fxd k P))
  generalize drp U (leng (fxd k P)) = Z at h hZ ⊢
  obtain ⟨j, -, e⟩ := fir_mem (g := mvI t k P Z) (fn_mvI.app5 (.const t) (.const k) (.const P) (.const Z) (.var 0)) h
  rw [← e] at h ⊢
  rw [mvI] at h ⊢
  by_cases c' : trel (mns (plk k P) (nu 3)) (shf k P) (tunr (shf k P) (tak Z j)) = tak Z j ∧ ent t (tunr (shf k P) (tak Z j)) ≠ 0
  swap; · exact absurd (if_neg c') h
  rw [if_pos c'] at h ⊢
  have hp := ht P hP c.2
  have hq := ht _ ((tunr_le _ _).trans ((tak_le _ _).trans hZ)) c'.2
  generalize pd (ent t (tunr (shf k P) (tak Z j))) = q at h hq ⊢
  generalize pd (ent t P) = p at h hp ⊢
  rw [fsh] at h ⊢
  by_cases c'' : St (mdt t k p q) 0 (drp Z j) = 0
  · exact absurd (if_pos c'') h
  rw [if_neg c'', pd_succ]
  have := (St_ok (c := mdt t k p q) (U := U) (mdt_ne _ _ _ _) (by rw [fst_mdt]; exact ht) (drp Z j) 0 ((drp_le _ _).trans hZ) c'').2
  rw [leng_nil] at this
  exact pak_leg hp hq this

/-- **Each value of D is legal.** -/
theorem DD_leg : ∀ m k P : 𝔐.N, DD m k P ≠ 0 → Leg (pd (DD m k P)) := by
  refine strong3 (by simp only [ne_eq]; tdd [fn_DD.app3, sig_leg.ap1]) fun m ih k P h => ?_
  have p1 : pd (1 : 𝔐.N) = 0 := by have := pd_succ (0 : 𝔐.N); rwa [_root_.zero_add] at this
  rw [DD_def, dst] at h ⊢
  by_cases c : P = fac
  · rw [if_pos c, p1]; exact leg_seed
  rw [if_neg c] at h ⊢
  by_cases c' : m = 0 ∨ tak P (nu 5) ≠ fac ∨ leng P < leng (Tb k (nu 5)) + nu 19
  · exact absurd (if_pos c') h
  rw [if_neg c'] at h ⊢
  have hm : pd m < m := pd_lt fun e => c' (.inl e)
  by_cases x : Mv (mkS (P + 1) (DD (pd m) k)) k P = 0
  · rw [if_neg (not_not.mpr x)] at h ⊢
    by_cases y : DD (pd m) (k + 1) P = 0
    · exact absurd (if_pos y) h
    · rw [if_neg y, pd_succ, leg_rai]; exact ih _ hm _ _ y
  · rw [if_pos x]
    refine Mv_leg (fun Q hQ => ?_) k x
    rw [(mkS_spec (fn_DD.app3 (.const (pd m)) (.const k) (.var 0)) _).2.2 Q ((lt_succ_le _ _).mpr hQ)]
    exact ih _ hm _ _
/-- **What the parser returns is legal.** -/
theorem prs_leg {U : 𝔐.N} (h : prs U ≠ 0) : Leg (pd (prs U)) := by
  rw [prs] at h ⊢
  by_cases c : tak U (nu 3) = stm
  · rw [if_pos c] at h ⊢; exact DD_leg _ _ _ h
  · exact absurd (if_neg c) h

/-! ### Codes -/

/-- The source of a tape; the seed if the tape is not recognized. -/
noncomputable def srcT (U : 𝔐.N) : 𝔐.N := pd (prs U)
theorem fn_srcT : Fn fun v : Fin 1 → 𝔐.N => srcT (v 0) := by unfold srcT; tdd [fn_prs.app1]
/-- **src U is legal for every U.** -/
theorem srcT_leg (U : 𝔐.N) : Leg (srcT U) := by
  by_cases h : prs U = 0
  · rw [srcT, h, pd_zero]; exact leg_seed
  · exact prs_leg h
/-- **U is a canonical code.** -/
def Cod (U : 𝔐.N) : Prop := prs U ≠ 0 ∧ prt (srcT U) = U
theorem sig_cod : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cod (v 0) := by unfold Cod; simp only [ne_eq]; rdd [fn_prs.app1, fn_prt.app1, fn_srcT.app1]
/-- The order of canonical codes. -/
def cLt (U V : 𝔐.N) : Prop := sLt (can (srcT U)) (can (srcT V))
theorem sig_clt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => cLt (v 0) (v 1) := by unfold cLt; rdd [sig_sLt.ap2, fn_can.app1, fn_srcT.app1]
/-- Covering: both tapes are recognized, and the tree of U is embedded in the tree of V. -/
def Cov (U V : 𝔐.N) : Prop := prs U ≠ 0 ∧ prs V ≠ 0 ∧ Emb (sh (srcT U)) (sh (srcT V))
theorem sig_cov : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Cov (v 0) (v 1) := by unfold Cov; simp only [ne_eq]; rdd [fn_prs.app1, sig_emb.ap2, fn_sh.app1, fn_srcT.app1]

/-- **The canonical codes, and their order, are sets of the model.** -/
theorem cod_mem : {U : 𝔐.N | Cod U} ∈ 𝔐.sets := set0 sig_cod
theorem clt_mem : {p : 𝔐.N | cLt (fst p) (snd p)} ∈ 𝔐.sets := set0 (P := fun p => cLt (fst p) (snd p)) (by rdd [sig_clt.ap2])
/-- L1 for codes. -/
theorem cLt_trans {U V W : 𝔐.N} (h : cLt U V) (k : cLt V W) : cLt U W := sLt_trans h k
theorem cLt_irrefl (U : 𝔐.N) : ¬ cLt U U := sLt_irrefl _
/-- **Canonical codes with the same canonical source are equal** (the last step of section 9). -/
theorem cod_eq {U V : 𝔐.N} (h : Cod U) (k : Cod V) (e : can (srcT U) = can (srcT V)) : U = V := by rw [← h.2, ← k.2, prt_congr e]

end LogicUnity.CrossRepo.WeakBase
