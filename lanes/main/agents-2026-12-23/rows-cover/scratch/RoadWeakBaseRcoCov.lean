import RoadWeakBaseRcoTree

/-!
# WEAK BASE, the tree of a reading, part 3: covering is a relation between the rows, in every model of RCA₀

`Cov U V` (`RoadWeakBaseTapLegal`) compares the trees `sh` of the sources that the parser returns.
* `ts_srcT`: the parser returns no raise in front of a seed; the tree of its source is `ts`.
* **`cov_tre`**: for recognized tapes `Cov` is `TCov`: the tree of the rows of U (relation `Tre`) embeds in the tree of the rows of V. No parser occurs in `TCov`. `cov_rows`: the trees may be taken from any legal sources of the two tapes; so covering does not depend on which source the parser finds.
* `tcov_clash`, `tcov_good`: `TCov U V` excludes V ≺ U; KT(Σ) gives good pairs for `TCov`. These are `cov_clash` and `cov_good`, carried over.
`TCov` is still a statement on trees, not an embedding of the positions of the rows.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rco
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {k m p q t U V : 𝔐.N}

/-- No raise stands in front of a seed, as far as the tree can see. -/
def Eqt (x : 𝔐.N) : Prop := ts x = sh x
theorem sig_eqt : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Eqt (v 0) := by unfold Eqt; rdd [fn_ts.app1, fn_sh.app1]
theorem eqt_seed : Eqt (0 : 𝔐.N) := by rw [Eqt, ts_seed, sh_seed]
theorem shl_ne {l : 𝔐.N} (h : l ≠ 0) : shl l = cons (sh (hd l)) (shl (tl l)) := by rw [shl, sh_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem tsl_shl (l : 𝔐.N) (h : ∀ i, i < leng l → Eqt (nth l i)) : tsl l = shl l := by
  refine strong1 (R := fun l => (∀ i, i < leng l → Eqt (nth l i)) → tsl l = shl l) (by rdd [fn_leng.app1, sig_eqt.ap1, fn_nth.app2, fn_tsl.app1, fn_shl.app1]) (fun l ih h => ?_) l h
  by_cases l0 : l = 0
  · rw [l0, tsl_nil, shl_nil]
  have a := h 0 (Skl.zero_lt_leng l0)
  rw [Skl.nth_hd l0, Eqt] at a
  rw [tsl_ne l0, shl_ne l0, a, ih _ (tl_lt l0) fun i hi => by have := h (i + 1) ((Skl.succ_lt_leng l0).mpr hi); rwa [Skl.nth_tl l0] at this]

/-! ### What the parser returns -/

def Evq (e : 𝔐.N) : Prop := hd e ≠ 0 → Eqt (tl e)
theorem sig_evq : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Evq (v 0) := by unfold Evq; simp only [ne_eq]; tdd [sig_eqt.ap1]

theorem ls_kun {c xs i : 𝔐.N} (h : Ls V) : Ls (kun c xs V i) := by
  rw [kun, tunr, tdn, kpc]; exact ls_act (ls_act (ls_tak (ls_drp h _) _) _) _
theorem evt_eqt {c : 𝔐.N} (ht : ∀ Q, Q ≤ U → Ls Q → ent (fst c) Q ≠ 0 → Eqt (pd (ent (fst c) Q))) (hV : V ≤ U) (lV : Ls V) (xs i : 𝔐.N) (h : evt c xs V i ≠ 0) : Evq (pd (evt c xs V i)) := by
  rw [evt] at h ⊢
  by_cases l : i < leng xs
  · rw [if_pos l] at h ⊢
    by_cases k : tak V 1 = cons (nod (snd (snd c) + tot (tak xs i)) (snd (snd c) + tot xs)) 0
    · rw [if_pos k, pd_succ, elk, Evq, hd_cons, tl_cons]; exact fun h => absurd rfl h
    · exact absurd (if_neg k) h
  · rw [if_neg l] at h ⊢
    split_ifs at h ⊢ with k
    · rw [pd_succ, ekd, Evq, hd_cons, tl_cons]; exact fun _ => ht _ ((kun_le _ _ _ _).trans hV) (ls_kun lV) k.2.2
    · exact absurd rfl h
theorem St_eqt {c : 𝔐.N} (hc : fst (snd c) ≠ 0) (ht : ∀ Q, Q ≤ U → Ls Q → ent (fst c) Q ≠ 0 → Eqt (pd (ent (fst c) Q))) :
    ∀ V xs, V ≤ U → Ls V → St c xs V ≠ 0 → ∀ i, i < leng (pd (St c xs V)) → Evq (nth (pd (St c xs V)) i) := by
  refine strong2 (R := fun V xs => V ≤ U → Ls V → St c xs V ≠ 0 → ∀ i, i < leng (pd (St c xs V)) → Evq (nth (pd (St c xs V)) i))
    (by simp only [ne_eq]; tdd [fn_St.app3, sig_ls.ap1, sig_evq.ap1, fn_leng.app1, fn_nth.app2]) fun V ih xs hV lV h => ?_
  by_cases v0 : V = 0
  · have p1 : pd (1 : 𝔐.N) = 0 := by have := pd_succ (0 : 𝔐.N); rwa [_root_.zero_add] at this
    subst v0; rw [St_nil, p1, leng_nil]; exact fun i hi => absurd hi (not_lt_zero _)
  rw [St_def hc xs v0] at h ⊢
  obtain ⟨i, hi, e⟩ := fir_mem (g := fun i => ecn (evt c xs V i) (St c (snc xs (wid c xs i)) (drp V (wid c xs i)))) (by rdd [fn_ecn.app2, fn_evt.app4, fn_St.app3, fn_snc.app2, fn_wid.app3, fn_drp.app2]) h
  rw [← e] at h ⊢
  have k : evt c xs V i ≠ 0 ∧ St c (snc xs (wid c xs i)) (drp V (wid c xs i)) ≠ 0 := by
    rw [ecn] at h; by_contra k; exact h (if_pos (by tauto))
  have b := ih _ (drp_lt v0 (wid_ne hc xs i)) (snc xs (wid c xs i)) ((drp_le _ _).trans hV) (ls_drp lV _) k.2
  rw [ecn, if_neg (by tauto), pd_succ, leng_cons]
  intro j hj
  rcases zero_or_succ j with rfl | ⟨j, rfl⟩
  · rw [nth_zero]; exact evt_eqt ht hV lV xs i k.1
  · rw [nth_succ]; exact b j (lt_of_add_lt_add_right hj)
theorem pak_eqt {s : 𝔐.N} (hp : Eqt p) (hq : Eqt q) (h : ∀ i, i < leng s → Evq (nth s i)) : Eqt (pak p q s) := by
  obtain ⟨l, n⟩ := nth_pkK s
  unfold Eqt at hp hq ⊢
  rw [pak, ts_mov, sh_mov, hp, hq, tsl_shl _ fun i hi => ?_]
  rw [l] at hi
  rw [n i hi]
  split_ifs with c
  · exact eqt_seed
  · exact h i hi c
theorem Mv_eqt (lU : Ls U) (ht : ∀ Q, Q ≤ U → Ls Q → ent t Q ≠ 0 → Eqt (pd (ent t Q))) (k : 𝔐.N) (h : Mv t k U ≠ 0) : Eqt (pd (Mv t k U)) := by
  rw [Mv] at h ⊢
  obtain ⟨i, -, e⟩ := fir_mem (g := fun i => mvO t k U (tak U i)) (fn_mvO.app4 (.const t) (.const k) (.const U) (by rdd [fn_tak.app2])) h
  rw [← e] at h ⊢
  have hP := tak_le U i
  have lP := ls_tak lU i
  generalize tak U i = P at h hP lP ⊢
  rw [mvO] at h ⊢
  by_cases c : tak U (leng (fxd k P)) = fxd k P ∧ ent t P ≠ 0
  swap; · exact absurd (if_neg c) h
  rw [if_pos c] at h ⊢
  have hZ := drp_le U (leng (fxd k P))
  have lZ := ls_drp lU (leng (fxd k P))
  generalize drp U (leng (fxd k P)) = Z at h hZ lZ ⊢
  obtain ⟨j, -, e⟩ := fir_mem (g := mvI t k P Z) (fn_mvI.app5 (.const t) (.const k) (.const P) (.const Z) (.var 0)) h
  rw [← e] at h ⊢
  rw [mvI] at h ⊢
  by_cases c' : trel (mns (plk k P) (nu 3)) (shf k P) (tunr (shf k P) (tak Z j)) = tak Z j ∧ ent t (tunr (shf k P) (tak Z j)) ≠ 0
  swap; · exact absurd (if_neg c') h
  rw [if_pos c'] at h ⊢
  have hp := ht P hP lP c.2
  have hq := ht _ ((tunr_le _ _).trans ((tak_le _ _).trans hZ)) (by rw [tunr]; exact ls_act (ls_tak lZ _) _) c'.2
  generalize pd (ent t (tunr (shf k P) (tak Z j))) = q at h hq ⊢
  generalize pd (ent t P) = p at h hp ⊢
  rw [fsh] at h ⊢
  by_cases c'' : St (mdt t k p q) 0 (drp Z j) = 0
  · exact absurd (if_pos c'') h
  rw [if_neg c'', pd_succ]
  exact pak_eqt hp hq (St_eqt (c := mdt t k p q) (U := U) (mdt_ne _ _ _ _) (by rw [fst_mdt]; exact ht) (drp Z j) 0 ((drp_le _ _).trans hZ) (ls_drp lZ _) c'')
theorem DD_eqt : ∀ m k P : 𝔐.N, Ls P → DD m k P ≠ 0 → Eqt (pd (DD m k P)) := by
  refine strong3 (by simp only [ne_eq]; tdd [fn_DD.app3, sig_eqt.ap1, sig_ls.ap1]) fun m ih k P lP h => ?_
  have p1 : pd (1 : 𝔐.N) = 0 := by have := pd_succ (0 : 𝔐.N); rwa [_root_.zero_add] at this
  rw [DD_def, dst] at h ⊢
  by_cases c : P = fac
  · rw [if_pos c, p1]; exact eqt_seed
  rw [if_neg c] at h ⊢
  by_cases c' : m = 0 ∨ tak P (nu 5) ≠ fac ∨ leng P < leng (Tb k (nu 5)) + nu 19
  · exact absurd (if_pos c') h
  rw [if_neg c'] at h ⊢
  have hm : pd m < m := pd_lt fun e => c' (.inl e)
  by_cases x : Mv (mkS (P + 1) (DD (pd m) k)) k P = 0
  · rw [if_neg (not_not.mpr x)] at h ⊢
    by_cases y : DD (pd m) (k + 1) P = 0
    · exact absurd (if_pos y) h
    · rw [if_neg y, pd_succ, Eqt, ts_rai, sh_rai, if_neg fun e => c ((DD_sound _ _ _ lP y).symm.trans (fac_ts (DD_leg _ _ _ y) e _)), show ts _ = sh _ from ih _ hm _ _ lP y]
  · rw [if_pos x]
    refine Mv_eqt lP (fun Q hQ lQ => ?_) k x
    rw [(mkS_spec (fn_DD.app3 (.const (pd m)) (.const k) (.var 0)) _).2.2 Q ((lt_succ_le _ _).mpr hQ)]
    exact ih _ hm _ _ lQ
/-- **The tree of the source that the parser returns is the tree of the reading**, for each recognized tape U. -/
theorem ts_srcT (lU : Ls U) (h : Rcg U) : ts (srcT U) = sh (srcT U) := by
  unfold Rcg at h
  rw [srcT]; rw [prs] at h ⊢
  by_cases c : tak U (nu 3) = stm
  · rw [if_pos c] at h ⊢; exact DD_eqt _ _ _ (ls_drp lU _) h
  · exact absurd (if_neg c) h
/-- A recognized tape is the stem, followed by the rows of its source. -/
theorem rcg_rows (lU : Ls U) (h : Rcg U) : app stm (RR 0 (srcT U)) = U ∧ RR 0 (srcT U) = drp U (nu 3) := by
  have e : RR 0 (srcT U) = drp U (nu 3) ∧ tak U (nu 3) = stm := by
    unfold Rcg at h
    rw [srcT]; rw [prs] at h ⊢
    by_cases c : tak U (nu 3) = stm
    · rw [if_pos c] at h ⊢; exact ⟨DD_sound _ _ _ (ls_drp lU _) h, c⟩
    · exact absurd (if_neg c) h
  exact ⟨by rw [e.1, ← e.2]; exact tak_drp lU _, e.1⟩

/-! ### Covering -/

/-- The rows U after the stem have the tree s at the level 0, and those of V the tree t; and s embeds in t. The parser and its source do not occur. -/
def TCov (U V : 𝔐.N) : Prop := ∃ s t, Tre 0 (drp U (nu 3)) s ∧ Tre 0 (drp V (nu 3)) t ∧ Emb s t
/-- **Covering of recognized tapes is the embedding of the trees of their rows.** -/
theorem cov_tre (lU : Ls U) (lV : Ls V) (hU : Rcg U) (hV : Rcg V) : Cov U V ↔ TCov U V := by
  rw [Cov, ← ts_srcT lU hU, ← ts_srcT lV hV]
  have a : Tre 0 (drp U (nu 3)) (ts (srcT U)) := ⟨_, srcT_leg _, (rcg_rows lU hU).2, rfl⟩
  have b : Tre 0 (drp V (nu 3)) (ts (srcT V)) := ⟨_, srcT_leg _, (rcg_rows lV hV).2, rfl⟩
  exact ⟨fun h => ⟨_, _, a, b, h.2.2⟩, fun ⟨s, t, a', b', e⟩ => ⟨hU, hV, by rwa [tre_fun a a', tre_fun b b']⟩⟩
/-- **The same for any legal sources p and q of the two tapes**: covering does not depend on the source that the parser finds. -/
theorem cov_rows (hp : Leg p) (hq : Leg q) (h : RR 0 p = RR 0 (srcT U)) (h' : RR 0 q = RR 0 (srcT V)) (lU : Ls U) (lV : Ls V) (hU : Rcg U) (hV : Rcg V) : Cov U V ↔ Emb (ts p) (ts q) := by
  rw [Cov, ← ts_srcT lU hU, ← ts_srcT lV hV, tree_rows (srcT_leg _) hp h.symm, tree_rows (srcT_leg _) hq h'.symm]
  exact ⟨fun h => h.2.2, fun h => ⟨hU, hV, h⟩⟩
/-- Covering, defined from the rows, excludes the order in the other direction. -/
theorem tcov_clash (lU : Ls U) (lV : Ls V) (hU : Rcg U) (hV : Rcg V) (h : TCov U V) : ¬ cLt V U := cov_clash ((cov_tre lU lV hU hV).mpr h)
/-- KT(Σ) gives good pairs on the recognized tapes. -/
theorem tcov_good (w : KT 𝔐 sig4 sig4) : GoodPairs {U : 𝔐.N | Ls U ∧ Rcg U} TCov := fun F f dom => by
  obtain ⟨i, j, l, h⟩ := cov_good w F f fun n => (dom n).2
  exact ⟨i, j, l, (cov_tre (dom i).1 (dom j).1 (dom i).2 (dom j).2).mp h⟩
end

end LogicUnity.CrossRepo.WeakBase.Rco
#print axioms LogicUnity.CrossRepo.WeakBase.Rco.tcov_good
