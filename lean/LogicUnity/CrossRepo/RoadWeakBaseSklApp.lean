import LogicUnity.CrossRepo.RoadWeakBaseSklSkel
import LogicUnity.CrossRepo.RoadWeakBaseFinSum

/-!
# WEAK BASE, finite objects: process, append and concatenated words, in every model of RCA₀ (section 8, third part)

Finite proof, section 8: (PROC), (PROC-N), (APP), (SK-APP), (S3).
* **(PROC)** `sm_proc`: if all base letters of Z are i, then the sum of `proc i x Z` is that of x, times cnf Z. The paper proof has this for a sum with one term; it holds for all x.
* **(PROC-N)** `cf_proc`.
* **(APP)** `sap x Z`: Z processed at x without the elimination of a letter; it is defined as `proc Z x Z`, since the number Z is no base letter of Z. Clauses `sap_nil`, `sap_say`, `sap_seq`, `sap_loop`; `proc_eq_sap`, `proc_sap`, `sap_assoc`, `cf_sap`, and **`sm_sap`**: the sum of `sap x Z` is the sum of the two sums, for all x and Z. The paper proof has the last clause only for special Z; the general form uses that ⊕ is associative.
* **(SK-APP)** `sk_sap`. **(S3)** `rd_app`.
All inductions are for Π⁰₁ formulas.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Skl
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {q p i j s t t' x x' y E w w' d Z a b c : 𝔐.N}
theorem ad_as (ha : NF a) (hb : NF b) (hc : NF c) : ad (ad a b) c = ad a (ad b c) := congrArg Subtype.val (NT.add_assoc' ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)
theorem ad_nil (ha : NF a) : ad a 0 = a := congrArg Subtype.val (NT.add_zero' ⟨a, ha⟩)
theorem mp_ad (ha : NF a) (hb : NF b) (hc : NF c) : mp (mp a b) c = mp a (ad b c) := congrArg Subtype.val (NT.mw_add ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)
theorem mp_nil (a : 𝔐.N) : mp a 0 = a := by
  by_cases h : a = 0
  · rw [h]; exact if_pos rfl
  · rw [mp, if_neg h, if_pos rfl]
theorem nil_mp (a : 𝔐.N) : mp 0 a = 0 := if_pos rfl

/-- All base letters i, and no base letter: dead. -/
theorem dead_of (w : Ws Z) (h : On i Z) (k : lv (sl i Z) = 0) : lv Z = 0 := by rwa [sl_on w h] at k

/-- **(PROC)** -/
theorem sm_proc (w : Ws Z) (h : On i Z) (E x : 𝔐.N) : sm E (proc i x Z) = smul (sm E x) (cf Z) := by
  refine w.ind (R := fun Z x _ _ => On i Z → sm E (proc i x Z) = smul (sm E x) (cf Z)) (by rdd [sig_on.ap2, fn_sm.app2, fn_proc.app3, fn_smul.app2, fn_cf.app1])
    (fun x _ _ _ => by rw [proc_nil, cf_nil, smul_zero']) (fun p x _ _ h => ?_) (fun s t _ _ a b x _ _ h => ?_) (fun s r vs vr a _ x _ _ h => ?_) x 0 0 h
  · rw [proc_say, if_pos (on_say.mp h), sm_loop, cf_say, cf_say]
  · rw [on_seq] at h
    rw [proc_seq, b _ 0 0 h.2, a _ 0 0 h.1, cf_seq, smul_smul (go_sm _ _) (nf_cf _) (nf_cf _)]
  · rw [on_loop] at h
    have dn : sm E (sn i s) = 0 := by_contra fun e => (sm_live _ _).mp e h
    rw [proc_loop, cf_loop]; split_ifs with k l
    · rw [(cf_live_ws vr).mpr k, mp_nil]; exact a _ 0 0 h
    · rw [(cf_live_ws vs).mpr (dead_of vs h l), nil_mp, smul_zero', sm_seq, sm_loop, dn, smul_nil, sadd_nil]
    · rw [sm_loop, sm_seq, dn, sadd_nil, cf_loop, sl_on vs h]
/-- **(PROC-N)** -/
theorem cf_proc (w : Ws Z) (h : On i Z) (x : 𝔐.N) : cf (proc i x Z) = mp (cf x) (cf Z) := by
  refine w.ind (R := fun Z x _ _ => On i Z → cf (proc i x Z) = mp (cf x) (cf Z)) (by rdd [sig_on.ap2, fn_mp.app2, fn_proc.app3, fn_cf.app1])
    (fun x _ _ _ => by rw [proc_nil, cf_nil, mp_nil]) (fun p x _ _ h => ?_) (fun s t _ _ a b x _ _ h => ?_) (fun s r vs vr a _ x _ _ h => ?_) x 0 0 h
  · rw [proc_say, if_pos (on_say.mp h), cf_loop, cf_say, cf_say]
  · rw [on_seq] at h
    rw [proc_seq, b _ 0 0 h.2, a _ 0 0 h.1, cf_seq, mp_ad (nf_cf _) (nf_cf _) (nf_cf _)]
  · rw [on_loop] at h
    have dn : cf (sn i s) = 0 := (cf_live_ws (ws_sn vs)).mpr h
    rw [proc_loop, cf_loop]; split_ifs with k l
    · rw [(cf_live_ws vr).mpr k, mp_nil]; exact a _ 0 0 h
    · rw [(cf_live_ws vs).mpr (dead_of vs h l), nil_mp, mp_nil, cf_seq, cf_loop, dn, nil_mp, ad_nil (nf_cf _)]
    · rw [cf_loop, cf_seq, dn, ad_nil (nf_cf _), cf_loop, sl_on vs h]

/-! ### (APP) -/

theorem proc_free (w : Ws Z) (hi : ¬ Oc i Z) (hj : ¬ Oc j Z) (x : 𝔐.N) : proc i x Z = proc j x Z := by
  refine w.ind (R := fun Z x _ _ => ¬ Oc i Z → ¬ Oc j Z → proc i x Z = proc j x Z) (by rdd [sig_oc.ap2, fn_proc.app3])
    (fun x _ _ _ _ => by rw [proc_nil, proc_nil]) (fun p x _ _ hi hj => ?_) (fun s t _ _ a b x _ _ hi hj => ?_) (fun s r vs vr a _ x _ _ hi hj => ?_) x 0 0 hi hj
  · rw [oc_say] at hi hj; rw [proc_say, proc_say, if_neg hi, if_neg hj]
  · rw [oc_seq, not_or] at hi hj
    rw [proc_seq, proc_seq, a _ 0 0 hi.1 hj.1, b _ 0 0 hi.2 hj.2]
  · rw [oc_loop] at hi hj
    rw [proc_loop, proc_loop, a _ 0 0 hi hj, if_pos (not_not.mp hi), if_pos (not_not.mp hj), sn_free vs hi, sn_free vs hj]
/-- **app x Z**: Z processed at x, without the elimination of a letter. -/
noncomputable def sap (x Z : 𝔐.N) : 𝔐.N := proc Z x Z
theorem fn_sap : Fn fun v : Fin 2 → 𝔐.N => sap (v 0) (v 1) := by unfold sap; rdd [fn_proc.app3]
theorem free_self (w : Ws Z) : ¬ Oc Z Z := fun h => lt_irrefl _ (h.lt w)
theorem proc_eq_sap (w : Ws Z) (h : ¬ Oc i Z) (x : 𝔐.N) : proc i x Z = sap x Z := proc_free w h (free_self w) x
@[simp] theorem sap_nil (x : 𝔐.N) : sap x 0 = x := proc_nil _ _
@[simp] theorem sap_say (x p : 𝔐.N) : sap x (say p) = seq x (say p) := by rw [sap, proc_say, if_neg (p_lt_say p).ne]
theorem sap_seq (h : Ws s) (k : Ws t) (x : 𝔐.N) : sap x (seq s t) = sap (sap x s) t := by
  have f := free_self (ws_seq.mpr ⟨h, k⟩)
  rw [oc_seq, not_or] at f
  rw [sap, proc_seq, proc_eq_sap h f.1, proc_eq_sap k f.2]
open Classical in
theorem sap_loop (h : Ws s) (k : Ws t) (x : 𝔐.N) : sap x (loop s t) = if lv t = 0 then sap x s else seq x (loop s t) := by
  have f := free_self (ws_loop.mpr ⟨h, k⟩)
  rw [oc_loop] at f
  rw [sap, proc_loop, proc_eq_sap h f, if_pos (not_not.mp f), sn_free h f]
theorem ws_sap (h : Ws x) (k : Ws Z) : Ws (sap x Z) := ws_proc k h
/-- An append at y passes the elimination of i, if i is no base letter of Z. -/
theorem proc_sap (hy : Ws y) (w : Ws Z) (h : ¬ Oc i Z) (x : 𝔐.N) : proc i x (sap y Z) = sap (proc i x y) Z := by
  refine w.ind (R := fun Z y _ _ => ¬ Oc i Z → Ws y → proc i x (sap y Z) = sap (proc i x y) Z) (by rdd [sig_oc.ap2, sig_ws.ap1, fn_proc.app3, fn_sap.app2])
    (fun y _ _ _ _ => by rw [sap_nil, sap_nil]) (fun p y _ _ h _ => ?_) (fun s t vs vt a b y _ _ h hy => ?_) (fun s r vs vr a _ y _ _ h hy => ?_) y 0 0 h hy
  · rw [oc_say] at h; rw [sap_say, sap_say, proc_seq, proc_say, if_neg h]
  · rw [oc_seq, not_or] at h
    rw [sap_seq vs vt, sap_seq vs vt, b _ 0 0 h.2 (ws_sap hy vs), a _ 0 0 h.1 hy]
  · rw [oc_loop] at h
    rw [sap_loop vs vr, sap_loop vs vr]; split_ifs with l
    · exact a _ 0 0 h hy
    · rw [proc_seq, proc_loop, if_neg l, if_pos (not_not.mp h), sn_free vs h]
theorem sap_assoc (hy : Ws y) (w : Ws Z) (x : 𝔐.N) : sap x (sap y Z) = sap (sap x y) Z := by
  -- a number that is no base letter of y, of Z and of `sap y Z`
  have h1 : ¬ Oc (y + Z + sap y Z) (sap y Z) := fun h => (h.lt (ws_sap hy w)).not_ge le_add_self
  have h2 : ¬ Oc (y + Z + sap y Z) Z := fun h => (h.lt w).not_ge (le_add_self.trans le_self_add)
  have h3 : ¬ Oc (y + Z + sap y Z) y := fun h => (h.lt hy).not_ge (le_self_add.trans le_self_add)
  rw [← proc_eq_sap (ws_sap hy w) h1, proc_sap hy w h2, proc_eq_sap hy h3]
/-- The sum of `sap x Z` is the sum of the sums. -/
theorem sm_sap (w : Ws Z) (E x : 𝔐.N) : sm E (sap x Z) = sadd (sm E x) (sm E Z) := by
  refine w.ind (R := fun Z x _ _ => sm E (sap x Z) = sadd (sm E x) (sm E Z)) (by rdd [fn_sm.app2, fn_sap.app2, fn_sadd.app2])
    (fun x _ _ => by simp) (fun p x _ _ => by simp) (fun s t vs vt a b x _ _ => ?_) (fun s r vs vr a _ x _ _ => ?_) x 0 0
  · rw [sap_seq vs vt, b _ 0 0, a _ 0 0, sm_seq, sadd_assoc]
  · rw [sap_loop vs vr]; split_ifs with l
    · rw [a _ 0 0, sm_loop, (cf_live_ws vr).mpr l, smul_zero']
    · rw [sm_seq]
theorem cf_sap (w : Ws Z) (x : 𝔐.N) : cf (sap x Z) = ad (cf x) (cf Z) := by
  refine w.ind (R := fun Z x _ _ => cf (sap x Z) = ad (cf x) (cf Z)) (by rdd [fn_cf.app1, fn_sap.app2, fn_ad.app2])
    (fun x _ _ => by rw [sap_nil, cf_nil, ad_nil (nf_cf _)]) (fun p x _ _ => by simp) (fun s t vs vt a b x _ _ => ?_) (fun s r vs vr a _ x _ _ => ?_) x 0 0
  · rw [sap_seq vs vt, b _ 0 0, a _ 0 0, cf_seq, ad_as (nf_cf _) (nf_cf _) (nf_cf _)]
  · rw [sap_loop vs vr]; split_ifs with l
    · rw [a _ 0 0, cf_loop, (cf_live_ws vr).mpr l, mp_nil]
    · rw [cf_seq]
/-- **(SK-APP)** -/
theorem sk_sap (w : Ws t) (w' : Ws t') (h : sk fn_ident t = sk fn_ident t') (hx : sk fn_ident x = sk fn_ident x') : sk fn_ident (sap x t) = sk fn_ident (sap x' t') := by
  have h1 : ¬ Oc (t + t') t := fun h => (h.lt w).not_ge le_self_add
  have h2 : ¬ Oc (t + t') t' := fun h => (h.lt w').not_ge le_add_self
  rw [← proc_eq_sap w h1, ← proc_eq_sap w' h2]
  exact sk_proc _ _ w w' h (Cor.of fun q _ => Iff.rfl) (fun _ => rfl) hx

/-! ### Concatenated words -/

theorem app_ne (h : w ≠ 0) (z : 𝔐.N) : app w z = cons (hd w) (app (tl w) z) := by rw [app, app_ex.choose_spec.2, if_neg h]; rfl
theorem leng_app (w z : 𝔐.N) : leng (app w z) = leng w + leng z := by
  refine strong1 (R := fun w => leng (app w z) = leng w + leng z) (by rdd [fn_leng.app1, fn_app.app2]) (fun w ih => ?_) w
  by_cases h : w = 0
  · rw [h, app_nil, leng_nil, _root_.zero_add]
  · rw [app_ne h, leng_cons, ih _ (tl_lt h), leng_ne h]; ac_rfl
/-- **(S3)**: if the base letters of the second part are < d, then the word w ++ z is read by an append. -/
theorem rd_app (h : w ≠ 0) (z : 𝔐.N) (k : ∀ q, Oc q (rd (d + leng w) z) → q < d) : rd d (app w z) = sap (rd d w) (rd (d + leng w) z) := by
  refine strong2 (R := fun w d => w ≠ 0 → (∀ q, q < rd (d + leng w) z → Oc q (rd (d + leng w) z) → q < d) → rd d (app w z) = sap (rd d w) (rd (d + leng w) z))
    (by simp only [ne_eq]; rdd [fn_rd.app2, fn_leng.app1, fn_app.app2, fn_sap.app2, sig_oc.ap2]) (fun w ih d h k => ?_) w d h fun q _ => k q
  have k' (o : Oc d (rd (d + leng w) z)) : False := lt_irrefl _ (k d (o.lt (ws_rd _ _)) o)
  rw [app_ne h, rd_cons, rd_ne h]
  have e : d + leng w = d + 1 + leng (tl w) := by rw [leng_ne h]; ac_rfl
  by_cases h' : tl w = 0
  · rw [h', app_nil, rd_nil, proc_nil]
    rw [h', leng_nil, _root_.add_zero] at e
    rw [e] at k' ⊢
    exact proc_eq_sap (ws_rd _ _) k' _
  · rw [e] at k k' ⊢
    rw [ih _ (tl_lt h) _ h' fun q l o => (k q l o).trans (lt_succ_self _), proc_sap (ws_rd _ _) (ws_rd _ _) k']
end

end LogicUnity.CrossRepo.WeakBase.Skl
