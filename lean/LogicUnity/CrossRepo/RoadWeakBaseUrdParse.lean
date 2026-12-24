import LogicUnity.CrossRepo.RoadWeakBaseUrdSum

/-!
# WEAK BASE, unique reading, part 5: the parser reads each tape R_k(p), and returns a source with the same rows, in every model of RCA₀ (Theorem A, section 6 of the proof)

* `St_sound`, `Mv_sound`, **`DD_sound`** (A.1): if D(m,k,P) is defined, for a list P, then its value r has R_k(r) = P.
* `St_total`, `Mv_total`, **`DD_total`** (A.2): for legal p with |R_k(p)| ≤ |T_k| + 18 + m the value D(m,k,R_k(p)) is defined.
* **`prs_rows`**: for legal p the parser is defined at Stem ++ R₀(p), and its value is a source with the rows R₀(p).
This file does not use part 4: it does not say that the source returned has the value of p. No rank occurs.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Urd
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local irreducible] Tb Lb blk slo frs wr dat evt wid nch kfx kpc kun St pak mdt fsh mvI mvO Mv plk fxd shf std trel tunr tup tdn nod dbl Bl snc

section
variable {a b c d e i j k l m n o p q r s t w x y z A K L P Q R U V W X Y Z xs : 𝔐.N}

/-! ### Lists -/

theorem leng_tak_eq (h : Ls l) (hi : i ≤ leng l) : leng (tak l i) = i := by
  have := congrArg leng (tak_drp h i)
  rw [Skl.leng_app, ← leng_drp l i hi, add_comm] at this
  exact add_left_cancel this
theorem tak_add (h : Ls l) (hi : i ≤ leng l) (n : 𝔐.N) : tak l (i + n) = app (tak l i) (tak (drp l i) n) := by
  have := tak_app (tak l i) (drp l i) n
  rwa [tak_drp h, leng_tak_eq h hi] at this
theorem tup_app (o W a b : 𝔐.N) : tup o W (app a b) = app (tup o W a) (tup o W b) := by rw [tup, act_app, ← tup, ← tup]
theorem ls_drp (h : Ls l) (i : 𝔐.N) : Ls (drp l i) := by
  refine strong2 (R := fun l i => Ls l → Ls (drp l i)) (by rdd [fn_drp.app2, sig_ls.ap1]) (fun l ih i h => ?_) l i h
  by_cases l0 : l = 0
  · rw [l0, drp_nil]; exact ls_nil
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rwa [drp_zero]
  · rw [drp_ne l0]; exact ih _ (tl_lt l0) _ (ls_ne h l0).2
theorem fir_ne {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) {B i : 𝔐.N} (hi : i < B) (h : g i ≠ 0) : fir B g ≠ 0 := by
  rcases fir_spec hg B with ⟨j, -, -, ne, -⟩ | ⟨-, l⟩
  · exact ne
  · exact absurd (l i hi) h
theorem ecn_ne : ecn x y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  rw [ecn]; split_ifs with h
  · exact iff_of_false (fun k => k rfl) (by tauto)
  · exact iff_of_true (succ_ne_zero _) (by tauto)
theorem ecn_val (h : x ≠ 0) (k : y ≠ 0) : pd (ecn x y) = cons (pd x) (pd y) := by rw [ecn, if_neg (by tauto), pd_succ]
theorem leng_kfx (t L o xs : 𝔐.N) : leng (kfx (std t L o) xs) = leng L := by rw [kfx, std, snd_pair, fst_pair, snd_pair, tup, leng_act]
theorem kfx_eq (t L o xs : 𝔐.N) : kfx (std t L o) xs = tup o (tot xs) L := by rw [kfx, std, snd_pair, fst_pair, snd_pair]
theorem kun_eq (t L o xs V i : 𝔐.N) : kun (std t L o) xs V i = tunr (mns o (nu 4) + leng L) (tdn o (tot xs) (tak (drp V (leng L)) i)) := by
  rw [kun, kpc, leng_kfx, std, snd_pair, fst_pair, snd_pair]
theorem kpc_eq (t L o xs V i : 𝔐.N) : kpc (std t L o) xs V i = tak (drp V (leng L)) i := by rw [kpc, leng_kfx]

/-! ### The table -/

/-- The table t gives, for the codes ≤ U of lists, only sources with the right rows. -/
def Tsn (t k U : 𝔐.N) : Prop := ∀ Q, Q ≤ U → Ls Q → ent t Q ≠ 0 → RR k (pd (ent t Q)) = Q

/-! ### Soundness of the stream -/

/-- The kid named by the event e, if it is a kid, is the member number j of K. -/
def Kn (k d K j e : 𝔐.N) : Prop := hd e ≠ 0 → j < d ∧ nth K j = RR k (tl e)
open Classical in
theorem evt_sound (hV : Ls V) (V0 : V ≠ 0) (hU : V ≤ U) (ht : Tsn t k U) (hi : i < nch (std t L o) xs V) (h : evt (std t L o) xs V i ≠ 0) (hj : leng xs < d) (hK : Kn k d K (leng xs) (pd (evt (std t L o) xs V i))) :
    tak V (wid (std t L o) xs i) = pce (dat L o d K) xs (if hd (pd (evt (std t L o) xs V i)) = 0 then d + tl (pd (evt (std t L o) xs V i)) else leng xs) ∧ leng (tak V (wid (std t L o) xs i)) = wid (std t L o) xs i := by
  have lw := leng_tak_eq hV (wid_le V0 hi h)
  refine ⟨?_, lw⟩
  rw [evt] at h hK ⊢
  by_cases c : i < leng xs
  · rw [if_pos c] at h hK ⊢
    by_cases q : tak V 1 = cons (nod (snd (snd (std t L o)) + tot (tak xs i)) (snd (snd (std t L o)) + tot xs)) 0
    · rw [if_pos q, pd_succ, elk, hd_cons, if_pos rfl, tl_cons, pce_link le_self_add, wid, if_pos c, q, add_comm d, mns_ad, std, snd_pair, snd_pair]
    · exact absurd (if_neg q) h
  · rw [if_neg c] at h hK ⊢
    split_ifs at h hK ⊢ with q
    · rw [pd_succ, ekd, hd_cons] at *
      rename_i z
      exact absurd z one_ne
    · rw [pd_succ, ekd, Kn, hd_cons, tl_cons] at hK
      obtain ⟨-, g⟩ := hK one_ne
      obtain ⟨q1, q2, q3⟩ := q
      rw [kfx_eq, tup, leng_act, ← tup] at q1
      have hk : Ls (kun (std t L o) xs V (mns i (leng xs))) := by
        rw [kun_eq, tunr, tdn]; exact ls_act (ls_act (ls_tak (ls_drp hV _) _) _) _
      have hku : kun (std t L o) xs V (mns i (leng xs)) ≤ U := (kun_le _ _ _ _).trans hU
      rw [std, fst_pair, ← std] at q3 g
      rw [ht _ hku hk q3] at g
      rw [pce_kid hj, g, dbl]
      rw [kpc_eq, std, snd_pair, fst_pair, snd_pair, ← std] at q2
      have ll : leng L ≤ leng V := by
        have := congrArg leng q1
        rw [tup, leng_act] at this
        rw [← this]; exact (leng_tak _ _).1
      rw [wid, if_neg c, leng_kfx, tak_add hV ll, q1, ← q2, tup_app]
    · exact absurd rfl h
    · exact absurd rfl h

/-- **The rows of the events that the stream returns are the tape.** -/
theorem St_sound (L0 : L ≠ 0) (ht : Tsn t k U) : ∀ V xs d K : 𝔐.N, V ≤ U → Ls V → St (std t L o) xs V ≠ 0 → leng xs + leng (pd (St (std t L o) xs V)) ≤ d →
    (∀ r, r < leng (pd (St (std t L o) xs V)) → hd (nth (pd (St (std t L o) xs V)) r) ≠ 0 → nth K (leng xs + r) = RR k (tl (nth (pd (St (std t L o) xs V)) r))) →
    wr (dat L o d K) xs (pkW d (leng xs) (pd (St (std t L o) xs V))) = V := by
  have hc : fst (snd (std t L o)) ≠ 0 := by rwa [std, snd_pair, fst_pair]
  refine Skl.strong4 (by simp only [ne_eq]; tdd [sig_ls.ap1, fn_St.app3, fn_leng.app1, fn_nth.app2, fn_RR.app2, fn_wr.app3, fn_dat.app4, fn_pkW.app3]) fun V ih xs d K hU hV h hd hK => ?_
  by_cases V0 : V = 0
  · have p1 : pd (1 : 𝔐.N) = 0 := by have := pd_succ (0 : 𝔐.N); rwa [_root_.zero_add] at this
    rw [V0, St_nil, p1, pkW_nil, wr_nil]
  rw [St_def hc xs V0] at h hd hK ⊢
  obtain ⟨i, hi, e⟩ := fir_mem (g := fun i => ecn (evt (std t L o) xs V i) (St (std t L o) (snc xs (wid (std t L o) xs i)) (drp V (wid (std t L o) xs i)))) (by rdd [fn_ecn.app2, fn_evt.app4, fn_St.app3, fn_snc.app2, fn_wid.app3, fn_drp.app2]) h
  rw [← e] at h hd hK ⊢
  obtain ⟨h1, h2⟩ := ecn_ne.mp h
  rw [ecn_val h1 h2] at hd hK ⊢
  rw [leng_cons] at hd hK
  have hj : leng xs < d := (lt_succ_self _).trans_le ((add_le_add_right le_add_self _).trans hd)
  obtain ⟨a, b⟩ := evt_sound (K := K) hV V0 hU ht hi h1 hj fun n => ⟨hj, by have := hK 0 (by exact (lt_succ_le _ _).mpr _root_.zero_le); rw [nth_zero, RCA0.add_zero] at this; exact this n⟩
  have := ih _ (drp_lt V0 (wid_ne hc xs i)) (snc xs (wid (std t L o) xs i)) d K ((drp_le _ _).trans hU) (ls_drp hV _) h2 (by rw [leng_snc]; rwa [add_assoc, add_comm 1]) fun r hr n => by
    have := hK (r + 1) (add_lt_add_left hr 1)
    rw [nth_succ] at this
    rw [leng_snc, add_assoc, add_comm 1]; exact this n
  rw [leng_snc] at this
  rw [pkW_cons, wr_cons, ← a, b, this, tak_drp hV]

/-! ### Soundness of a move -/

theorem frs_eq (k P Q : 𝔐.N) : frs k P Q = app P (Lb k P Q (slo P)) := by rw [frs]
/-- The fixed rows and the renamed second piece are P ++ L_{k,P,Q}(slot P). -/
theorem fxd_app (k P Q X : 𝔐.N) : app (fxd k P) (app (trel (mns (plk k P) (nu 3)) (shf k P) Q) X) = app P (app (Lb k P Q (slo P)) X) := by
  rw [fxd, shf, plk, Lb, dbl]; simp only [app_as]
theorem ls_fxd (hP : Fr P) (k : 𝔐.N) : Ls (fxd k P) := by
  rw [fxd]; exact ls_app hP.1.1 (ls_app (gd_Tb (slo_ge _) k).1 (gd_Bl hP.1 (slo_ge _) (by rw [plk]; exact (slo_ge P).trans le_self_add)).1)
open Classical in
theorem nth_pkK (s : 𝔐.N) : leng (pkK s) = leng s ∧ ∀ r, r < leng s → nth (pkK s) r = if hd (nth s r) = 0 then 0 else tl (nth s r) :=
  nth_map (f := fun _ e => if hd e = 0 then 0 else tl e) (by tdd) (pkK_ex (𝔐 := 𝔐)).choose_spec.1 pkK_ex.choose_spec.2.1 pkK_ex.choose_spec.2.2 0 s
/-- The rows of the source made of the operands p, q and of the events s. -/
theorem fsh_sound {p q : 𝔐.N} (ht : Tsn t k U) (hZ : Z ≤ U) (lZ : Ls Z) (h : fsh t k p q Z ≠ 0) :
    RR k (pd (fsh t k p q Z)) = app (RR k p) (app (Lb k (RR k p) (RR k q) (slo (RR k p))) Z) := by
  rw [fsh] at h ⊢
  by_cases c : St (mdt t k p q) 0 Z = 0
  · exact absurd (if_pos c) h
  rw [if_neg c, pd_succ]
  rw [mdt] at c ⊢
  obtain ⟨l, n⟩ := nth_pkK (pd (St (std t (Lb k (RR k p) (RR k q) (slo (frs k (RR k p) (RR k q)))) (slo (frs k (RR k p) (RR k q)))) 0 Z))
  have := St_sound (Lb_ne0 _ _ _ _) ht Z 0 _ (Rl k (pkK (pd (St (std t (Lb k (RR k p) (RR k q) (slo (frs k (RR k p) (RR k q)))) (slo (frs k (RR k p) (RR k q)))) 0 Z)))) hZ lZ c (by rw [leng_nil, _root_.zero_add]) fun r hr g => by
    rw [leng_nil, _root_.zero_add, nth_Rl _ _ _ (by rwa [l]), n r hr, if_neg g]
  rw [leng_nil] at this
  rw [pak, RR_blk, blk, l, this]
theorem Mv_sound (lU : Ls U) (ht : Tsn t k U) (h : Mv t k U ≠ 0) : RR k (pd (Mv t k U)) = U := by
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
  have rP := ht P hP lP c.2
  have eU := tak_drp lU (leng (fxd k P))
  rw [c.1] at eU
  have hZ := drp_le U (leng (fxd k P))
  have lZ := ls_drp lU (leng (fxd k P))
  generalize drp U (leng (fxd k P)) = Z at h hZ lZ eU ⊢
  obtain ⟨j, -, e⟩ := fir_mem (g := mvI t k P Z) (fn_mvI.app5 (.const t) (.const k) (.const P) (.const Z) (.var 0)) h
  rw [← e] at h ⊢
  rw [mvI] at h ⊢
  by_cases c' : trel (mns (plk k P) (nu 3)) (shf k P) (tunr (shf k P) (tak Z j)) = tak Z j ∧ ent t (tunr (shf k P) (tak Z j)) ≠ 0
  swap; · exact absurd (if_neg c') h
  rw [if_pos c'] at h ⊢
  have rQ := ht _ ((tunr_le _ _).trans ((tak_le _ _).trans hZ)) (by rw [tunr]; exact ls_act (ls_tak lZ _) _) c'.2
  rw [fsh_sound ht ((drp_le _ _).trans hZ) (ls_drp lZ _) h, rP, rQ, ← fxd_app, c'.1, tak_drp lZ, eU]

/-- **A.1**: a source that the parser returns for a list P has the rows P. -/
theorem DD_sound : ∀ m k P : 𝔐.N, Ls P → DD m k P ≠ 0 → RR k (pd (DD m k P)) = P := by
  refine strong3 (by simp only [ne_eq]; tdd [sig_ls.ap1, fn_DD.app3, fn_RR.app2]) fun m ih k P lP h => ?_
  have p1 : pd (1 : 𝔐.N) = 0 := by have := pd_succ (0 : 𝔐.N); rwa [_root_.zero_add] at this
  rw [DD_def, dst] at h ⊢
  by_cases c : P = fac
  · rw [if_pos c, p1, RR_seed, c]
  rw [if_neg c] at h ⊢
  by_cases c' : m = 0 ∨ tak P (nu 5) ≠ fac ∨ leng P < leng (Tb k (nu 5)) + nu 19
  · exact absurd (if_pos c') h
  rw [if_neg c'] at h ⊢
  have hm : pd m < m := pd_lt fun e => c' (.inl e)
  by_cases x : Mv (mkS (P + 1) (DD (pd m) k)) k P = 0
  · rw [if_neg (not_not.mpr x)] at h ⊢
    by_cases y : DD (pd m) (k + 1) P = 0
    · exact absurd (if_pos y) h
    · rw [if_neg y, pd_succ, RR_rai]; exact ih _ hm _ _ lP y
  · rw [if_pos x]
    have v (Q : 𝔐.N) (hQ : Q ≤ P) := (mkS_spec (fn_DD.app3 (.const (pd m)) (.const k) (.var 0)) (P + 1)).2.2 Q ((lt_succ_le _ _).mpr hQ)
    exact Mv_sound lP (fun Q hQ lQ g => by rw [v Q hQ] at g ⊢; exact ih _ hm _ _ lQ g) x

/-! ### Completeness of the stream -/

theorem evt_link (hs : s < leng xs) (R : 𝔐.N) : evt (std t L o) xs (cons (nod (o + tot (tak xs s)) (o + tot xs)) R) s ≠ 0 := by
  have a : tak (cons (nod (o + tot (tak xs s)) (o + tot xs)) R) 1 = cons (nod (o + tot (tak xs s)) (o + tot xs)) 0 := by
    have := tak_cons (nod (o + tot (tak xs s)) (o + tot xs)) R 0; rwa [_root_.zero_add, tak_zero] at this
  rw [evt, if_pos hs, std, snd_pair, snd_pair, if_pos a]; exact succ_ne_zero _
/-- The rows of the kid A after the fixed rows are found again. -/
theorem kun_kid (hA : Wt A) (L o xs R : 𝔐.N) : tak (drp (app (tup o (tot xs) L) (app (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) A)) R)) (leng L)) (leng A) = tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) A) := by
  have a : leng (tup o (tot xs) L) = leng L := by rw [tup, leng_act]
  have b : leng (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) A)) = leng A := by rw [tup, leng_act, trel, leng_act]
  have c := drp_leng (tup o (tot xs) L) (app (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) A)) R)
  have d := tak_leng (wt_up (wt_rel hA (mns o (nu 3)) (mns o (nu 4) + leng L)) o (tot xs)).1 R
  rw [a] at c; rw [b] at d
  rw [c, d]
theorem evt_kid (hL : Ls L) (hA : Wt A) (R : 𝔐.N) (h : ent t A ≠ 0) :
    evt (std t L o) xs (app (tup o (tot xs) L) (app (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) A)) R)) (leng xs + leng A) ≠ 0 := by
  have u : kun (std t L o) xs (app (tup o (tot xs) L) (app (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) A)) R)) (leng A) = A := by
    rw [kun_eq, kun_kid hA, dn_up _ _ (wt_rel hA _ _), unr_rel _ _ hA]
  have q : tak (app (tup o (tot xs) L) (app (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) A)) R)) (leng (kfx (std t L o) xs)) = kfx (std t L o) xs := by
    rw [kfx_eq]; exact tak_leng (by rw [tup]; exact ls_act hL _) _
  rw [evt, if_neg le_self_add.not_gt, add_comm (leng xs), mns_ad, u, kpc_eq, kun_kid hA]
  rw [if_pos ⟨q, by rw [std, snd_pair, fst_pair, snd_pair], by rwa [std, fst_pair]⟩]
  exact succ_ne_zero _
/-- The table is defined at each rows R_k(p), p legal, that has a code ≤ U and less than |U| rows. -/
def Tcp (t k U : 𝔐.N) : Prop := ∀ p, Leg p → RR k p ≤ U → leng (RR k p) < leng U → ent t (RR k p) ≠ 0
theorem St_total (hL : Ls L) (L0 : L ≠ 0) (hK : ∀ i, i < d → Leg (nth K i)) (dK : d = leng K) (ht : Tcp t k U) : ∀ w xs : 𝔐.N, Skl.Scp (d + leng xs) w → wr (dat L o d (Rl k K)) xs w ≤ U → leng (wr (dat L o d (Rl k K)) xs w) ≤ leng U →
    St (std t L o) xs (wr (dat L o d (Rl k K)) xs w) ≠ 0 := by
  have hc : fst (snd (std t L o)) ≠ 0 := by rwa [std, snd_pair, fst_pair]
  refine strong2 (by simp only [ne_eq]; rdd [Skl.sig_scp.ap2, fn_St.app3, fn_leng.app1, fn_wr.app3]) fun w ih xs hw hU lU => ?_
  by_cases w0 : w = 0
  · rw [w0, wr_nil, St_nil]; exact one_ne
  have V0 : wr (dat L o d (Rl k K)) xs w ≠ 0 := by
    rw [wr_ne0 w0]; refine app_ne0 (fun e => ?_) _
    rcases lt_or_ge (hd w) d with h | h
    · have := congrArg leng e; rw [leng_kid h, leng_nil] at this
      exact L0 (leng_eq_zero.mp (le_antisymm (le_self_add.trans this.le) _root_.zero_le))
    · rw [pce_link h] at e; exact cons_ne _ _ e
  have q := hw 0 (Skl.zero_lt_leng w0)
  rw [Skl.nth_hd w0, RCA0.add_zero] at q
  -- one choice that succeeds is enough
  have key (i : 𝔐.N) (hi : i < nch (std t L o) xs (wr (dat L o d (Rl k K)) xs w)) (e1 : evt (std t L o) xs (wr (dat L o d (Rl k K)) xs w) i ≠ 0) (e2 : wid (std t L o) xs i = leng (pce (dat L o d (Rl k K)) xs (hd w))) :
      St (std t L o) xs (wr (dat L o d (Rl k K)) xs w) ≠ 0 := by
    rw [St_def hc xs V0]
    refine fir_ne (by rdd [fn_ecn.app2, fn_evt.app4, fn_St.app3, fn_snc.app2, fn_wid.app3, fn_drp.app2]) hi (ecn_ne.mpr ⟨e1, ?_⟩)
    have d1 : drp (wr (dat L o d (Rl k K)) xs w) (wid (std t L o) xs i) = wr (dat L o d (Rl k K)) (snc xs (leng (pce (dat L o d (Rl k K)) xs (hd w)))) (tl w) := by rw [e2, wr_ne0 w0, drp_leng]
    rw [d1, e2]
    refine ih _ (tl_lt w0) _ (by rw [leng_snc, ← add_assoc]; exact hw.tl w0) (by rw [← d1]; exact (drp_le _ _).trans hU) ?_
    rw [wr_ne0 w0, Skl.leng_app] at lU; exact le_add_self.trans lU
  rcases lt_or_ge (hd w) d with h | h
  · have hl := hK _ h
    have eA : nth (Rl k K) (hd w) = RR k (nth K (hd w)) := nth_Rl _ _ _ (dK ▸ h)
    have wA := (fr_RR _ hl k).1
    have eV : wr (dat L o d (Rl k K)) xs w = app (tup o (tot xs) L) (app (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) (RR k (nth K (hd w))))) (wr (dat L o d (Rl k K)) (snc xs (leng (pce (dat L o d (Rl k K)) xs (hd w)))) (tl w))) := by
      rw [wr_ne0 w0, ← eA, pce_kid h, dbl, tup_app, app_as]
    have hu : RR k (nth K (hd w)) ≤ U := by
      have := kun_le (std t L o) xs (wr (dat L o d (Rl k K)) xs w) (leng (RR k (nth K (hd w))))
      rw [kun_eq] at this
      conv_lhs at this => rw [eV, kun_kid wA, dn_up _ _ (wt_rel wA _ _), unr_rel _ _ wA]
      exact this.trans hU
    have hv : leng (RR k (nth K (hd w))) < leng U := by
      refine lt_of_lt_of_le ?_ lU
      rw [wr_ne0 w0, Skl.leng_app, leng_kid h, eA]
      exact (lt_add_of_pos_left _ (Skl.zero_lt_leng L0)).trans_le le_self_add
    refine key (leng xs + leng (RR k (nth K (hd w)))) ?_ ?_ ?_
    · rw [nch, leng_kfx]
      refine (lt_succ_le _ _).mpr (add_le_add_right ?_ _)
      have a : leng (tup o (tot xs) L) = leng L := by rw [tup, leng_act]
      rw [eV, ← a, drp_leng, a, Skl.leng_app, tup, leng_act, trel, leng_act]; exact le_self_add
    · rw [eV]; exact evt_kid hL wA _ (ht _ hl hu hv)
    · rw [wid, if_neg le_self_add.not_gt, leng_kfx, add_comm (leng xs), mns_ad, leng_kid h, eA]
  · have hs : mns (hd w) d < leng xs := by rw [← mns_add h] at q; exact lt_of_add_lt_add_left q
    refine key (mns (hd w) d) ?_ ?_ ?_
    · rw [nch, add_assoc]; exact hs.trans_le le_self_add
    · rw [wr_ne0 w0, pce_link h, app_cons, app_nil]; exact evt_link hs _
    · rw [wid, if_pos hs, leng_link h]

/-! ### Completeness of a move, and of the parser -/

theorem Mv_total {p q K w : 𝔐.N} (hm : Leg (mov p q K w)) (hU : U = RR k (mov p q K w)) (hs : Tsn t k U) (ht : Tcp t k U) : Mv t k U ≠ 0 := by
  obtain ⟨hp, hq, ⟨-, hK⟩, -, hw⟩ := leg_mov.mp hm
  have fP := fr_RR p hp k; have fQ := fr_RR q hq k
  have lU : Ls U := by rw [hU]; exact (fr_RR _ hm k).1.1
  rw [RR_blk] at hU
  have hU' := hU
  rw [← fxd_app] at hU'
  -- the first piece
  have a1 : tak U (leng (RR k p)) = RR k p := by rw [hU]; exact tak_leng fP.1.1 _
  have l1 : leng (RR k p) < leng U := by rw [hU, Skl.leng_app]; exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  have u1 : RR k p ≤ U := by conv_lhs => rw [← a1]
                             exact tak_le _ _
  have t1 := ht p hp u1 l1
  have b1 : tak U (leng (fxd k (RR k p))) = fxd k (RR k p) := (congrArg (tak · (leng (fxd k (RR k p)))) hU').trans (tak_leng (ls_fxd fP k) _)
  have b2 : drp U (leng (fxd k (RR k p))) = app (trel (mns (plk k (RR k p)) (nu 3)) (shf k (RR k p)) (RR k q)) (blk k (RR k p) (RR k q) K w) := (congrArg (drp · (leng (fxd k (RR k p)))) hU').trans (drp_leng _ _)
  rw [Mv]
  refine fir_ne (g := fun i => mvO t k U (tak U i)) (fn_mvO.app4 (.const t) (.const k) (.const U) (by rdd [fn_tak.app2])) l1 ?_
  rw [a1, mvO, if_pos ⟨b1, t1⟩]
  have hZ := drp_le U (leng (fxd k (RR k p)))
  have lZ : leng (drp U (leng (fxd k (RR k p)))) ≤ leng U := by
    have := congrArg leng (tak_drp lU (leng (fxd k (RR k p)))); rw [Skl.leng_app] at this; exact le_add_self.trans this.le
  generalize drp U (leng (fxd k (RR k p))) = Z at b2 hZ lZ ⊢
  -- the second piece
  have lr : leng (trel (mns (plk k (RR k p)) (nu 3)) (shf k (RR k p)) (RR k q)) = leng (RR k q) := by rw [trel, leng_act]
  have c1 : tak Z (leng (RR k q)) = trel (mns (plk k (RR k p)) (nu 3)) (shf k (RR k p)) (RR k q) := by rw [b2, ← lr]; exact tak_leng (wt_rel fQ.1 _ _).1 _
  have c2 : drp Z (leng (RR k q)) = blk k (RR k p) (RR k q) K w := by rw [b2, ← lr]; exact drp_leng _ _
  have c3 : tunr (shf k (RR k p)) (tak Z (leng (RR k q))) = RR k q := by rw [c1, unr_rel _ _ fQ.1]
  have u2 : RR k q ≤ U := by conv_lhs => rw [← c3]
                             exact (tunr_le _ _).trans ((tak_le _ _).trans hZ)
  have l2 : leng (RR k q) < leng U := by
    rw [hU, Skl.leng_app, Skl.leng_app, leng_Lb]
    exact lt_add_of_pos_of_le ((nu_lt (i := 0) (by decide)).trans_le fP.2.2.2) (le_trans (le_add_self.trans le_add_self) (le_add_self.trans le_self_add))
  have t2 := ht q hq u2 l2
  refine fir_ne (fn_mvI.app5 (.const t) (.const k) (.const _) (.const Z) (.var 0)) (i := leng (RR k q)) ((lt_succ_le _ _).mpr ?_) ?_
  · rw [b2, Skl.leng_app, lr]; exact le_self_add
  rw [mvI, c3, c1, if_pos ⟨rfl, t2⟩, c2, fsh, mdt, hs _ u1 fP.1.1 t1, hs _ u2 fQ.1.1 t2]
  -- the blocks
  have := St_total (o := slo (frs k (RR k p) (RR k q))) (gd_Lb fP.1 fQ.1 (slo_ge (frs k (RR k p) (RR k q))) k).1 (Lb_ne0 _ _ _ _) hK rfl ht w 0 (by rw [leng_nil, RCA0.add_zero]; exact hw)
    (by rw [← blk, ← c2]; exact (drp_le _ _).trans hZ) (by rw [← blk]; refine le_trans ?_ lZ; rw [b2, Skl.leng_app]; exact le_add_self)
  rw [← blk] at this
  rw [if_neg this]; exact succ_ne_zero _

/-- The tape of a legal source at level k is F, or has at least |T_k| + 19 rows. -/
theorem RR_long : ∀ p k : 𝔐.N, Leg p → RR k p = fac ∨ tbl k + nu 19 ≤ leng (RR k p) := by
  refine strong2 (by tdd [sig_leg.ap1, fn_RR.app2, fn_tbl.app1, fn_leng.app1]) fun p ih k h => ?_
  rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, -, -⟩
  · exact .inl (RR_seed k)
  · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    rw [e, RR_rai]
    exact (ih _ (tl_lt p0) (k + 1) l).imp_right fun h => (add_le_add_left (tbl_mono le_self_add) _).trans h
  · right
    have h1 := (fr_RR _ l1 k).2.2.2; have h2 := (fr_RR _ l2 k).2.2.2
    rw [e, RR_blk, Skl.leng_app, Skl.leng_app, leng_Lb]
    have : tbl k + nu 19 = nu 5 + (tbl k + (nu 4 + (nu 5 + nu 5))) := by
      rw [show (nu 19 : 𝔐.N) = nu 5 + (nu 4 + (nu 5 + nu 5)) by rw [← nu_add 5 5, ← nu_add 4 10, ← nu_add 5 14]]; ac_rfl
    rw [this]
    exact add_le_add h1 ((add_le_add_right (add_le_add_right (add_le_add h1 h2) _) _).trans le_self_add)

/-- **A.2**: the parser is defined at the rows of each legal source, if the fuel is large enough. -/
theorem DD_total : ∀ m p k : 𝔐.N, Leg p → leng (RR k p) ≤ tbl k + nu 18 + m → DD m k (RR k p) ≠ 0 := by
  refine strong3 (by simp only [ne_eq]; rdd [sig_leg.ap1, fn_RR.app2, fn_tbl.app1, fn_leng.app1, fn_DD.app3]) fun m ih p k h l => ?_
  rw [DD_def, dst]
  by_cases c : RR k p = fac
  · rw [if_pos c]; exact one_ne
  have g := (RR_long p k h).resolve_left c
  have m0 : m ≠ 0 := by
    rintro rfl
    rw [RCA0.add_zero] at l
    exact (add_lt_add_right (nu_lt (𝔐 := 𝔐) (i := 18) (j := 19) (by decide)) (tbl k)).not_ge (g.trans l)
  obtain ⟨m', rfl⟩ := (zero_or_succ m).resolve_left m0
  rw [pd_succ] at *
  have f := fr_RR p h k
  have c' : ¬ (m' + 1 = 0 ∨ tak (RR k p) (nu 5) ≠ fac ∨ leng (RR k p) < leng (Tb k (nu 5)) + nu 19) := by
    rw [leng_Tb]; push Not; exact ⟨succ_ne_zero _, f.2.2.1, g⟩
  rw [if_neg c, if_neg c']
  rcases leg_iff.mp h with rfl | ⟨e, l1⟩ | ⟨e, -⟩
  · exact absurd (RR_seed k) c
  · have : DD m' (k + 1) (RR k p) ≠ 0 := by
      have r : RR k p = RR (k + 1) (tl p) := by conv_lhs => rw [e, RR_rai]
      rw [r] at l ⊢
      refine ih _ (lt_succ_self _) _ _ l1 (l.trans ?_)
      have one : (1 : 𝔐.N) ≤ nu 6 := by rw [show (1 : 𝔐.N) = nu 1 by simp [nu]]; exact nu_mono (by decide)
      rw [tbl_succ, show tbl k + nu 18 + (m' + 1) = tbl k + 1 + nu 18 + m' by ac_rfl]
      exact add_le_add_left (add_le_add_left (add_le_add_right one _) _) _
    split_ifs with x
    · exact x
    · exact succ_ne_zero _
  · have v (Q : 𝔐.N) (hQ : Q ≤ RR k p) := (mkS_spec (fn_DD.app3 (.const m') (.const k) (.var 0)) (RR k p + 1)).2.2 Q ((lt_succ_le _ _).mpr hQ)
    have x : Mv (mkS (RR k p + 1) (DD m' k)) k (RR k p) ≠ 0 := by
      refine Mv_total (e ▸ h) (by conv_lhs => rw [e]) (fun Q hQ lQ g => ?_) fun q hq hu hl => ?_
      · rw [v Q hQ] at g ⊢; exact DD_sound _ _ _ lQ g
      · rw [v _ hu]; exact ih _ (lt_succ_self _) _ _ hq ((lt_succ_le _ _).mp (by rw [add_assoc]; exact hl.trans_le l))
    rw [if_pos x]; exact x

theorem ls_stm : Ls (stm : 𝔐.N) ∧ leng (stm : 𝔐.N) = nu 3 := by
  constructor
  · simp only [stm, li, ls_cons]; exact ls_nil
  · simp only [stm, li, leng_cons, leng_nil, nu]
/-- **Theorem A.** For legal p the parser is defined at Stem ++ R₀(p), and the source that it returns has the rows R₀(p). -/
theorem prs_rows {p : 𝔐.N} (h : Leg p) : prs (app stm (RR 0 p)) ≠ 0 ∧ RR 0 (srcT (app stm (RR 0 p))) = RR 0 p := by
  have a : tak (app stm (RR 0 p)) (nu 3) = stm := by rw [← ls_stm.2]; exact tak_leng ls_stm.1 _
  have b : drp (app stm (RR 0 p)) (nu 3) = RR 0 p := by rw [← ls_stm.2]; exact drp_leng _ _
  have c : prs (app stm (RR 0 p)) = DD (mns (leng (RR 0 p)) (nu 20)) 0 (RR 0 p) := by rw [prs, if_pos a, b]
  have d : DD (mns (leng (RR 0 p)) (nu 20)) 0 (RR 0 p) ≠ 0 := by
    refine DD_total _ p 0 h ?_
    rw [tbl_zero, ← nu_add 2 18]
    rcases le_or_gt (nu 20) (leng (RR 0 p)) with q | q
    · exact (mns_add q).ge
    · exact q.le.trans le_self_add
  exact ⟨by rwa [c], by rw [srcT, c]; exact DD_sound _ _ _ (fr_RR p h 0).1.1 d⟩
end

end LogicUnity.CrossRepo.WeakBase.Urd
