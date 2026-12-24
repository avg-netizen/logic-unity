import LogicUnity.CrossRepo.RoadWeakBaseNextEpsMap
import LogicUnity.CrossRepo.RoadWeakBaseCovOrdNot

/-!
# WEAK BASE, the well-order that belongs to the covering, part 2: from notations over M to canonical codes, in every model of RCA₀

`kk p`: the move of two seeds over the sum with the one term p·ω^ω (word 0 1 2). The map `KK` from notations to canonical sources:
* 0 ↦ the empty move; ε_u ↦ kk of the source of the term of u (`QM`, `J`); K ↦ kk (kk (empty move)); ω^x + r ↦ the move of KK x, KK r over the sum with the one term (empty move)·ω.
* `KK_can`: these sources are canonical. `kk_no`: the tree of a sum with the exponent ω^ω goes into no tree of a term over c, g, h, f, since there each such exponent is ω.
* **`KK_refl`: if the tree of KK a is embedded in that of KK b, then a ≤ b**, for notations in normal form.
* **`next_of_covc`**: if each sequence of canonical codes has a good pair under covering, then no sequence of notations in normal form descends. **`mo_of_n0`**: if no sequence of notations below K descends, then no sequence in M descends.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Cvo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b r s t u v w n p q U V : 𝔐.N}
open RCA0 Ktc Swo
open Ksw (J fn_J J_leg J_val J_can J_cc w01 rd_w01 Z fn_Z Z_cc Z_ff Z_hh Z_gg Z_refl sig_fou)
open Kcn (tid_red o1_ne rd01 digs_one mns_self)
open Uni (Fou fo_iff)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The word 0 1 2 -/

/-- The word of the exponent ω for one kid. -/
def w02 : 𝔐.N := cons 0 (cons 1 (cons (1 + 1) 0))
/-- The number ω as an exponent. -/
def oo : 𝔐.N := om (om 0 0 0) 0 0
theorem oo_ne : (oo : 𝔐.N) ≠ 0 := om_ne _ _ _
/-- How the word is read: (k ; nil)^(link^link). -/
theorem rd02 : rd 1 (w02 : 𝔐.N) = loop (seq (say 0) 0) (loop (say 1) (say 0)) := by
  rw [w02, rd_cons, rd_cons, rd_cons, rd_nil, proc_nil, proc_say, if_pos rfl, proc_loop, lv_say, if_neg one_ne, sl_say, if_pos rfl, lv_say, if_neg one_ne, sn_say, if_pos rfl]
theorem thr0 : (0 : 𝔐.N) < thr := (Ktc.zero_lt_one'.trans (lt_succ_self _)).trans (lt_succ_self _)
/-- How it is written. -/
theorem digs_oo (o : 𝔐.N) : digs 1 0 (tm o oo 0) = w02 := by
  have p1 : pwW (om 0 0 0 : 𝔐.N) = cons 0 0 := by
    rw [pwW_om, pwW_zero, whi_nil, cps_succ, cps_zero, wjoin, wjoin, wsh_nil, wsh_cons, wsh_nil, if_pos thr0, app_nil, app_cons, app_nil]
  have p2 : pwW (oo : 𝔐.N) = cons 0 (cons thr 0) := by
    rw [oo, pwW_om, p1, pwW_zero, whi_cons, whi_nil, if_pos rfl, cps_succ, cps_zero, wjoin, wjoin, wsh_nil, wsh_cons, wsh_cons, wsh_nil, if_pos thr0, if_neg (lt_irrefl _), app_nil, leng_nil, RCA0.add_zero, app_cons, app_cons, app_nil]
  rw [digs_tm, digs_nil, wjoin, wsh_nil, dig, p2, wtg_cons, wtg_cons, wtg_nil, if_pos thr0, if_neg (lt_irrefl _), mns_self, RCA0.add_zero, app_cons, app_cons, app_cons, app_nil]; rfl

/-! ### The sources -/

/-- **The move of two seeds over p·ω^ω.** -/
def kk (p : 𝔐.N) : 𝔐.N := mov 0 0 (cons p 0) w02
theorem leg_kk (h : Leg p) : Leg (kk p) := by
  rw [kk, leg_mov, leng1]
  exact ⟨leg_seed, leg_seed, ⟨ls1 _, all1 h⟩, ls_cons.mpr (ls2 _ _), scp_cons Ktc.zero_lt_one' (scp_cons (lt_succ_self _) (scp_cons (lt_succ_self _) (scp_nil _)))⟩
theorem cp_kk : cp n (kk p) = mv n 0 0 (tm (cp n p + 1) oo 0) := by
  have e : mp (om 0 0 0) (om 0 0 0) = (oo : 𝔐.N) := by rw [mp, if_neg o1_ne, if_neg o1_ne, ex_om, ad_zero]; rfl
  rw [kk, cp_mov, cp_seed, leng1, rd02, sm_loop, sm_seq, sm_say, sm_nil, sadd_nil, cpl_cons, cpl_nil, leng1, if_pos Ktc.zero_lt_one', nth_zero, cf_loop, cf_say, cf_say, e, smul_pos oo_ne, ad_zero]
/-- What is needed of a source: its value is tidy, and its real form is the source. -/
def Gs (p : 𝔐.N) : Prop := Leg p ∧ tid (cp 0 p) = cp 0 p ∧ rea 0 (cp 0 p) = p
theorem gs_J (h : Fou t) : Gs (J 0 t) := ⟨J_leg h 0, (J_val h 0).2⟩
theorem gs_kk (h : Gs p) : Gs (kk p) := by
  refine ⟨leg_kk h.1, ?_, ?_⟩ <;> rw [cp_kk]
  · exact tid_red oo_ne tid_seed tid_seed h.2.1
  · rw [rea_mv, rea_seed, real_some, real_nil, h.2.2, mns_self, rais_zero, show leng (tm (cp 0 p + 1) oo (0 : 𝔐.N)) = 1 from leng1 _, digs_oo, kk]
/-- The move of p, q over (empty move)·ω. -/
noncomputable def fk (p q : 𝔐.N) : 𝔐.N := mov p q (cons (J 0 cc) 0) w01
theorem gs_fk (hp : Gs p) (hq : Gs q) : Gs (fk p q) := by
  have hc : Gs (J 0 (cc : 𝔐.N)) := gs_J fou_cc
  have e : cp 0 (fk p q) = mv 0 (cp 0 p) (cp 0 q) (tm (cp 0 (J 0 cc) + 1) (om 0 0 0) 0) := by
    rw [fk, w01, cp_mov, leng1, rd01, sm_loop, sm_say, cpl_cons, cpl_nil, leng1, if_pos Ktc.zero_lt_one', nth_zero, cf_say, smul_pos o1_ne, ad_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [fk, leg_mov, leng1]
    exact ⟨hp.1, hq.1, ⟨ls1 _, all1 hc.1⟩, ls2 _ _, scp_cons Ktc.zero_lt_one' (scp_cons (lt_succ_self _) (scp_nil _))⟩
  · rw [e]; exact tid_red o1_ne hp.2.1 hq.2.1 hc.2.1
  · rw [e, rea_mv, hp.2.2, hq.2.2, real_some, real_nil, hc.2.2, mns_self, rais_zero, show leng (tm (cp 0 (J 0 cc) + 1) (om 0 0 0) (0 : 𝔐.N)) = 1 from leng1 _, digs_one]; rfl

open Classical in
theorem KK_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    ∀ a, F a = if a = 0 then J 0 cc else if hd a = 0 then (if tl a = 0 then kk (kk (J 0 cc)) else kk (J 0 (QM (pd (tl a))))) else fk (F (ee a)) (F (rr a)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun a s => if a = 0 then J 0 cc else if hd a = 0 then (if tl a = 0 then kk (kk (J 0 cc)) else kk (J 0 (QM (pd (tl a))))) else fk (ent s (ee a)) (ent s (rr a)))
    (by unfold kk fk mov w01 w02; tdd [fn_J.app2, fn_QM.app1, fn_ee.app1, fn_rr.app1])
  refine ⟨F, hF, fun a => ?_⟩
  obtain ⟨s, h, val⟩ := e a
  rw [h]; split_ifs with a0 k l
  · rfl
  · rfl
  · rfl
  · rw [val _ (ee_lt a0 k), val _ (rr_lt a0)]
/-- **The canonical source of a notation.** -/
noncomputable def KK (a : 𝔐.N) : 𝔐.N := KK_ex.choose a
theorem fn_KK : Fn fun v : Fin 1 → 𝔐.N => KK (v 0) := KK_ex.choose_spec.1
theorem KK_zero : KK (0 : 𝔐.N) = J 0 cc := by rw [KK, KK_ex.choose_spec.2, if_pos rfl]
theorem KK_K : KK (aA 0 : 𝔐.N) = kk (kk (J 0 cc)) := by rw [KK, KK_ex.choose_spec.2, if_neg aA_ne, if_pos hd_aA, if_pos tl_aA]
theorem KK_mo (U : 𝔐.N) : KK (aA (U + 1)) = kk (J 0 (QM U)) := by
  rw [KK, KK_ex.choose_spec.2, if_neg aA_ne, if_pos hd_aA, if_neg (by rw [tl_aA]; exact succ_ne_zero _), tl_aA, pd_succ]
theorem KK_sm (x r : 𝔐.N) : KK (sm x r) = fk (KK x) (KK r) := by
  rw [KK, KK_ex.choose_spec.2, if_neg sm_ne, if_neg (by rw [hd_sm]; exact succ_ne_zero _), ee_sm, rr_sm]; rfl
theorem gs_KK (h : NFW a) : Gs (KK a) := by
  refine strong1 (R := fun a => NFW a → Gs (KK a)) (by unfold Gs; rdd [sig_nfw.ap1, sig_leg.ap1, fn_tid.app1, fn_cp.app2, fn_rea.app2, fn_KK.app1]) (fun a ih h => ?_) a h
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, h2, -⟩
  · rw [KK_zero]; exact gs_J fou_cc
  · rw [KK_K]; exact gs_kk (gs_kk (gs_J fou_cc))
  · rw [KK_mo]; exact gs_kk (gs_J (fou_QM _))
  · rw [KK_sm]; exact gs_fk (ih x (sm_lt x r).1 h1) (ih r (sm_lt x r).2 h2)
/-- **The sources KK a are canonical.** -/
theorem KK_can (h : NFW a) : can (KK a) = KK a := by rw [can, (gs_KK h).2.1, (gs_KK h).2.2]

/-! ### Their trees -/

/-- The tree of the exponent ω^ω. -/
def Ew : 𝔐.N := node 1 (atom 1) (atom 1) (atom 0)
theorem ts_kk (p : 𝔐.N) : Rco.ts (kk p) = node (1 + 1) cc cc (node 1 (node 0 (Rco.ts p) (atom 0) (atom 0)) Ew (atom 0)) := by
  have l : lv (seq (say 0) (0 : 𝔐.N)) ≠ 0 := (lv_seq (s := say 0) (t := 0)).mpr (.inl (by rw [lv_say]; exact one_ne))
  rw [kk, Rco.ts_mov, Rco.ts_seed, leng1, rd02, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, sA_loop, if_neg l, sA_seq, sA_say, sA_nil, sA_loop, lv_say, if_neg one_ne, sA_say', sA_say', leng1, if_pos Ktc.zero_lt_one', nth_zero]; rfl
/-- The tree of a notation. -/
noncomputable def TT (a : 𝔐.N) : 𝔐.N := Rco.ts (KK a)
theorem fn_TT : Fn fun v : Fin 1 → 𝔐.N => TT (v 0) := by unfold TT; exact Rco.fn_ts.app1 fn_KK
/-- The tree of kk p for a source with the tree z. -/
def Tk (z : 𝔐.N) : 𝔐.N := node (1 + 1) cc cc (node 1 (node 0 z (atom 0) (atom 0)) Ew (atom 0))
/-- The tree of the empty move. -/
def T0 : 𝔐.N := node (1 + 1) cc cc (atom 0)
theorem TT_zero : TT (0 : 𝔐.N) = T0 := by rw [TT, KK_zero]; exact Z_cc
theorem TT_K : TT (aA 0 : 𝔐.N) = Tk (Tk T0) := by rw [TT, KK_K, ts_kk, ts_kk, show Rco.ts (J 0 (cc : 𝔐.N)) = T0 from Z_cc]; rfl
theorem TT_mo (U : 𝔐.N) : TT (aA (U + 1)) = Tk (Z 0 (QM U)) := by rw [TT, KK_mo, ts_kk]; rfl
theorem TT_sm (x r : 𝔐.N) : TT (sm x r) = node (1 + 1) (TT x) (TT r) (node 1 T0 (atom 1) (atom 0)) := by
  have l : lv (say (0 : 𝔐.N)) ≠ 0 := by rw [lv_say]; exact one_ne
  rw [TT, KK_sm, fk, w01, Rco.ts_mov, leng1, rd01, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, sA_loop, if_neg l, sA_say, sA_say', leng1, if_pos Ktc.zero_lt_one', nth_zero, show Rco.ts (J 0 (cc : 𝔐.N)) = T0 from Z_cc]; rfl
/-- Each of these trees is a node with the symbol of a move. -/
theorem TT_root (h : NFW a) : ∃ x y z, TT a = node (1 + 1) x y z := by
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, -⟩
  exacts [⟨_, _, _, TT_zero⟩, ⟨_, _, _, TT_K⟩, ⟨_, _, _, TT_mo U⟩, ⟨_, _, _, TT_sm x r⟩]

/-! ### What goes into what -/

theorem mv_Ew : ¬ Emb (node (1 + 1) x y z) (Ew : 𝔐.N) := fun h => by
  rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
  exacts [not_atom h, not_atom h, not_atom h, two_ne.2 h]
/-- A move goes into Tk z at the root or into z. -/
theorem mv_Tk (h : Emb (node (1 + 1) x y z) (Tk b)) : Emb (node (1 + 1) x y z) b ∨ (Emb x cc ∧ Emb y cc ∧ Emb z (node 1 (node 0 b (atom 0) (atom 0)) Ew (atom 0))) := by
  rcases emb_nn.mp h with (h | h | h) | ⟨-, h⟩
  · exact absurd h not_atom
  · exact absurd h not_atom
  · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [.inl h, absurd h not_atom, absurd h not_atom, absurd h two_ne.1]
    · exact absurd h mv_Ew
    · exact absurd h not_atom
    · exact absurd h two_ne.2
  · exact .inr h
/-- Tk a into Tk b only if a into b. -/
theorem Tk_Tk (h : Emb (Tk a) (Tk b)) : Emb a b := by
  have n := (lab_ne (𝔐 := 𝔐)).1
  have sub {t : 𝔐.N} (h : Emb (node 1 (node 0 a (atom 0) (atom 0)) Ew (atom 0)) t) : Emb a t := (emb_sub (emb_sub h).1).1
  rcases mv_Tk h with h | ⟨-, -, h⟩
  · exact sub (emb_sub h).2.2
  · rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [sub h, absurd h not_atom, absurd h not_atom, absurd h.symm n]
    · rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h not_atom]
    · exact absurd h not_atom
    · rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      exacts [(emb_sub h).1, absurd h not_atom, absurd h not_atom, h]
/-- **A sum with the exponent ω^ω goes into no tree of a term over c, g, h, f.** -/
theorem kk_no (h : Fou t) (n : 𝔐.N) : ¬ Emb (node 1 x Ew (atom 0)) (Z n t) := by
  generalize hX : x = X
  refine strong2 (R := fun t n => Fou t → ¬ Emb (node 1 X Ew (atom 0)) (Z n t)) (by rdd [sig_fou.ap1, sig_emb.ap2, fn_Z.app2]) (fun t ih n h e => ?_) t n h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  rcases fo_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [Z_cc] at e
    rcases emb_nn.mp e with (e | e | e) | ⟨e, -⟩
    exacts [not_atom e, not_atom e, not_atom e, n4 e]
  · rw [Z_gg a] at e
    rcases emb_nn.mp e with (e | e | e) | ⟨e, -⟩
    exacts [not_atom e, not_atom e, ih x (lt_node _ _ _ _).2.2 _ a e, n5 e]
  · obtain ⟨p, q, pq, eZ⟩ := Z_hh n x y
    have hp : ¬ Emb (node 1 X Ew (atom 0)) (Z n p) := by
      rcases pq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [ih _ (lt_node _ _ _ _).1 n a, ih _ (lt_node _ _ _ _).2.1 n b]
    have hq : ¬ Emb (node 1 X Ew (atom 0)) (Z n q) := by
      rcases pq with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [ih _ (lt_node _ _ _ _).2.1 n b, ih _ (lt_node _ _ _ _).1 n a]
    rw [eZ] at e
    rcases emb_nn.mp e with (e | e | e) | ⟨e, -⟩
    · exact not_atom e
    · exact not_atom e
    · rcases emb_nn.mp e with (e | e | e) | ⟨e, -⟩
      exacts [hp e, hq e, not_atom e, n1 e.symm]
    · exact n4 e
  · rw [Z_ff] at e
    rcases emb_nn.mp e with (e | e | e) | ⟨e, -⟩
    · exact ih x (lt_node _ _ _ _).1 n a e
    · exact ih y (lt_node _ _ _ _).2.1 n b e
    · rcases emb_nn.mp e with (e | e | e) | ⟨-, -, e, -⟩
      exacts [ih z (lt_node _ _ _ _).2.2 n c e, not_atom e, not_atom e, not_atom e]
    · exact n4 e
theorem Tk_no (h : Fou t) (n : 𝔐.N) : ¬ Emb (Tk z) (Z n t) := fun e => kk_no h n (emb_sub e).2.2
/-- **A notation whose tree goes into the tree of a term over c, g, h, f is below every atom.** -/
theorem ex_fou (k : Fou t) (h : NFW a) (e : Emb (TT a) (Z n t)) (w : 𝔐.N) : cW a (aA w) = .lt := by
  refine strong1 (R := fun a => NFW a → Emb (TT a) (Z n t) → cW a (aA w) = .lt) (by unfold aA; odd [sig_nfw.ap1, sig_emb.ap2, fn_TT.app1, OFn.sig, ofn_cW.app2]) (fun a ih h e => ?_) a h e
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, -⟩
  · exact cW_left aA_ne
  · rw [TT_K] at e; exact absurd e (Tk_no k n)
  · rw [TT_mo] at e; exact absurd e (Tk_no k n)
  · rw [TT_sm] at e
    rw [cW_ne sm_ne aA_ne, ee_sm, ee_aA, ih x (sm_lt x r).1 h1 (emb_sub e).1]; rfl
/-- The tree of a sum of notations goes into Tk z only through z, and not into the empty move. -/
theorem sm_Tk (h1 : NFW x) (h : Emb (TT (sm x r)) (Tk z)) : Emb (TT (sm x r)) z := by
  rw [TT_sm] at h ⊢
  rcases mv_Tk h with h | ⟨h, -⟩
  · exact h
  · obtain ⟨_, _, _, e⟩ := TT_root h1; rw [e] at h; exact absurd h not_atom
theorem sm_T0 (h1 : NFW x) : ¬ Emb (TT (sm x r)) T0 := fun h => by
  rw [TT_sm] at h
  rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
  · exact not_atom h
  · exact not_atom h
  · exact not_atom h
  · obtain ⟨_, _, _, e⟩ := TT_root h1; rw [e] at h; exact not_atom h
theorem Tk_T0 : ¬ Emb (Tk z) (T0 : 𝔐.N) := fun h => by
  rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩ <;> exact not_atom h
/-- Only 0 goes into the empty move. -/
theorem TT_T0 (h : NFW a) (e : Emb (TT a) T0) : a = 0 := by
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, -⟩
  · rfl
  · rw [TT_K] at e; exact absurd e Tk_T0
  · rw [TT_mo] at e; exact absurd e Tk_T0
  · exact absurd e (sm_T0 h1)
/-- Into the sum (empty move)·ω a move goes only through the empty move. -/
theorem mv_f0 (h : Emb (node (1 + 1) x y z) (node 1 T0 (atom 1) (atom 0))) : Emb (node (1 + 1) x y z) T0 := by
  rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
  exacts [h, absurd h not_atom, absurd h not_atom, absurd h two_ne.2]
/-- Tk z goes into the tree of a sum of notations only through the exponent or the rest. -/
theorem Tk_sm (h : Emb (Tk z) (TT (sm y s))) : Emb (Tk z) (TT y) ∨ Emb (Tk z) (TT s) := by
  rw [TT_sm] at h
  rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
  · exact .inl h
  · exact .inr h
  · exact absurd (mv_f0 h) Tk_T0
  · rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
    · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.symm two_ne.2]
    all_goals exact absurd h not_atom

/-! ### The law -/

/-- **If the tree of a is embedded in the tree of b, then a ≤ b.** -/
theorem KK_refl (ha : NFW a) (hb : NFW b) (h : Emb (TT a) (TT b)) : cW a b ≠ .gt := by
  refine strong2 (R := fun b a => NFW a → NFW b → Emb (TT a) (TT b) → cW a b ≠ .gt) (by simp only [ne_eq]; odd [sig_nfw.ap1, sig_emb.ap2, fn_TT.app1, OFn.sig, ofn_cW.app2]) (fun b ih a ha hb h => ?_) b a ha hb h
  have lt_ne {a b : 𝔐.N} (h : cW a b = .lt) : cW a b ≠ .gt := by rw [h]; simp
  rcases nfw_cases hb with rfl | rfl | ⟨V, rfl, hV⟩ | ⟨y, s, rfl, hy, hs, -⟩
  · -- b = 0
    rw [TT_zero] at h; rw [TT_T0 ha h]; exact cW_zero_le _
  · -- b = K
    rw [TT_K] at h
    rcases nfw_cases ha with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, -⟩
    · exact cW_zero_le _
    · rw [cW_refl]; simp
    · rw [cW_atom, cAt_K]; simp
    · exact absurd (sm_Tk h1 (sm_Tk h1 h)) (sm_T0 h1)
  · -- b = ε_V
    rw [TT_mo] at h
    rcases nfw_cases ha with rfl | rfl | ⟨U, rfl, hU⟩ | ⟨x, r, rfl, h1, -⟩
    · exact cW_zero_le _
    · rw [TT_K] at h; exact absurd (Tk_Tk h) (Tk_no (fou_QM _) 0)
    · rw [TT_mo] at h
      rw [cW_atom, cAt_mo]
      exact QM_refl hU.1 hV.1 (Z_refl (fou_QM _) (fou_QM _) (Tk_Tk h))
    · exact lt_ne (ex_fou (fou_QM _) ha (sm_Tk h1 h) _)
  · -- b = ω^y + s
    have ly := (sm_lt y s).1; have ls := (sm_lt y s).2
    have by' : cW y (sm y s) = .lt := by have := ee_below hb sm_ne (by rw [hd_sm]; exact succ_ne_zero _); rwa [ee_sm] at this
    have bs : cW s (sm y s) = .lt := by have := rr_below hb sm_ne; rwa [rr_sm] at this
    have K : (Emb (TT a) (TT y) ∨ Emb (TT a) (TT s)) → cW a (sm y s) ≠ .gt := by
      rintro (h | h)
      · exact (cW_T3 _ y _).1 (ih y ly a ha hy h) (lt_ne by')
      · exact (cW_T3 _ s _).1 (ih s ls a ha hs h) (lt_ne bs)
    rcases nfw_cases ha with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, hx, hr, -⟩
    · exact cW_zero_le _
    · rw [TT_K] at h; exact K (by rw [TT_K]; exact Tk_sm h)
    · rw [TT_mo] at h; exact K (by rw [TT_mo]; exact Tk_sm h)
    · rw [TT_sm, TT_sm] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, h', -⟩
      · exact K (.inl (by rw [TT_sm]; exact h))
      · exact K (.inr (by rw [TT_sm]; exact h))
      · have := mv_f0 h; rw [← TT_sm] at this; exact absurd this (sm_T0 hx)
      · rw [cW_ne sm_ne sm_ne, ee_sm, ee_sm, rr_sm, rr_sm]
        exact WoK.sel_ne (ih y ly x hx hy h) fun _ => ih s ls r hr hs h'

/-! ### Sequences -/

/-- **From the covering to the notations over M**, in every model of RCA₀: if each sequence of canonical codes has a good pair under covering, then no sequence of notations in normal form descends. -/
theorem next_of_covc (w : GoodPairs {U : 𝔐.N | Cod U} Cov) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun a => prt (KK a)) (by rdd [fn_prt.app1, fn_KK.app1])
  rintro ⟨F, f, dom, d⟩
  have g := w.pullback h (D := {a : 𝔐.N | NFW a}) (fun a k => by rw [v]; exact Urd.cod_print (gs_KK k).1)
  obtain ⟨i, j, l, e⟩ := g F f dom
  refine (break_of_good (D := {a : 𝔐.N | NFW a}) nfw_lin.graph nfw_lin.tr (cov := fun a b => Cov (h.val a) (h.val b)) (fun a b ha hb k c => ?_) f dom l e).elim fun n hn => hn.2.2 (less_nLt.mpr (d n))
  rw [v, v] at k
  have hi := (gs_KK ha).1; have hj := (gs_KK hb).1
  have L {p : 𝔐.N} (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
  have k := (Rco.cov_rows (Urd.leg_can hi) (Urd.leg_can hj) (Urd.prs_rows (Urd.leg_can hi)).2.symm (Urd.prs_rows (Urd.leg_can hj)).2.symm (L hi) (L hj) (rcg_of_cod (Urd.cod_print hi)) (rcg_of_cod (Urd.cod_print hj))).mp k
  rw [KK_can ha, KK_can hb] at k
  exact KK_refl ha hb k (by rw [cW_swap, show cW b a = .lt from less_nLt.mp c]; rfl)
/-- **If no sequence of notations below K descends, then no sequence in M descends**: u ↦ ε_v for the least v ≡ u. -/
theorem mo_of_n0 (g : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := fun ⟨_, f, l, d⟩ => by
  obtain ⟨G, h, e⟩ := Uni.comp_fun f (g := fun u => aA (rp u + 1)) (by unfold aA; rdd [fn_rp.app1])
  refine g ⟨G, h, fun n => by rw [e]; exact ⟨nfw_mn.mpr (rp_mn (l n)).1, by rw [nLt, cW_atom, cAt_K]⟩, fun n => ?_⟩
  rw [e, e, nLt, cW_atom, cAt_mo]
  have a := (rp_mn (l (n + 1))).2; have b := (rp_mn (l n)).2
  refine (cE_T3 _ (f.val (n + 1)) _).2.2.1 (by rw [a]; simp) ((cE_T3 _ (f.val n) _).2.1 (d n) (by rw [eq_symm' b]; simp))
/-- N₀ is a part of N. -/
theorem n0_of_next (g : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) := fun ⟨F, f, l, d⟩ => g ⟨F, f, fun n => (l n).1, d⟩
end LogicUnity.CrossRepo.WeakBase.NxE.Cvo
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Cvo.KK_refl
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Cvo.next_of_covc
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Cvo.mo_of_n0
