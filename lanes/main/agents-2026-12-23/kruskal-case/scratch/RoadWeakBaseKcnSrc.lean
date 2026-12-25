import LogicUnity.CrossRepo.RoadWeakBaseKtcSen

/-!
# WEAK BASE, the case of Kruskal's theorem for canonical codes, part 1: canonical sources for the terms over c, g, f, in every model of RCA₀

Terms over one constant c, g (one place) and f (three places), written as trees of Σ as in `RoadWeakBaseKtcTree`; `Tgf t`: t is such a term (`tgf_iff`).

* `tm_red`: **the move ⟨n;p,q;[(z,e)]⟩ with e ≠ 0 is never ≡ to q or to z**, for all p, q, z.
* `J`: c ↦ move s s [] []; g(x) ↦ raise (J x); f(x,y,z) ↦ move (J x) (J y) [J z] [0,1], s the seed. `J_leg`: the sources are legal. **`J_can`: they are canonical**, can (J t) = J t.
* **`Z_refl`**: if the tree of J u is embedded in that of J v, then u is embedded in v.
* **`covc_good_tgf`**: if each sequence of canonical codes has a good pair under covering, then each sequence of terms over c, g, f has a good pair.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Kcn
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Ktc

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The terms -/

/-- The symbols g and f. -/
def GF (j : 𝔐.N) : Prop := ¬ j = 0 ∧ ¬ j = 1
theorem sig_gf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => GF (v 0) := by unfold GF; rdd
/-- **The terms over c, g, f.** -/
def Tgf (t : 𝔐.N) : Prop := Cx GF All t
theorem sig_tgf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Tgf (v 0) := sig_cx sig_gf sig_all

section
variable {x y z t s u v : 𝔐.N}
theorem tgf_iff : Tgf t ↔ t = cc ∨ (∃ x, t = gg x ∧ Tgf x) ∨ ∃ x y z, t = ff x y z ∧ Tgf x ∧ Tgf y ∧ Tgf z := by
  constructor
  · intro h
    rcases cx_cases sig_gf sig_all h with h | ⟨x, y, rfl, -⟩ | ⟨x, y, rfl, -⟩ | h | h
    · exact .inl h
    · exact absurd rfl ((cx_hh sig_gf sig_all).mp h).1.1
    · exact absurd rfl ((cx_kk sig_gf sig_all).mp h).1.2
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · rintro (rfl | ⟨x, rfl, h⟩ | ⟨x, y, z, rfl, h⟩)
    · exact cx_cc sig_gf sig_all
    · exact (cx_gg sig_gf sig_all).mpr ⟨⟨three_ne.1, three_ne.2.1⟩, h⟩
    · exact (cx_ff sig_gf sig_all).mpr ⟨⟨two_ne.1, two_ne.2⟩, h⟩

/-! ### Reduced moves -/

theorem cE_zero (h : u ≠ 0) : cE u 0 ≠ .eq := fun e => by rw [cE_def] at e; simp [SE, h] at e
/-- **⟨n;p,q;[(z,e)]⟩ with e ≠ 0 is not ≡ to q and not ≡ to z.** -/
theorem tm_red {n p q z e : 𝔐.N} (h : e ≠ 0) : cE (mv n p q (tm (z + 1) e 0)) q ≠ .eq ∧ cE (mv n p q (tm (z + 1) e 0)) z ≠ .eq := by
  obtain ⟨-, -, a, b⟩ := parts (mv_ne n p q (tm (z + 1) e 0))
  rw [t2_mv, t3_mv] at a
  rw [t3_mv] at b
  refine ⟨fun k => tm_ne _ _ _ (a (eq_symm' k)), fun k => b ?_⟩
  rw [cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_eq, cA, op_tm, op_tm, if_neg (succ_ne_zero _), if_neg (succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, eq_symm' k, xp_tm, xp_tm, cN_nil _ h]; rfl
/-- So tidy keeps it, if it keeps the parts. -/
theorem tid_red {n p q z e : 𝔐.N} (h : e ≠ 0) (hp : tid p = p) (hq : tid q = q) (hz : tid z = z) : tid (mv n p q (tm (z + 1) e 0)) = mv n p q (tm (z + 1) e 0) := by
  have l : ldg (tm (z + 1) e 0) = z := by rw [ldg, op_tm, if_neg (not_or.mpr ⟨tm_ne _ _ _, succ_ne_zero _⟩), ato_tm, pd_succ]
  rw [tid_mv, tidl_some, tidl_nil, hp, hq, hz]
  rcases clp_cases n p q (tm (z + 1) e 0) with ⟨a, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, a⟩⟩
  · exact absurd a (tm_red h).1
  · rw [l] at a; exact absurd a (tm_red h).2
  · exact a

/-! ### The sources -/

open Classical in
theorem J_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (F (t1 t)) (F (t2 t)) (cons (F (t3 t)) 0) (cons 0 (cons 1 0)) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (F (t3 t)) else mov 0 0 0 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (ent s (t1 t)) (ent s (t2 t)) (cons (ent s (t3 t)) 0) (cons 0 (cons 1 0)) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (ent s (t3 t)) else mov 0 0 0 0) (by unfold mov rai; tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  have key {j : 𝔐.N} (b : t = node j (t1 t) (t2 t) (t3 t)) : ent s (t1 t) = F (t1 t) ∧ ent s (t2 t) = F (t2 t) ∧ ent s (t3 t) = F (t3 t) := by
    have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    exact ⟨val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)⟩
  split_ifs with b c
  · rw [(key b).1, (key b).2.1, (key b).2.2]
  · rw [(key c).2.2]
  · rfl
/-- **The canonical source of a term.** -/
noncomputable def J (t : 𝔐.N) : 𝔐.N := J_ex.choose t
theorem fn_J : Fn fun v : Fin 1 → 𝔐.N => J (v 0) := J_ex.choose_spec.1
theorem J_def (t : 𝔐.N) : open Classical in J t = if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (J (t1 t)) (J (t2 t)) (cons (J (t3 t)) 0) (cons 0 (cons 1 0)) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (J (t3 t)) else mov 0 0 0 0 := J_ex.choose_spec.2 t
theorem J_cc : J (cc : 𝔐.N) = mov 0 0 0 0 := by rw [J_def, if_neg cc_node, if_neg cc_node]
theorem J_ff : J (ff x y z) = mov (J x) (J y) (cons (J z) 0) (cons 0 (cons 1 0)) := by rw [ff, J_def, t1_node, t2_node, t3_node, if_pos rfl]
theorem J_gg : J (gg x) = rai (J x) := by rw [gg, J_def, t1_node, t2_node, t3_node, if_neg fun h => three_ne.2.2 (node_inj.mp h).1, if_pos rfl]

theorem J_leg (h : Tgf t) : Leg (J t) := by
  refine strong1 (R := fun t => Tgf t → Leg (J t)) (by rdd [sig_tgf.ap1, sig_leg.ap1, fn_J.app1]) (fun t ih h => ?_) t h
  rcases tgf_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [J_cc, leg_mov]; exact ⟨leg_seed, leg_seed, ⟨ls_nil, fun i hi => absurd (leng_nil (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩, ls_nil, scp_nil _⟩
  · rw [J_gg]; exact leg_rai.mpr (ih _ (lt_node _ _ _ _).2.2 a)
  · rw [J_ff, leg_mov, leng1]
    exact ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, ⟨ls1 _, all1 (ih _ (lt_node _ _ _ _).2.2 c)⟩, ls2 _ _, scp_cons Ktc.zero_lt_one' (scp_cons (lt_succ_self _) (scp_nil _))⟩

/-- The word [0,1] over one kid is read as the kid with the exponent 1. -/
theorem rd01 : rd 1 (cons 0 (cons 1 0)) = loop (say 0) (say (0 : 𝔐.N)) := by rw [rd_cons, rd_cons, rd_nil, proc_nil, proc_say, if_pos rfl]
theorem o1_ne : (om 0 0 0 : 𝔐.N) ≠ 0 := om_ne _ _ _
theorem cp_J_ff (n : 𝔐.N) : cp n (J (ff x y z)) = mv n (cp n (J x)) (cp n (J y)) (tm (cp n (J z) + 1) (om 0 0 0) 0) := by
  rw [J_ff, cp_mov, leng1, rd01, sm_loop, sm_say, cpl_cons, cpl_nil, leng1, if_pos Ktc.zero_lt_one', nth_zero, cf_say, smul_pos o1_ne, ad_zero]
theorem cp_J_cc (n : 𝔐.N) : cp n (J cc) = mv n 0 0 0 := by rw [J_cc, cp_mov, cp_seed, leng_nil, rd_nil, sm_nil]
/-- The word of the exponent 1. -/
theorem digs_one (o : 𝔐.N) : digs 1 0 (tm o (om 0 0 0) 0) = cons 0 (cons 1 0) := by
  have t0 : (0 : 𝔐.N) < thr := (Ktc.zero_lt_one'.trans (lt_succ_self _)).trans (lt_succ_self _)
  have p : pwW (om 0 0 0 : 𝔐.N) = cons 0 0 := by
    rw [pwW_om, pwW_zero, whi_nil, cps_succ, cps_zero, wjoin, wjoin, wsh_nil, wsh_cons, wsh_nil, if_pos t0, app_nil, app_cons, app_nil]
  rw [digs_tm, digs_nil, wjoin, wsh_nil, dig, p, wtg_cons, wtg_nil, if_pos t0, app_cons, app_cons, app_nil]
theorem mns_self (n : 𝔐.N) : mns n n = 0 := RCA0.cancel n _ _ ((mns_add le_rfl).trans (RCA0.add_zero n).symm)
/-- One stage more is one raise more. -/
theorem rea_step {i u : 𝔐.N} (u0 : u ≠ 0) (h : i + 1 ≤ hd u) : rea i u = rai (rea (i + 1) u) := by
  have e : mns (hd u) i = mns (hd u) (i + 1) + 1 := RCA0.cancel i _ _ (by rw [mns_add ((lt_succ_self i).le.trans h), ← _root_.add_assoc, _root_.add_right_comm, mns_add h])
  rw [rea_ne u0, rea_ne u0, e, rais_succ]
/-- For all stages n: the value of J t is tidy, and its real form is J t. -/
theorem J_val (h : Tgf t) (n : 𝔐.N) : cp n (J t) ≠ 0 ∧ tid (cp n (J t)) = cp n (J t) ∧ rea n (cp n (J t)) = J t := by
  refine strong2 (R := fun t n => Tgf t → cp n (J t) ≠ 0 ∧ tid (cp n (J t)) = cp n (J t) ∧ rea n (cp n (J t)) = J t) (by simp only [ne_eq]; rdd [sig_tgf.ap1, fn_cp.app2, fn_tid.app1, fn_rea.app2, fn_J.app1]) (fun t ih n h => ?_) t n h
  rcases tgf_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [cp_J_cc]
    refine ⟨mv_ne _ _ _ _, ?_, ?_⟩
    · rw [tid_mv, tid_seed, tidl_nil]
      have l : ldg (0 : 𝔐.N) = 0 := by rw [ldg, if_pos (.inl rfl)]
      rcases clp_cases n 0 0 (0 : 𝔐.N) with ⟨a, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, a⟩⟩
      · exact absurd a (cE_zero (mv_ne _ _ _ _))
      · rw [l] at a; exact absurd a (cE_zero (mv_ne _ _ _ _))
      · exact a
    · rw [rea_mv, rea_seed, real_nil, leng_nil, digs_nil, mns_self, rais_zero, J_cc]
  · obtain ⟨p, q, r⟩ := ih _ (lt_node _ _ _ _).2.2 (n + 1) a
    rw [J_gg, cp_rai]
    exact ⟨p, q, by rw [rea_step p ((hp_iff.mp (hp_cp (J_leg a) (n + 1))).resolve_left p).2.1, r]⟩
  · obtain ⟨-, q1, r1⟩ := ih _ (lt_node _ _ _ _).1 n a
    obtain ⟨-, q2, r2⟩ := ih _ (lt_node _ _ _ _).2.1 n b
    obtain ⟨-, q3, r3⟩ := ih _ (lt_node _ _ _ _).2.2 n c
    rw [cp_J_ff]
    refine ⟨mv_ne _ _ _ _, tid_red o1_ne q1 q2 q3, ?_⟩
    rw [rea_mv, r1, r2, real_some, real_nil, r3, mns_self, rais_zero, show leng (tm (cp n (J z) + 1) (om 0 0 0) (0 : 𝔐.N)) = 1 from leng1 _, digs_one, J_ff]
/-- **The sources J t are canonical.** -/
theorem J_can (h : Tgf t) : can (J t) = J t := by rw [can, (J_val h 0).2.1, (J_val h 0).2.2]

/-! ### Their trees -/

/-- The tree of J t. -/
noncomputable def Z (t : 𝔐.N) : 𝔐.N := Rco.ts (J t)
theorem fn_Z : Fn fun v : Fin 1 → 𝔐.N => Z (v 0) := by unfold Z; rdd [Rco.fn_ts.app1, fn_J.app1]
theorem Z_cc : Z (cc : 𝔐.N) = node (1 + 1) cc cc (atom 0) := by rw [Z, J_cc, Rco.ts_mov, Rco.ts_seed, leng_nil, rd_nil, sA_nil]; rfl
theorem Z_ff : Z (ff x y z) = node (1 + 1) (Z x) (Z y) (node 1 (Z z) (atom 1) (atom 0)) := by
  have l : lv (say (0 : 𝔐.N)) ≠ 0 := by rw [← cf_live, cf_say]; exact o1_ne
  rw [Z, J_ff, Rco.ts_mov, leng1, rd01, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, sA_loop, if_neg l, sA_say, sA_say, leng1, leng_nil, if_pos Ktc.zero_lt_one', if_neg (not_lt_zero _), nth_zero]; rfl
theorem Z_root (h : Tgf t) : Z t = node (lb (Z t)) (t1 (Z t)) (t2 (Z t)) (t3 (Z t)) ∧ (lb (Z t) = 1 + 1 ∨ lb (Z t) = 1 + 1 + 1) := by
  refine strong1 (R := fun t => Tgf t → Z t = node (lb (Z t)) (t1 (Z t)) (t2 (Z t)) (t3 (Z t)) ∧ (lb (Z t) = 1 + 1 ∨ lb (Z t) = 1 + 1 + 1)) (by tdd [sig_tgf.ap1, fn_Z.app1]) (fun t ih h => ?_) t h
  rcases tgf_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [Z_cc]; simp
  · have k := (ih _ (lt_node _ _ _ _).2.2 a).1
    have e : Z (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Z x) := by
      rw [Z, J_gg, Rco.ts_rai, if_neg]; · rfl
      intro c; exact node_ne_atom _ _ _ _ _ (k.symm.trans c)
    rw [e]; simp
  · rw [Z_ff]; simp
theorem Z_gg (h : Tgf x) : Z (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Z x) := by
  rw [Z, J_gg, Rco.ts_rai, if_neg]; · rfl
  intro k; exact node_ne_atom _ _ _ _ _ ((Z_root h).1.symm.trans k)
theorem Z_atom (h : Tgf t) (i : 𝔐.N) : ¬ Emb (Z t) (atom i) := by rw [(Z_root h).1]; exact not_atom
/-- The tree of a term goes into b₁(x, a₁, a₀) only through x. -/
theorem Z_pow (h : Tgf t) (k : Emb (Z t) (node 1 x (atom 1) (atom 0))) : Emb (Z t) x := by
  obtain ⟨e, l⟩ := Z_root h
  have na := Z_atom h
  rw [e] at k na ⊢
  rcases emb_nn.mp k with (h | h | h) | ⟨h, -⟩
  · exact h
  · exact absurd h (na _)
  · exact absurd h (na _)
  · rcases l with l | l <;> rw [l] at h
    · exact absurd h two_ne.2
    · exact absurd h three_ne.2.1

/-- **The trees of the canonical sources of terms make no false embedding.** -/
theorem Z_refl (hu : Tgf u) (hv : Tgf v) (h : Emb (Z u) (Z v)) : Emb u v := by
  refine strong2 (R := fun v u => Tgf v → Tgf u → Emb (Z u) (Z v) → Emb u v) (by rdd [sig_tgf.ap1, sig_emb.ap2, fn_Z.app1]) (fun v ih u hv hu h => ?_) v u hv hu h
  have na := Z_atom hu
  have n6 := (three_ne (𝔐 := 𝔐)).2.2
  have sub {v' : 𝔐.N} (l : v' < v) (k : Tgf v') (h : Emb (Z u) (Z v')) : Emb u v' := ih _ l u k hu h
  have pw (x : 𝔐.N) := Z_pow (x := x) hu
  rcases tgf_iff.mp hu with rfl | ⟨x, rfl, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · exact c_emb sig_gf sig_all hv
  · rcases tgf_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Z_cc, Z_gg a] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h n6]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      have s := sub l a'
      rw [Z_gg a'] at h
      rw [Z_gg a] at h s na
      rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
      · exact absurd h (na _)
      · exact absurd h (na _)
      · exact emb_in (.inr (.inr (s h)))
      · exact emb_nn.mpr (.inr ⟨rfl, emb_atom.mpr rfl, emb_atom.mpr rfl, ih _ l _ a' a h⟩)
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      have sa := sub la a'
      have sb := sub lb b'
      have sc := sub lc c'
      have p := pw (Z z')
      rw [Z_ff] at h
      rw [Z_gg a] at h sa sb sc p
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact emb_in (.inl (sa h))
      · exact emb_in (.inr (.inl (sb h)))
      · exact emb_in (.inr (.inr (sc (p h))))
      · exact absurd h n6
  · rcases tgf_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Z_cc, Z_ff] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h (Z_atom a _)]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      have s := sub l a'
      rw [Z_gg a'] at h
      rw [Z_ff] at h s na
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h (na _)
      · exact absurd h (na _)
      · exact emb_in (.inr (.inr (s h)))
      · exact absurd h.symm n6
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      have sa := sub la a'
      have sb := sub lb b'
      have sc := sub lc c'
      have p := pw (Z z')
      rw [Z_ff, Z_ff] at h
      rw [Z_ff] at sa sb sc p
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, h3⟩
      · exact emb_in (.inl (sa h))
      · exact emb_in (.inr (.inl (sb h)))
      · exact emb_in (.inr (.inr (sc (p h))))
      · exact emb_nn.mpr (.inr ⟨rfl, ih _ la _ a' a h1, ih _ lb _ b' b h2, ih _ lc _ c' c (Z_pow c (emb_sub h3).1)⟩)
end

/-! ### From canonical codes to terms -/

/-- **If each sequence of canonical codes has a good pair under covering, then each sequence of terms over c, g, f has a good pair**, in every model of RCA₀. -/
theorem covc_good_tgf (w : GoodPairs {U : 𝔐.N | Cod U} Cov) : GoodPairs {t : 𝔐.N | Tgf t} Emb := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun t => prt (J t)) (by rdd [fn_prt.app1, fn_J.app1])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {t : 𝔐.N | Tgf t}) (fun t k => by rw [v]; exact Urd.cod_print (J_leg k)) F f dom
  rw [v, v] at e
  have hi := J_leg (dom i)
  have hj := J_leg (dom j)
  have L {p : 𝔐.N} (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
  have k := (Rco.cov_rows (Urd.leg_can hi) (Urd.leg_can hj) (Urd.prs_rows (Urd.leg_can hi)).2.symm (Urd.prs_rows (Urd.leg_can hj)).2.symm (L hi) (L hj) (rcg_of_cod (Urd.cod_print hi)) (rcg_of_cod (Urd.cod_print hj))).mp e
  rw [J_can (dom i), J_can (dom j)] at k
  exact ⟨i, j, l, Z_refl (dom i) (dom j) k⟩
/-- The covering principle for recognized tapes gives that for canonical codes. -/
theorem covc_of_cov (w : GoodPairs {U : 𝔐.N | Rcg U} Cov) : GoodPairs {U : 𝔐.N | Cod U} Cov := fun F f dom => w F f fun n => rcg_of_cod (dom n)

end LogicUnity.CrossRepo.WeakBase.Kcn
