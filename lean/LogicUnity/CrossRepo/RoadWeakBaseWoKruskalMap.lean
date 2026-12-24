import LogicUnity.CrossRepo.RoadWeakBaseKcnSen

/-!
# WEAK BASE, Kruskal's theorem for one constant and symbols with 1 and 3 places gives the well-order of the canonical codes, part 1: a map from expressions to terms, in every model of RCA₀

Terms over c, g (one place), f (three places) as in `RoadWeakBaseKcnSrc` (`Tgf`). An expression is the seed or a move ⟨n;p,q;s⟩, a sum s is a list of terms (o,e).

* `NU k`: k as a term over c, f. `EE x`: a notation ω^e·(k+1)+r becomes f(NU k, EE e, EE r); neither contains g.
* **`QQ i u`**: the seed becomes g(c); a move u = ⟨n;p,q;s⟩ becomes g…g f(QQ n p, QQ n q, QS n s) with n − i symbols g. `QS i s`: the empty sum becomes c, a term (o,e) with rest r becomes f(QQ i o, EE e, QS i r).
* **`QQ_refl`: if QQ i u is embedded in QQ j v and i ≤ j, then u ≤ v**, for expressions that are printable at i and at j and hereditarily sorted (`HP`).
* **`nd_of_gf`**: if each sequence of terms over c, g, f has a good pair, then no sequence of legal sources descends.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.WoK
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Ktc Kcn

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Small facts -/

section
variable {x y z s t k n e r : 𝔐.N}
theorem ff_cc : ¬ Emb (ff x y z) (cc : 𝔐.N) := not_atom
theorem gg_cc : ¬ Emb (gg x) (cc : 𝔐.N) := not_atom
theorem ff_ne : ff x y z ≠ (cc : 𝔐.N) := node_ne_atom _ _ _ _ _
theorem emb_cc (h : Emb t cc) : t = cc := emb_atom.mp h
theorem ff_ff {x' y' z' : 𝔐.N} (h : Emb (ff x y z) (ff x' y' z')) : (Emb (ff x y z) x' ∨ Emb (ff x y z) y' ∨ Emb (ff x y z) z') ∨ Emb x x' ∧ Emb y y' ∧ Emb z z' := (emb_nn.mp h).imp_right And.right
theorem gg_ff {x' y' z' : 𝔐.N} (h : Emb (gg x) (ff x' y' z')) : Emb (gg x) x' ∨ Emb (gg x) y' ∨ Emb (gg x) z' := (emb_nn.mp h).resolve_right fun h => three_ne.2.2 h.1
theorem ff_gg (h : Emb (ff x y z) (gg s)) : Emb (ff x y z) s := by
  rcases emb_nn.mp h with (h | h | h) | h
  · exact absurd h ff_cc
  · exact absurd h ff_cc
  · exact h
  · exact absurd h.1.symm three_ne.2.2
theorem gg_gg (h : Emb (gg x) (gg s)) : Emb (gg x) s ∨ Emb x s := by
  rcases emb_nn.mp h with (h | h | h) | h
  · exact absurd h gg_cc
  · exact absurd h gg_cc
  · exact .inl h
  · exact .inr h.2.2.2
theorem sel_ne {a b : Ordering} (h : a ≠ .gt) (k : a = .eq → b ≠ .gt) : sel a .lt b .gt ≠ .gt := by revert h k; cases a <;> simp
end

/-! ### Numbers and notations as terms over c and f -/

open Classical in
theorem nu_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ k, F k = if k = 0 then cc else ff (F (pd k)) cc cc := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun k s => if k = 0 then cc else ff (ent s (pd k)) cc cc) (by unfold ff cc; tdd)
  refine ⟨F, hF, fun k => ?_⟩
  obtain ⟨s, h, val⟩ := e k
  rw [h]; split_ifs with k0
  · rfl
  · rw [val _ (pd_lt k0)]
/-- The number k as a term over c, f. -/
noncomputable def NU (k : 𝔐.N) : 𝔐.N := nu_ex.choose k
theorem fn_NU : Fn fun v : Fin 1 → 𝔐.N => NU (v 0) := nu_ex.choose_spec.1
theorem NU_zero : NU (0 : 𝔐.N) = cc := by rw [NU, nu_ex.choose_spec.2, if_pos rfl]
theorem NU_succ (k : 𝔐.N) : NU (k + 1) = ff (NU k) cc cc := by rw [NU, nu_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl

open Classical in
theorem ee_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then cc else ff (NU (co x)) (F (ex x)) (F (re x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then cc else ff (NU (co x)) (ent s (ex x)) (ent s (re x))) (by unfold ff cc; tdd [fn_NU.app1, Fn.co, Fn.ex, Fn.re])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with x0
  · rfl
  · rw [val _ (ex_lt x0), val _ (re_lt x0)]
/-- A notation as a term over c, f. -/
noncomputable def EE (x : 𝔐.N) : 𝔐.N := ee_ex.choose x
theorem fn_EE : Fn fun v : Fin 1 → 𝔐.N => EE (v 0) := ee_ex.choose_spec.1
theorem EE_zero : EE (0 : 𝔐.N) = cc := by rw [EE, ee_ex.choose_spec.2, if_pos rfl]
theorem EE_om (e n r : 𝔐.N) : EE (om e n r) = ff (NU n) (EE e) (EE r) := by rw [EE, ee_ex.choose_spec.2, if_neg (om_ne _ _ _), ex_om, co_om, re_om]; rfl
theorem EE_ne {x : 𝔐.N} (h : x ≠ 0) : EE x = ff (NU (co x)) (EE (ex x)) (EE (re x)) := by rw [EE, ee_ex.choose_spec.2, if_neg h]; rfl

section
variable {x y k n e r : 𝔐.N}
theorem EE_cc (h : Emb (EE x) cc) : x = 0 := by
  by_contra x0
  rw [EE_ne x0] at h; exact ff_cc h
theorem NU_le (h : Emb (NU n) (NU k)) : n ≤ k := by
  refine strong2 (R := fun k n => Emb (NU n) (NU k) → n ≤ k) (by rdd [sig_emb.ap2, fn_NU.app1]) (fun k ih n h => ?_) k n h
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · exact _root_.zero_le
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [NU_succ, NU_zero] at h; exact absurd h ff_cc
  rw [NU_succ, NU_succ] at h
  rcases ff_ff h with (h | h | h) | ⟨h, -⟩
  · rw [← NU_succ] at h; exact (ih _ (lt_succ_self _) _ h).trans (lt_succ_self _).le
  · exact absurd h ff_cc
  · exact absurd h ff_cc
  · exact add_le_add_left (ih _ (lt_succ_self _) _ h) 1
/-- What is embedded in a number is a smaller number. -/
theorem om_NU (h : Emb (ff (NU n) (EE e) (EE r)) (NU k)) : e = 0 ∧ r = 0 ∧ n < k := by
  refine strong1 (R := fun k => Emb (ff (NU n) (EE e) (EE r)) (NU k) → e = 0 ∧ r = 0 ∧ n < k) (by unfold ff; rdd [sig_emb.ap2, fn_NU.app1, fn_EE.app1]) (fun k ih h => ?_) k h
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [NU_zero] at h; exact absurd h ff_cc
  rw [NU_succ] at h
  rcases ff_ff h with (h | h | h) | ⟨h1, h2, h3⟩
  · obtain ⟨a, b, c⟩ := ih _ (lt_succ_self _) h; exact ⟨a, b, c.trans (lt_succ_self _)⟩
  · exact absurd h ff_cc
  · exact absurd h ff_cc
  · exact ⟨EE_cc h2, EE_cc h3, (NU_le h1).trans_lt (lt_succ_self _)⟩
theorem cN_zero_le (x : 𝔐.N) : cN 0 x ≠ .gt := by rcases cN_zero x with h | h <;> rw [h.1] <;> simp
/-- **On notations in normal form the map reflects the embedding.** -/
theorem EE_refl (hx : NF x) (hy : NF y) (h : Emb (EE x) (EE y)) : cN x y ≠ .gt := by
  refine strong2 (R := fun y x => NF x → NF y → Emb (EE x) (EE y) → cN x y ≠ .gt) (by odd [sig_nf.ap1, sig_emb.ap2, fn_EE.app1, ofn_cN.app2]) (fun y ih x hx hy h => ?_) y x hx hy h
  by_cases x0 : x = 0
  · rw [x0]; exact cN_zero_le _
  by_cases y0 : y = 0
  · rw [y0, EE_zero] at h; exact absurd (EE_cc h) x0
  obtain ⟨ey, e1, e2, e3⟩ := (nf_iff.mp hy).resolve_left y0
  obtain ⟨ex', d1, d2, d3⟩ := (nf_iff.mp hx).resolve_left x0
  have t : (NT.oadd ⟨ex y, e1⟩ (co y) ⟨re y, e2⟩ e3 : NT 𝔐).1 = y := ey.symm
  have l1 : cN (ex y) y = .lt := by have := NT.exp_lt (⟨ex y, e1⟩ : NT 𝔐) (co y) ⟨re y, e2⟩ e3; change cN (ex y) (NT.oadd (𝔐 := 𝔐) _ _ _ _).1 = .lt at this; rwa [t] at this
  have l2 : cN (re y) y = .lt := by have := NT.lt_of_below (e := (⟨ex y, e1⟩ : NT 𝔐)) (x := ⟨re y, e2⟩) e3 (co y) ⟨re y, e2⟩ e3; change cN (re y) (NT.oadd (𝔐 := 𝔐) _ _ _ _).1 = .lt at this; rwa [t] at this
  have h' := h
  rw [EE_ne x0, EE_ne y0] at h
  rcases ff_ff h with (h | h | h) | ⟨h1, h2, h3⟩
  · obtain ⟨a, b, c⟩ := om_NU h
    rw [ex', ey, cN_om, a, b]
    exact sel_ne (cN_zero_le _) fun _ => by rw [cO_lt.mpr c]; simp
  · rw [← EE_ne x0] at h
    exact (cN_T3 _ (ex y) _).1 (ih _ (ex_lt y0) x hx e1 h) (by rw [l1]; simp)
  · rw [← EE_ne x0] at h
    exact (cN_T3 _ (re y) _).1 (ih _ (re_lt y0) x hx e2 h) (by rw [l2]; simp)
  · rw [ex', ey, cN_om]
    refine sel_ne (ih _ (ex_lt y0) _ d1 e1 h2) fun _ => sel_ne ?_ fun _ => ih _ (re_lt y0) _ d2 e2 h3
    intro k; exact absurd (NU_le h1) (not_le.mpr (cO_gt.mp k))
theorem gg_NU : ¬ Emb (gg x) (NU k) := by
  refine strong1 (R := fun k => ¬ Emb (gg x) (NU k)) (by unfold gg cc; rdd [sig_emb.ap2, fn_NU.app1]) (fun k ih h => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [NU_zero] at h; exact gg_cc h
  rw [NU_succ] at h
  rcases gg_ff h with h | h | h
  exacts [ih _ (lt_succ_self _) h, gg_cc h, gg_cc h]
/-- The symbol g does not occur in the term of a notation. -/
theorem gg_EE : ¬ Emb (gg x) (EE y) := by
  refine strong1 (R := fun y => ¬ Emb (gg x) (EE y)) (by unfold gg cc; rdd [sig_emb.ap2, fn_EE.app1]) (fun y ih h => ?_) y
  by_cases y0 : y = 0
  · rw [y0, EE_zero] at h; exact gg_cc h
  rw [EE_ne y0] at h
  rcases gg_ff h with h | h | h
  exacts [gg_NU h, ih _ (ex_lt y0) h, ih _ (re_lt y0) h]
end

/-! ### g, k times -/

open Classical in
theorem gi_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ p k, A p k = if k = 0 then p else gg (A p (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p k s => if k = 0 then p else gg (ent s (pair p (pd k)))) (by unfold gg cc; tdd)
  refine ⟨F, hF, fun p k => ?_⟩
  obtain ⟨s, h, val⟩ := e p k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) p)]
/-- g(…g(p)), k times. -/
noncomputable def gi (p k : 𝔐.N) : 𝔐.N := gi_ex.choose p k
theorem fn_gi : Fn fun v : Fin 2 → 𝔐.N => gi (v 0) (v 1) := gi_ex.choose_spec.1
theorem gi_zero (p : 𝔐.N) : gi p 0 = p := by rw [gi, gi_ex.choose_spec.2, if_pos rfl]
theorem gi_succ (p k : 𝔐.N) : gi p (k + 1) = gg (gi p k) := by rw [gi, gi_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl

section
variable {x y z t a b p q r : 𝔐.N}
theorem gi_peel (h : Emb (gi x a) t) : Emb x t := by
  refine strong1 (R := fun a => Emb (gi x a) t → Emb x t) (by rdd [sig_emb.ap2, fn_gi.app2]) (fun a ih h => ?_) a h
  rcases zero_or_succ a with rfl | ⟨a, rfl⟩
  · rwa [gi_zero] at h
  · rw [gi_succ] at h; exact ih _ (lt_succ_self _) (emb_sub h).2.2
theorem gi_cc : ¬ Emb (gi (ff x y z) a) cc := fun h => ff_cc (gi_peel h)
/-- An embedding of g^a f(…) in g^b t uses at most b of the symbols g. -/
theorem gi_gi (h : Emb (gi (ff x y z) a) (gi t b)) : ∃ a', a' ≤ a ∧ a ≤ a' + b ∧ Emb (gi (ff x y z) a') t := by
  refine strong2 (R := fun b a => Emb (gi (ff x y z) a) (gi t b) → ∃ a', a' < a + 1 ∧ (a ≤ a' + b ∧ Emb (gi (ff x y z) a') t))
    (by unfold ff; rdd [sig_emb.ap2, fn_gi.app2]) (fun b ih a h => ?_) b a h |>.imp fun a' h => ⟨(lt_succ_le _ _).mp h.1, h.2⟩
  rcases zero_or_succ b with rfl | ⟨b, rfl⟩
  · rw [gi_zero] at h; exact ⟨a, lt_succ_self _, le_self_add, h⟩
  rw [gi_succ] at h
  rcases zero_or_succ a with rfl | ⟨a, rfl⟩
  · rw [gi_zero] at h
    have := ff_gg h; rw [← gi_zero (ff x y z)] at this
    obtain ⟨a', h1, h2, h3⟩ := ih _ (lt_succ_self _) 0 this
    exact ⟨a', h1, _root_.zero_le, h3⟩
  · rw [gi_succ] at h
    rcases gg_gg h with h | h
    · rw [← gi_succ] at h
      obtain ⟨a', h1, h2, h3⟩ := ih _ (lt_succ_self _) _ h
      exact ⟨a', h1, h2.trans (add_le_add_right (lt_succ_self b).le a'), h3⟩
    · obtain ⟨a', h1, h2, h3⟩ := ih _ (lt_succ_self _) _ h
      exact ⟨a', h1.trans (lt_succ_self _), by rw [← _root_.add_assoc]; exact add_le_add_left h2 1, h3⟩
end

/-! ### The map -/

open Classical in
theorem qq_ex : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
    (∀ i u, C i u = if u = 0 then gg cc else gi (ff (C (hd u) (t1 u)) (C (hd u) (t2 u)) (L (hd u) (t3 u))) (mns (hd u) i)) ∧
    ∀ i s, L i s = if s = 0 then cc else ff (C i (ato s)) (EE (xp s)) (L i (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun _ i u s => pair
      (if u = 0 then gg cc else gi (ff (fst (ent s (pair 0 (pair (hd u) (t1 u))))) (fst (ent s (pair 0 (pair (hd u) (t2 u))))) (snd (ent s (pair 0 (pair (hd u) (t3 u)))))) (mns (hd u) i))
      (if u = 0 then cc else ff (fst (ent s (pair 0 (pair i (ato u))))) (EE (xp u)) (snd (ent s (pair 0 (pair i (tl u)))))))
    (by unfold gg ff cc; tdd [Fn.xp, Fn.ato, fn_gi.app2, fn_EE.app1, fn_mns.app2])
  refine ⟨fun i u => fst (F 0 i u), fun i u => snd (F 0 i u), by rdd [hF.app3], by rdd [hF.app3], fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨s, h, val⟩ := e 0 i u
    beta_reduce; rw [h, fst_pair]
    split_ifs with h
    · rfl
    · have l : hd u ≤ i + u := (hd_le u).trans le_add_self
      rw [val _ _ l (t1_lt h), val _ _ l (t2_lt h), val _ _ l (t3_lt h)]
  · obtain ⟨s, h, val⟩ := e 0 i u
    beta_reduce; rw [h, snd_pair]
    split_ifs with h
    · rfl
    · rw [val _ _ le_self_add (ato_lt h), val _ _ le_self_add (tl_lt h)]
/-- **The term of an expression**, seen from the stage i. -/
noncomputable def QQ (i u : 𝔐.N) : 𝔐.N := qq_ex.choose i u
/-- The term of a sum, seen from the stage i. -/
noncomputable def QS (i s : 𝔐.N) : 𝔐.N := qq_ex.choose_spec.choose i s
theorem fn_QQ : Fn fun v : Fin 2 → 𝔐.N => QQ (v 0) (v 1) := qq_ex.choose_spec.choose_spec.1
theorem fn_QS : Fn fun v : Fin 2 → 𝔐.N => QS (v 0) (v 1) := qq_ex.choose_spec.choose_spec.2.1

section
variable {i j u v s c t x k : 𝔐.N}
theorem QQ_seed (i : 𝔐.N) : QQ i 0 = gg cc := by rw [QQ, qq_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
/-- The term of a move without the symbols g in front. -/
noncomputable def X (u : 𝔐.N) : 𝔐.N := ff (QQ (hd u) (t1 u)) (QQ (hd u) (t2 u)) (QS (hd u) (t3 u))
theorem QQ_ne (h : u ≠ 0) (i : 𝔐.N) : QQ i u = gi (X u) (mns (hd u) i) := by rw [QQ, qq_ex.choose_spec.choose_spec.2.2.1, if_neg h]; rfl
theorem QS_nil (i : 𝔐.N) : QS i 0 = cc := by rw [QS, qq_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem QS_ne (h : s ≠ 0) (i : 𝔐.N) : QS i s = ff (QQ i (ato s)) (EE (xp s)) (QS i (tl s)) := by rw [QS, qq_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl

/-- The term of an expression is not c. -/
theorem QQ_cc : ¬ Emb (QQ i u) cc := by
  by_cases u0 : u = 0
  · rw [u0, QQ_seed]; exact gg_cc
  · rw [QQ_ne u0]; exact gi_cc
/-- The term of an expression contains g, so it is not in the term of a notation. -/
theorem QQ_EE : ¬ Emb (QQ i u) (EE x) := by
  refine strong2 (R := fun u i => ¬ Emb (QQ i u) (EE x)) (by rdd [sig_emb.ap2, fn_QQ.app2, fn_EE.app1]) (fun u ih i h => ?_) u i
  by_cases u0 : u = 0
  · rw [u0, QQ_seed] at h; exact gg_EE h
  · rw [QQ_ne u0] at h; exact ih _ (t1_lt u0) _ (emb_sub (gi_peel h)).1

/-! ### The order of sums -/

theorem one_mono (h : cE u v ≠ .gt) : cC (tm (u + 1) 0 0) (tm (v + 1) 0 0) ≠ .gt := by
  rw [cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_eq, cA, op_tm, op_tm, if_neg (succ_ne_zero _), if_neg (succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, xp_tm, xp_tm, tl_tm, tl_tm, cN_refl, cC_refl]
  exact sel_ne (sel_ne h fun _ => by simp) fun _ => by simp
theorem op_ato (h : op s ≠ 0) : ato s + 1 = op s := by rw [ato]; exact pd_add h
theorem cA_ne (h : op s ≠ 0) (k : op c ≠ 0) : cA s c = cE (ato s) (ato c) := by rw [cA, if_neg h, if_neg k]
theorem ST_atom (h : ST cE s c ≠ .gt) : cA s c ≠ .gt := by rw [ST_eq] at h; revert h; cases cA s c <;> simp
/-- [(a,0)] ≤ c for the first atom a of c. -/
theorem one_le_sum (c0 : c ≠ 0) (o : op c ≠ 0) : cC (tm (ato c + 1) 0 0) c ≠ .gt := by
  rw [cC_ne (tm_ne _ _ _) c0, ST_eq, cA, op_tm, if_neg (succ_ne_zero _), if_neg o, ato_tm, pd_succ, cE_refl, xp_tm, tl_tm]
  exact sel_ne (sel_ne (by simp) fun _ => cN_zero_le _) fun _ => cC_zero_le _
/-- The first atom of c is at most x, if c ≤ [(x,0)]. -/
theorem ato_le_of (c0 : c ≠ 0) (o : op c ≠ 0) (h : cC c (tm (x + 1) 0 0) ≠ .gt) : cE (ato c) x ≠ .gt := by
  have := ST_atom (le_head c0 (tm_ne _ _ _) h)
  rwa [cA, if_neg o, op_tm, if_neg (succ_ne_zero _), ato_tm, pd_succ] at this

/-! ### The map reflects the embedding -/

/-- The four statements for a second argument v: expression or sum on the left, expression or sum on the right. -/
def Rf (v u i j : 𝔐.N) : Prop := i ≤ j → (HP i u → HP j v → Emb (QQ i u) (QQ j v) → cE u v ≠ .gt) ∧
  (HP i u → HS j v → Go v → Emb (QQ i u) (QS j v) → v ≠ 0 ∧ cE u (ato v) ≠ .gt) ∧
  (HS i u → Go u → HP j v → Emb (QS i u) (QQ j v) → cC u (tm (v + 1) 0 0) ≠ .gt) ∧
  (HS i u → Go u → HS j v → Go v → Emb (QS i u) (QS j v) → cC u v ≠ .gt)
theorem sig_rf : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Rf (v 0) (v 1) (v 2) (v 3) := by
  unfold Rf tm; odd [ofn_cE.app2, ofn_cC.app2, sig_hp.ap2, sig_hs.ap2, sig_go.ap1, sig_emb.ap2, fn_QQ.app2, fn_QS.app2, Fn.ato]

theorem rf_step (ih : ∀ v', v' < v → ∀ u i j : 𝔐.N, Rf v' u i j) (u i j : 𝔐.N) : Rf v u i j := by
  intro l
  -- The parts of a move v seen from its own stage
  have mvP (hv : HP j v) (v0 : v ≠ 0) : j ≤ hd v ∧ HP (hd v) (t1 v) ∧ HP (hd v) (t2 v) ∧ HS (hd v) (t3 v) ∧ Go (t3 v) := ((hp_iff.mp hv).resolve_left v0).2
  have smP (hv : HS j v) (v0 : v ≠ 0) : op v ≠ 0 ∧ HP j (ato v) ∧ HS j (tl v) := (hs_iff.mp hv).resolve_left v0
  refine ⟨fun hu hv h => ?_, fun hu hv gv h => ?_, fun hu gu hv h => ?_, fun hu gu hv gv h => ?_⟩
  · -- expression in expression
    by_cases u0 : u = 0
    · rw [u0, cE_def, SE, if_pos rfl]; split_ifs <;> simp
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := (hp_iff.mp hu).resolve_left u0
    by_cases v0 : v = 0
    · rw [v0, QQ_seed, QQ_ne u0] at h
      have := gi_peel h
      exact absurd (ff_gg this) ff_cc
    obtain ⟨b1, b2, b3, b4, b5⟩ := mvP hv v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    rw [QQ_ne u0, QQ_ne v0] at h
    obtain ⟨a, l1, l2, k⟩ := gi_gi h
    -- the stage from which a symbols g are seen
    obtain ⟨d, hd'⟩ := (le_iff_exists_add).mp l1
    have ei : i + d + a = hd u := by rw [_root_.add_assoc, _root_.add_comm d a, ← hd']; exact mns_add a1
    have ea : mns (hd u) (i + d) = a := by rw [← ei]; exact RCA0.cancel (i + d) _ _ (mns_add le_self_add)
    have li : i + d ≤ hd v := by
      have : d ≤ mns (hd v) j := by rw [hd'] at l2; exact le_of_add_le_add_left l2
      exact (add_le_add l this).trans_eq (mns_add b1)
    have hu' : HP (i + d) u := hp_iff.mpr (.inr ⟨((hp_iff.mp hu).resolve_left u0).1, by rw [← ei]; exact le_self_add, a2, a3, a4, a5⟩)
    have e : gi (X u) a = QQ (i + d) u := by rw [QQ_ne u0, ea]
    have K : (Emb (QQ (i + d) u) (QQ (hd v) (t1 v)) ∨ Emb (QQ (i + d) u) (QQ (hd v) (t2 v)) ∨ Emb (QQ (i + d) u) (QS (hd v) (t3 v))) ∨
        (hd u ≤ hd v ∧ Emb (QQ (hd u) (t1 u)) (QQ (hd v) (t1 v)) ∧ Emb (QQ (hd u) (t2 u)) (QQ (hd v) (t2 v)) ∧ Emb (QS (hd u) (t3 u)) (QS (hd v) (t3 v))) := by
      rw [← e]
      rcases zero_or_succ a with rfl | ⟨a, rfl⟩
      · rw [gi_zero] at k ⊢
        refine (ff_ff k).imp_right fun k => ⟨?_, k⟩
        rw [← ei, RCA0.add_zero]; exact li
      · rw [gi_succ] at k ⊢; exact .inl (gg_ff k)
    rcases K with (k | k | k) | ⟨n, k1, k2, k3⟩
    · exact (cE_T3 _ (t1 v) _).1 ((ih _ (t1_lt v0) _ _ _ li).1 hu' b2 k) (by rw [p1]; simp)
    · exact (cE_T3 _ (t2 v) _).1 ((ih _ (t2_lt v0) _ _ _ li).1 hu' b3 k) p2
    · obtain ⟨c0, k⟩ := (ih _ (t3_lt v0) _ _ _ li).2.1 hu' b4 b5 k
      exact (cE_T3 _ (ato (t3 v)) _).1 k (ato_le_of c0 ((hs_iff.mp b4).resolve_left c0).1 p4)
    · exact mv_mono u0 v0 n ((ih _ (t1_lt v0) _ _ _ n).1 a2 b2 k1) ((ih _ (t2_lt v0) _ _ _ n).1 a3 b3 k2) ((ih _ (t3_lt v0) _ _ _ n).2.2.2 a4 a5 b4 b5 k3)
  · -- expression in sum
    by_cases v0 : v = 0
    · rw [v0, QS_nil] at h; exact absurd h QQ_cc
    refine ⟨v0, ?_⟩
    obtain ⟨o, b1, b2⟩ := smP hv v0
    obtain ⟨-, g1, g2⟩ := gv.ne v0
    rw [QS_ne v0] at h
    have K : Emb (QQ i u) (QQ j (ato v)) ∨ Emb (QQ i u) (QS j (tl v)) := by
      by_cases u0 : u = 0
      · rw [u0, QQ_seed] at h ⊢
        rcases gg_ff h with h | h | h
        exacts [.inl h, absurd h gg_EE, .inr h]
      rw [QQ_ne u0] at h ⊢
      rcases zero_or_succ (mns (hd u) i) with e | ⟨a, e⟩ <;> rw [e] at h ⊢
      · rw [gi_zero] at h ⊢
        rcases ff_ff h with (h | h | h) | ⟨-, h, -⟩
        exacts [.inl h, absurd (emb_sub h).1 QQ_EE, .inr h, absurd h QQ_EE]
      · rw [gi_succ] at h ⊢
        rcases gg_ff h with h | h | h
        · exact .inl h
        · rw [← gi_succ] at h; exact absurd (emb_sub (gi_peel h)).1 QQ_EE
        · exact .inr h
    rcases K with k | k
    · exact (ih _ (ato_lt v0) _ _ _ l).1 hu b1 k
    · obtain ⟨c0, k⟩ := (ih _ (tl_lt v0) _ _ _ l).2.1 hu b2 g2 k
      have := ST_atom (g1.resolve_left c0)
      rw [cA_ne ((hs_iff.mp b2).resolve_left c0).1 o] at this
      exact (cE_T3 _ (ato (tl v)) _).1 k this
  · -- sum in expression
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    obtain ⟨o, a1, a2⟩ := (hs_iff.mp hu).resolve_left u0
    rw [QS_ne u0] at h
    by_cases v0 : v = 0
    · rw [v0, QQ_seed] at h; exact absurd (ff_gg h) ff_cc
    obtain ⟨b1, b2, b3, b4, b5⟩ := mvP hv v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    have li := l.trans b1
    rw [QQ_ne v0, ← gi_zero (ff _ _ _)] at h
    obtain ⟨a, l1, -, k⟩ := gi_gi h
    rw [le_antisymm l1 _root_.zero_le, gi_zero] at k
    rcases ff_ff k with (k | k | k) | ⟨k, -⟩
    · rw [← QS_ne u0] at k
      exact cC_trans ((ih _ (t1_lt v0) _ _ _ li).2.2.1 hu gu b2 k) (one_mono (by rw [p1]; simp))
    · rw [← QS_ne u0] at k
      exact cC_trans ((ih _ (t2_lt v0) _ _ _ li).2.2.1 hu gu b3 k) (one_mono p2)
    · rw [← QS_ne u0] at k
      exact cC_trans ((ih _ (t3_lt v0) _ _ _ li).2.2.2 hu gu b4 b5 k) p4
    · have q := (cE_T3 _ (t1 v) _).2.2.1 ((ih _ (t1_lt v0) _ _ _ li).1 a1 b2 k) p1
      rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA, if_neg o, op_tm, if_neg (succ_ne_zero _), ato_tm, pd_succ, q]; simp
  · -- sum in sum
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    obtain ⟨o, a1, a2⟩ := (hs_iff.mp hu).resolve_left u0
    by_cases v0 : v = 0
    · rw [v0, QS_nil, QS_ne u0] at h; exact absurd h ff_cc
    obtain ⟨o', b1, b2⟩ := smP hv v0
    obtain ⟨n1, -, g1⟩ := gu.ne u0
    obtain ⟨n2, -, g2⟩ := gv.ne v0
    rw [QS_ne u0, QS_ne v0] at h
    rcases ff_ff h with (h | h | h) | ⟨h1, h2, h3⟩
    · rw [← QS_ne u0] at h
      exact cC_trans ((ih _ (ato_lt v0) _ _ _ l).2.2.1 hu gu b1 h) (one_le_sum v0 o')
    · exact absurd (emb_sub h).1 QQ_EE
    · rw [← QS_ne u0] at h
      exact cC_trans ((ih _ (tl_lt v0) _ _ _ l).2.2.2 hu gu b2 g2 h) (by rw [tl_lt_self gv v0]; simp)
    · rw [cC_ne u0 v0, ST_eq, cA_ne o o']
      exact sel_ne (sel_ne ((ih _ (ato_lt v0) _ _ _ l).1 a1 b1 h1) fun _ => EE_refl n1 n2 h2) fun _ => (ih _ (tl_lt v0) _ _ _ l).2.2.2 a2 g1 b2 g2 h3
theorem rf_all (v u i j : 𝔐.N) : Rf v u i j := by
  have := strong2 (R := fun v z => Rf v (fst z) (fst (snd z)) (snd (snd z))) (by rdd [sig_rf.ap4]) (fun v ih z => rf_step (fun v' l u i j => by
    have := ih v' l (pair u (pair i j)); simpa only [fst_pair, snd_pair] using this) _ _ _) v (pair u (pair i j))
  simpa only [fst_pair, snd_pair] using this
/-- **If the term of u is embedded in the term of v, then u ≤ v.** -/
theorem QQ_refl (l : i ≤ j) (hu : HP i u) (hv : HP j v) (h : Emb (QQ i u) (QQ j v)) : cE u v ≠ .gt := (rf_all v u i j l).1 hu hv h

/-! ### The values are terms over c, g, f -/

theorem tgf_cc : Tgf (cc : 𝔐.N) := tgf_iff.mpr (.inl rfl)
theorem tgf_gg (h : Tgf x) : Tgf (gg x) := tgf_iff.mpr (.inr (.inl ⟨_, rfl, h⟩))
theorem tgf_ff {y z : 𝔐.N} (h : Tgf x) (k : Tgf y) (l : Tgf z) : Tgf (ff x y z) := tgf_iff.mpr (.inr (.inr ⟨_, _, _, rfl, h, k, l⟩))
theorem tgf_NU (k : 𝔐.N) : Tgf (NU k) := by
  refine strong1 (R := fun k => Tgf (NU k)) (by rdd [sig_tgf.ap1, fn_NU.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [NU_zero]; exact tgf_cc
  · rw [NU_succ]; exact tgf_ff (ih _ (lt_succ_self _)) tgf_cc tgf_cc
theorem tgf_EE (x : 𝔐.N) : Tgf (EE x) := by
  refine strong1 (R := fun x => Tgf (EE x)) (by rdd [sig_tgf.ap1, fn_EE.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, EE_zero]; exact tgf_cc
  · rw [EE_ne x0]; exact tgf_ff (tgf_NU _) (ih _ (ex_lt x0)) (ih _ (re_lt x0))
theorem tgf_gi (h : Tgf x) (k : 𝔐.N) : Tgf (gi x k) := by
  refine strong1 (R := fun k => Tgf (gi x k)) (by rdd [sig_tgf.ap1, fn_gi.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rwa [gi_zero]
  · rw [gi_succ]; exact tgf_gg (ih _ (lt_succ_self _))
theorem tgf_QQ (i u : 𝔐.N) : Tgf (QQ i u) := by
  refine (strong2 (R := fun u i => Tgf (QQ i u) ∧ Tgf (QS i u)) (by rdd [sig_tgf.ap1, fn_QQ.app2, fn_QS.app2]) (fun u ih i => ?_) u i).1
  by_cases u0 : u = 0
  · rw [u0, QQ_seed, QS_nil]; exact ⟨tgf_gg tgf_cc, tgf_cc⟩
  · rw [QQ_ne u0, QS_ne u0]
    exact ⟨tgf_gi (tgf_ff (ih _ (t1_lt u0) _).1 (ih _ (t2_lt u0) _).1 (ih _ (t3_lt u0) _).2) _, tgf_ff (ih _ (ato_lt u0) _).1 (tgf_EE _) (ih _ (tl_lt u0) _).2⟩

/-! ### Legal sources -/

/-- **The term of a source**: that of its value. -/
noncomputable def Qs (p : 𝔐.N) : 𝔐.N := QQ 0 (cp 0 p)
theorem fn_Qs : Fn fun v : Fin 1 → 𝔐.N => Qs (v 0) := by unfold Qs; rdd [fn_QQ.app2, fn_cp.app2]
theorem tgf_Qs (p : 𝔐.N) : Tgf (Qs p) := tgf_QQ _ _
/-- **If the term of p is embedded in the term of q, then q is not before p.** -/
theorem Qs_refl {p q : 𝔐.N} (hp : Leg p) (hq : Leg q) (h : Emb (Qs p) (Qs q)) : ¬ sLt q p := fun k => by
  refine QQ_refl le_rfl (hp_cp hp 0) (hp_cp hq 0) h ?_
  rw [cE_swap, show cE (cp 0 q) (cp 0 p) = .lt from k]; rfl
end
end LogicUnity.CrossRepo.WeakBase.WoK
