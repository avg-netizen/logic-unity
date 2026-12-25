import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxDef

/-!
# WEAK BASE, the well-order for the covering of all recognized tapes, upper side: the quotient W/t loses no term in which t is not embedded

After `nt-order/PROOF.md`, section 4. In every model of RCA₀. The terms are those of `ntSent` (`Ktc.Nt`). Made in part by script from `RoadWeakBaseCovUpBoxKeep` and `RoadWeakBaseCovUpBoxOk`.
* `Ok W`: each set of labels in W, at any depth, is one of `LS.ok`.
* `Q_cc`, `Q_node`, `Q_kk`: what is in S(W).
* **`keep`**: if t and s are in S(W) and t is not embedded in s, then s is in S(W/t).
* `ok_qq`: with `Ok W` also `Ok (W/t)`. **`mem_top`**, `ok_top`: the name `top` contains all terms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] [LS 𝔐] {a b c d p q r s t u w x y z j L R W W' X : 𝔐.N}
open RCA0 Ktc Kcn
open Cup (sc sc_inj)
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The terms -/

theorem n01 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
theorem n21 : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
theorem n31 : (1 + 1 + 1 : 𝔐.N) ≠ 1 := fun h => succ_ne_zero _ (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
theorem n23 : (1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 := fun h => n21 (succ_inj _ _ h).symm
theorem emb_cc : Emb cc (cc : 𝔐.N) := emb_atom.mpr rfl
theorem cc_emb (h : Nt s) : Emb cc s := c_emb sig_all sig_lab h
/-- The forms of a term, with k apart from the others. -/
theorem nt_shape (h : Nt t) : t = cc ∨ (∃ j x y z, t = node j x y z ∧ j ≠ 1 ∧ (j = 0 ∨ j = 1 + 1 ∨ j = 1 + 1 + 1) ∧ (j = 1 + 1 + 1 → x = cc ∧ y = cc) ∧ (j = 0 → z = cc) ∧ Nt x ∧ Nt y ∧ Nt z) ∨
    ∃ x b, t = kk x b ∧ Lab b ∧ Nt x := by
  rcases nt_cases h with h | ⟨x, y, h, k1, k2⟩ | ⟨x, y, h, k1, k2⟩ | ⟨x, y, z, h, k⟩ | ⟨x, h, k⟩
  · exact .inl h
  · exact .inr (.inl ⟨_, _, _, _, h, n01, .inl rfl, fun h => absurd h.symm (succ_ne_zero _), fun _ => rfl, k1, k2, nt_cc⟩)
  · exact .inr (.inr ⟨x, y, h, k2, k1⟩)
  · exact .inr (.inl ⟨_, _, _, _, h, n21, .inr (.inl rfl), fun h => absurd h n23, fun h => absurd h (succ_ne_zero _), k⟩)
  · exact .inr (.inl ⟨_, _, _, _, h, n31, .inr (.inr rfl), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (succ_ne_zero _), nt_cc, nt_cc, k⟩)
theorem nt_ne (h : Nt t) : t ≠ 0 := by rcases nt_shape h with rfl | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> exact cons_ne _ _
theorem lb_kk (x b : 𝔐.N) : lb (kk x b) = 1 := by rw [kk, lb_node]
theorem lt_kk (x b : 𝔐.N) : x < kk x b := (lt_node _ _ _ _).1
theorem t1_kk (x b : 𝔐.N) : t1 (kk x b) = x := t1_node _ _ _ _
theorem t2_kk (x b : 𝔐.N) : t2 (kk x b) = b := t2_node _ _ _ _

/-! ### The sets of labels in a name -/

open Classical in
theorem ok_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ W, F W = if W = 0 ∨ (F (tl W) = 1 ∧ (t1 (hd W) = 0 ∨ F (pd (t1 (hd W))) = 1) ∧
    (lb (hd W) = 1 ∧ LS.ok (t2 (hd W)) ∨ ¬ lb (hd W) = 1 ∧ (t2 (hd W) = 0 ∨ F (pd (t2 (hd W))) = 1) ∧ (t3 (hd W) = 0 ∨ F (pd (t3 (hd W))) = 1))) then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 ∨ (ent s (tl W) = 1 ∧ (t1 (hd W) = 0 ∨ ent s (pd (t1 (hd W))) = 1) ∧
    (lb (hd W) = 1 ∧ LS.ok (t2 (hd W)) ∨ ¬ lb (hd W) = 1 ∧ (t2 (hd W) = 0 ∨ ent s (pd (t2 (hd W))) = 1) ∧ (t3 (hd W) = 0 ∨ ent s (pd (t3 (hd W))) = 1))) then 1 else 0) (by tdd [(LS.sig_ok (𝔐 := 𝔐)).ap1])
  refine ⟨F, hF, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  by_cases W0 : W = 0
  · rw [if_pos (.inl W0), if_pos (.inl W0)]
  have l {a : 𝔐.N} (h : a ≤ hd W) : pd a < W := ((pd_le a).trans h).trans_lt (hd_lt W0)
  rw [val _ (tl_lt W0), val _ (l (t1_le _)), val _ (l (t2_le _)), val _ (l (t3_le _))]
/-- **Each set of labels in W is one of `LS.ok`.** -/
def Ok (W : 𝔐.N) : Prop := ok_ex.choose W = 1
theorem sig_Ok : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ok (v 0) := by unfold Ok; rdd [ok_ex.choose_spec.1.app1]
/-- The same for one box. -/
def OkB (b : 𝔐.N) : Prop := (t1 b = 0 ∨ Ok (pd (t1 b))) ∧ (lb b = 1 ∧ LS.ok (t2 b) ∨ ¬ lb b = 1 ∧ (t2 b = 0 ∨ Ok (pd (t2 b))) ∧ (t3 b = 0 ∨ Ok (pd (t3 b))))
theorem ok_def : Ok W ↔ W = 0 ∨ (Ok (tl W) ∧ OkB (hd W)) := by
  conv_lhs => rw [Ok, ok_ex.choose_spec.2]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne.symm h
theorem ok_nil : Ok (0 : 𝔐.N) := ok_def.mpr (.inl rfl)
theorem ok_cons : Ok (cons b R) ↔ OkB b ∧ Ok R := by rw [ok_def, or_iff_right (cons_ne _ _), tl_cons, hd_cons, and_comm]
theorem ok_mb (h : Ok W) (m : Mb b W) : OkB b := by
  revert h m
  refine strong1 (R := fun W => Ok W → Mb b W → OkB b) ((sig_Ok.ap1 (.var 0)).imp ((sig_mb.ap2 (.const _) (.var 0)).imp (Wob.sig_out (OkB b)))) (fun W ih h m => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact absurd m mb_nil
  obtain ⟨h, k⟩ := (ok_def.mp h).resolve_left W0
  rcases (mb_ne W0).mp m with rfl | m
  · exact k
  · exact ih _ (tl_lt W0) h m
theorem ok_pl (h : Ok W) (k : a = 0 ∨ Ok (pd a)) : Ok (pl W a) := by
  by_cases a0 : a = 0
  · rwa [a0, pl_zero]
  · rw [pl_ne a0]; exact k.resolve_left a0

/-! ### The boxes of the quotient -/

theorem lb_kb (p L : 𝔐.N) : lb (kb p L) = 1 := by rw [kb, lb_node]
open Classical in
theorem mb_nx (t W b r u : 𝔐.N) : Mb u (nx Q t W b r) ↔ Mb u (nx Q t W b 0) ∨ Mb u r := by
  unfold nx; split_ifs <;> simp only [mb_cons, mb_nil, or_false] <;> tauto
theorem sig_ht : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => ht Q (v 0) (v 1) (v 2) := by unfold ht; tdd [fn_Q.app2, fn_pl.app2, (LS.sig_mem (𝔐 := 𝔐)).ap2]
section
variable {F : 𝔐.N → 𝔐.N} (T : Tail F t W)
include T
theorem Tail.of_mb (l : R ≤ W) (m : Mb b R) (h : ht Q t W b) : F R ≠ 0 := by
  revert l m
  refine strong1 (R := fun R => R ≤ W → Mb b R → F R ≠ 0) (by rdd [sig_mb.ap2, T.fn.app1]) (fun R ih l m => ?_) R
  by_cases R0 : R = 0
  · rw [R0] at m; exact absurd m mb_nil
  rcases (mb_ne R0).mp m with rfl | m
  · rw [T.hit R l R0 h]; exact succ_ne_zero _
  · exact T.go R l R0 (ih _ (tl_lt R0) ((tl_le R).trans l) m)
theorem Tail.box (l : R ≤ W) (h : F R ≠ 0) : ∃ b, b < R + 1 ∧ Mb b R ∧ ht Q t W b := by
  revert l h
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → ∃ b, b < R + 1 ∧ Mb b R ∧ ht Q t W b) (by have := sig_ht (𝔐 := 𝔐); rdd [sig_mb.ap2, T.fn.app1, this.ap3]) (fun R ih l h => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  by_cases g : ht Q t W (hd R)
  · exact ⟨_, (hd_le R).trans_lt (lt_succ_self R), (mb_ne R0).mpr (.inl rfl), g⟩
  · obtain ⟨b, k, m, g⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) (T.miss R l R0 g h).1
    exact ⟨b, k.trans_le (add_le_add_left (tl_le R) 1), (mb_ne R0).mpr (.inr m), g⟩
theorem Tail.keep1 (h : F W ≠ 0) (m : Mb b W) (u : 𝔐.N) : Mb b (pd (F W)) ∨ (ht Q t W b ∧ (Mb u (nx Q t W b 0) → Mb u (pd (F W)))) := by
  have key : ∀ R, R ≤ W → F R ≠ 0 → Mb b R → Mb b (pd (F R)) ∨ (ht Q t W b ∧ (Mb u (nx Q t W b 0) → Mb u (pd (F R)))) := by
    refine strong1 ?_ fun R ih l h m => ?_
    · have o1 : Sig0 𝔐 fun _ : Fin 1 → 𝔐.N => ht Q t W b := Wob.sig_out _
      have o2 : Sig0 𝔐 fun _ : Fin 1 → 𝔐.N => Mb u (nx Q t W b 0) := Wob.sig_out _
      have o3 (c : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mb c (pd (F (v 0))) := by tdd [sig_mb.ap2, T.fn.app1]
      refine Sig0.imp (by rdd) (Sig0.imp (by rdd [T.fn.app1]) (Sig0.imp (by rdd [sig_mb.ap2]) ((o3 b).or (o1.and (o2.imp (o3 u))))))
    by_cases R0 : R = 0
    · rw [R0] at m; exact absurd m mb_nil
    by_cases g : ht Q t W (hd R)
    · rw [T.hit R l R0 g, pd_succ, mb_nx t W (hd R) (tl R) b, mb_nx t W (hd R) (tl R) u]
      rcases (mb_ne R0).mp m with rfl | m
      · right; exact ⟨g, .inl⟩
      · left; exact .inr m
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      rw [e, pd_succ, mb_cons, mb_cons]
      rcases (mb_ne R0).mp m with rfl | m
      · exact .inl (.inl rfl)
      · rcases ih _ (tl_lt R0) ((tl_le R).trans l) a m with k | ⟨k0, k1⟩
        · exact .inl (.inr k)
        · exact .inr ⟨k0, fun h => .inr (k1 h)⟩
  exact key W le_rfl h m
/-- **A box stays, or it contains t and its new boxes are there.** -/
theorem Tail.keep (h : Q t W ≠ 0) (m : Mb b W) : Mb b (qq t W) ∨ (ht Q t W b ∧ ∀ u, Mb u (nx Q t W b 0) → Mb u (qq t W)) := by
  rw [T.quo]
  by_cases k : Mb b (pd (F W))
  · exact .inl k
  · exact .inr ⟨((T.keep1 (T.mem.mp h) m 0).resolve_left k).1, fun u => ((T.keep1 (T.mem.mp h) m u).resolve_left k).2⟩
end
/-- **t is in S(W) iff some box contains it.** -/
theorem Q_mem (t0 : t ≠ 0) (tc : t ≠ cc) : Q t W ≠ 0 ↔ ∃ b, Mb b W ∧ ht Q t W b := by
  obtain ⟨F, T⟩ := tail_ex t0 tc W
  rw [T.mem]
  exact ⟨fun h => (T.box le_rfl h).imp fun _ h => h.2, fun ⟨_, m, h⟩ => T.of_mb le_rfl m h⟩
theorem Q_kk (x b W : 𝔐.N) : Q (kk x b) W ≠ 0 ↔ ∃ c, Mb c W ∧ lb c = 1 ∧ Q x (pl W (t1 c)) ≠ 0 ∧ LS.mem b (t2 c) := by
  rw [Q_mem (t := kk x b) (node_ne _ _ _ _) (node_ne_atom _ _ _ _ _)]
  simp only [ht, lb_kk, t1_kk, t2_kk, true_and, not_true_eq_false, false_and, or_false]
theorem Q_node (h : j ≠ 1) (x y z W : 𝔐.N) : Q (node j x y z) W ≠ 0 ↔ ∃ c, Mb c W ∧ lb c = j ∧ Q x (pl W (t1 c)) ≠ 0 ∧ Q y (pl W (t2 c)) ≠ 0 ∧ Q z (pl W (t3 c)) ≠ 0 := by
  rw [Q_mem (node_ne _ _ _ _) (node_ne_atom _ _ _ _ _)]
  simp only [ht, lb_node, t1_node, t2_node, t3_node, h, not_false_eq_true, false_and, false_or, true_and]
/-- A term in a place stays if it stays in the whole name. -/
theorem pl_step (h : Q x W ≠ 0 → Q x W' ≠ 0) (g : Q x (pl W a) ≠ 0) : Q x (pl W' a) ≠ 0 := by
  by_cases a0 : a = 0
  · rw [a0, pl_zero] at g ⊢; exact h g
  · rwa [pl_ne a0] at g ⊢

/-! ### Nothing is lost -/

theorem lb_t (h : Nt t) (tc : t ≠ cc) : lb t ≠ sc 4 := by
  have s1 : (1 : 𝔐.N) = sc 1 := (_root_.zero_add _).symm
  have s2 : (1 + 1 : 𝔐.N) = sc 2 := congrArg (· + 1) s1
  have s3 : (1 + 1 + 1 : 𝔐.N) = sc 3 := congrArg (· + 1) s2
  have k : ∃ i, i < 4 ∧ lb t = sc i := by
    rcases nt_shape h with h | ⟨j, x, y, z, rfl, -, jj, -⟩ | ⟨x, c, rfl, -⟩
    · exact absurd h tc
    · rw [lb_node]; rcases jj with rfl | rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨2, by omega, s2⟩, ⟨3, by omega, s3⟩]
    · exact ⟨1, by omega, by rw [lb_kk, s1]⟩
  obtain ⟨i, l, e⟩ := k
  rw [e]; exact sc_inj.not.mpr (by omega)
theorem nx_1 (h : lb t ≠ 1) (k : lb t ≠ 1 + 1 + 1) (W b : 𝔐.N) : Mb (u1 Q t W b) (nx Q t W b 0) := by
  rw [nx, if_neg h, if_neg k]; split_ifs <;> simp [mb_cons]
theorem nx_2 (h : lb t ≠ 1) (k : lb t ≠ 1 + 1 + 1) (W b : 𝔐.N) : Mb (u2 Q t W b) (nx Q t W b 0) := by
  rw [nx, if_neg h, if_neg k]; split_ifs <;> simp [mb_cons]
theorem nx_3 (h : lb t ≠ 1) (k : lb t ≠ 0) (W b : 𝔐.N) : Mb (u3 Q t W b) (nx Q t W b 0) := by
  rw [nx, if_neg h, if_neg k]; split_ifs <;> simp [mb_cons]
theorem nx_k1 (h : lb t = 1) (W b : 𝔐.N) : Mb (kb (t1 b) (LS.quo (t2 t) (t2 b))) (nx Q t W b 0) := by
  rw [nx, if_pos h]; simp [mb_cons]
theorem nx_k2 (h : lb t = 1) (W b : 𝔐.N) : Mb (kb (pd (Q (t1 t) (pl W (t1 b)))) (t2 b)) (nx Q t W b 0) := by
  rw [nx, if_pos h]; simp [mb_cons]
/-- **The quotient W/t loses no term in which t is not embedded.** -/
theorem keep (ht' : Nt t) (hs : Nt s) (o : Ok W) (m : Q t W ≠ 0) (n : Q s W ≠ 0) (e : ¬ Emb t s) : Q s (qq t W) ≠ 0 := by
  revert ht' hs o m n e
  refine strong3 (R := fun t W s => Nt t → Nt s → Ok W → Q t W ≠ 0 → Q s W ≠ 0 → ¬ Emb t s → Q s (qq t W) ≠ 0)
    (by tdd [sig_nt.ap1, sig_Ok.ap1, fn_Q.app2, fn_qq.app2, sig_emb.ap2]) (fun t ih W s ht' hs o m n e => ?_) t W s
  have t0 := nt_ne ht'
  have tc : t ≠ cc := by rintro rfl; exact e (cc_emb hs)
  obtain ⟨F, T⟩ := tail_ex t0 tc W
  have l4 := lb_t ht' tc
  revert hs n e
  refine strong1 (R := fun s => Nt s → Q s W ≠ 0 → ¬ Emb t s → Q s (qq t W) ≠ 0) (by rdd [sig_nt.ap1, fn_Q.app2, sig_emb.ap2]) (fun s is hs n e => ?_) s
  rcases nt_shape hs with rfl | ⟨j, X, Y, Z, rfl, j1, -, i3, i0, hx, hy, hz⟩ | ⟨X, a, rfl, ha, hx⟩
  · rw [Q_cc] at n ⊢; exact (T.keep m n).resolve_right fun g => l4 (g.1.1.symm.trans (by rw [nc, lb_node]))
  · obtain ⟨l1, l2, l3⟩ := lt_node j X Y Z
    have G1 := fun h => is X l1 hx h fun k => e (emb_in (.inl k)); have G2 := fun h => is Y l2 hy h fun k => e (emb_in (.inr (.inl k))); have G3 := fun h => is Z l3 hz h fun k => e (emb_in (.inr (.inr k)))
    obtain ⟨u, mu, g0, g1, g2, g3⟩ := (Q_node j1 _ _ _ _).mp n
    rcases T.keep m mu with k | ⟨g, k⟩
    · exact (Q_node j1 _ _ _ _).mpr ⟨u, k, g0, pl_step G1 g1, pl_step G2 g2, pl_step G3 g3⟩
    have lt : lb t = j := g.1.symm.trans g0
    rcases nt_shape ht' with h | ⟨j', x, y, z, rfl, -, -, k3, k0, hx', hy', hz'⟩ | ⟨x, c, rfl, -⟩
    · exact absurd h tc
    · rw [lb_node] at lt; subst lt
      obtain ⟨m1, m2, m3⟩ := lt_node j' x y z
      obtain ⟨-, g⟩ := g
      simp only [lb_node, t1_node, t2_node, t3_node, j1, not_false_eq_true, false_and, false_or, true_and] at g
      obtain ⟨a1, a2, a3⟩ := g
      obtain ⟨o1, o2⟩ := ok_mb o mu
      obtain ⟨-, o2, o3⟩ := o2.resolve_left fun h => j1 (g0.symm.trans h.1)
      have N1 : lb (node j' x y z) ≠ 1 := by rwa [lb_node]
      by_cases c1 : Emb x X
      · by_cases c2 : Emb y Y
        · have c3 : ¬ Emb z Z := fun h => e (emb_nn.mpr (.inr ⟨rfl, c1, c2, h⟩))
          have N0 : lb (node j' x y z) ≠ 0 := by rw [lb_node]; exact fun h => c3 (by rw [k0 h, i0 h]; exact emb_cc)
          refine (Q_node j1 _ _ _ _).mpr ⟨_, k _ (nx_3 N1 N0 W u), ?_⟩
          simp only [u3, lb_node, t1_node, t2_node, t3_node, pd_Q (nt_ne hz') a3, pl_succ]
          exact ⟨g0, pl_step G1 g1, pl_step G2 g2, ih z m3 _ Z hz' hz (ok_pl o o3) a3 g3 c3⟩
        · have N3 : lb (node j' x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact fun h => c2 (by rw [(k3 h).2, (i3 h).2]; exact emb_cc)
          refine (Q_node j1 _ _ _ _).mpr ⟨_, k _ (nx_2 N1 N3 W u), ?_⟩
          simp only [u2, lb_node, t1_node, t2_node, t3_node, pd_Q (nt_ne hy') a2, pl_succ]
          exact ⟨g0, pl_step G1 g1, ih y m2 _ Y hy' hy (ok_pl o o2) a2 g2 c2, pl_step G3 g3⟩
      · have N3 : lb (node j' x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact fun h => c1 (by rw [(k3 h).1, (i3 h).1]; exact emb_cc)
        refine (Q_node j1 _ _ _ _).mpr ⟨_, k _ (nx_1 N1 N3 W u), ?_⟩
        simp only [u1, lb_node, t1_node, t2_node, t3_node, pd_Q (nt_ne hx') a1, pl_succ]
        exact ⟨g0, ih x m1 _ X hx' hx (ok_pl o o1) a1 g1 c1, pl_step G2 g2, pl_step G3 g3⟩
    · rw [lb_kk] at lt; exact absurd lt.symm j1
  · have G1 := fun h => is X (lt_kk _ _) hx h fun k => e (emb_in (.inl k))
    obtain ⟨u, mu, g0, g1, g2⟩ := (Q_kk _ _ _).mp n
    rcases T.keep m mu with k | ⟨g, k⟩
    · exact (Q_kk _ _ _).mpr ⟨u, k, g0, pl_step G1 g1, g2⟩
    have lt : lb t = 1 := g.1.symm.trans g0
    rcases nt_shape ht' with h | ⟨j', x, y, z, rfl, j1, -⟩ | ⟨x, c, rfl, hc, hx'⟩
    · exact absurd h tc
    · rw [lb_node] at lt; exact absurd lt j1
    obtain ⟨-, g⟩ := g
    simp only [lb_kk, t1_kk, t2_kk, not_true_eq_false, false_and, or_false, true_and] at g
    obtain ⟨a1, a2⟩ := g
    obtain ⟨o1, o2⟩ := ok_mb o mu
    have oL := (o2.resolve_right fun h => h.1 g0).2
    by_cases f : Emb c a
    · have f' : ¬ Emb x X := fun h => e (emb_nn.mpr (.inr ⟨rfl, h, f, emb_cc⟩))
      refine (Q_kk _ _ _).mpr ⟨_, k _ (nx_k2 lt W u), lb_kb _ _, ?_⟩
      simp only [kb, t1_node, t2_node, t1_kk, pd_Q (nt_ne hx') a1, pl_succ]
      exact ⟨ih x (lt_kk _ _) _ X hx' hx (ok_pl o o1) a1 g1 f', g2⟩
    · refine (Q_kk _ _ _).mpr ⟨_, k _ (nx_k1 lt W u), lb_kb _ _, ?_⟩
      simp only [kb, t1_node, t2_node, t2_kk]
      exact ⟨pl_step G1 g1, LS.quo_mem c a _ hc ha oL a2 g2 f⟩

/-! ### The sets of labels in W/t -/

theorem okb_node (h : j ≠ 1) : OkB (node j p q r) ↔ (p = 0 ∨ Ok (pd p)) ∧ (q = 0 ∨ Ok (pd q)) ∧ (r = 0 ∨ Ok (pd r)) := by
  simp only [OkB, lb_node, t1_node, t2_node, t3_node, h, false_and, false_or, not_false_eq_true, true_and]
theorem okb_kb : OkB (kb p L) ↔ (p = 0 ∨ Ok (pd p)) ∧ LS.ok L := by
  simp only [OkB, kb, lb_node, t1_node, t2_node, true_and, not_true_eq_false, false_and, or_false]
theorem okb_one : ((1 : 𝔐.N) = 0 ∨ Ok (pd (1 : 𝔐.N))) := .inr (by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]; exact ok_nil)
theorem nc_lb : lb (nc : 𝔐.N) ≠ 1 := by
  rw [nc, lb_node]; exact fun h => succ_ne_zero _ (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
theorem okb_nc : OkB (nc : 𝔐.N) := by
  have k := nc_lb (𝔐 := 𝔐)
  rw [nc, lb_node] at k
  exact (okb_node k).mpr ⟨okb_one, okb_one, okb_one⟩
theorem ok_en : (en : 𝔐.N) = 0 ∨ Ok (pd (en : 𝔐.N)) := .inr (by rw [en, pd_succ]; exact ok_cons.mpr ⟨okb_nc, ok_nil⟩)
/-- **The sets of labels in W/t are again in `LS.ok`.** -/
theorem ok_qq (h : Nt t) (o : Ok W) (m : Q t W ≠ 0) : Ok (qq t W) := by
  refine strong2 (R := fun t W => Nt t → Ok W → Q t W ≠ 0 → Ok (qq t W)) (by rdd [sig_nt.ap1, sig_Ok.ap1, fn_Q.app2, fn_qq.app2]) (fun t ih W h o m => ?_) t W h o m
  by_cases tc : t = cc
  · rw [tc] at m ⊢; rw [qq_cc ((Q_cc _).mp m)]; exact ok_nil
  obtain ⟨F, T⟩ := tail_ex (nt_ne h) tc W
  -- a place with a quotient
  have P (x a : 𝔐.N) (hx : Nt x) (l : x < t) (k : a = 0 ∨ Ok (pd a)) (n : Q x (pl W a) ≠ 0) : pd (Q x (pl W a)) = 0 ∨ Ok (pd (pd (Q x (pl W a)))) :=
    .inr (ih x l _ hx (ok_pl o k) n)
  have N (b r : 𝔐.N) (g : ht Q t W b) (kb : OkB b) (kr : Ok r) : Ok (nx Q t W b r) := by
    obtain ⟨g0, g⟩ := g
    obtain ⟨o1, o2⟩ := kb
    rcases nt_shape h with rfl | ⟨j, x, y, z, rfl, j1, -, -, -, hx, hy, hz⟩ | ⟨x, c, rfl, hc, hx⟩
    · exact absurd rfl tc
    · obtain ⟨l1, l2, l3⟩ := lt_node j x y z
      simp only [lb_node, t1_node, t2_node, t3_node, j1, not_false_eq_true, false_and, false_or, true_and] at g g0
      obtain ⟨a1, a2, a3⟩ := g
      have b1 : lb b ≠ 1 := by rwa [g0]
      obtain ⟨-, o2, o3⟩ := o2.resolve_left fun h => b1 h.1
      have U1 : OkB (u1 Q (node j x y z) W b) := by rw [u1, t1_node, okb_node b1]; exact ⟨P x _ hx l1 o1 a1, o2, o3⟩
      have U2 : OkB (u2 Q (node j x y z) W b) := by rw [u2, t2_node, okb_node b1]; exact ⟨o1, P y _ hy l2 o2 a2, o3⟩
      have U3 : OkB (u3 Q (node j x y z) W b) := by rw [u3, t3_node, okb_node b1]; exact ⟨o1, o2, P z _ hz l3 o3 a3⟩
      rw [nx, if_neg (by rwa [lb_node])]; split_ifs <;> simp only [ok_cons, U1, U2, U3, kr, true_and]
    · simp only [lb_kk, t1_kk, t2_kk, not_true_eq_false, false_and, or_false, true_and] at g g0
      obtain ⟨a1, a2⟩ := g
      have oL := (o2.resolve_right fun h => h.1 g0).2
      rw [nx, if_pos (lb_kk _ _)]; simp only [t1_kk, t2_kk]
      exact ok_cons.mpr ⟨okb_kb.mpr ⟨o1, LS.ok_quo c _ hc oL a2⟩, ok_cons.mpr ⟨okb_kb.mpr ⟨P x _ hx (lt_kk _ _) o1 a1, oL⟩, kr⟩⟩
  rw [T.quo]
  have key : ∀ R, R ≤ W → Ok R → F R ≠ 0 → Ok (pd (F R)) := by
    refine strong1 (by have a : Fn fun v : Fin 1 → 𝔐.N => pd (F (v 0)) := by tdd [T.fn.app1]
                       rdd [sig_Ok.ap1, T.fn.app1, a]) fun R ih l o h => ?_
    by_cases R0 : R = 0
    · rw [R0, T.nil] at h; exact absurd rfl h
    obtain ⟨k1, k2⟩ := (ok_def.mp o).resolve_left R0
    by_cases g : ht Q t W (hd R)
    · rw [T.hit R l R0 g, pd_succ]; exact N _ _ g k2 k1
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      rw [e, pd_succ]; exact ok_cons.mpr ⟨k2, ih _ (tl_lt R0) ((tl_le R).trans l) k1 a⟩
  exact key W le_rfl o (T.mem.mp m)

/-! ### The name of all terms -/

theorem ok_top : Ok (top : 𝔐.N) := by
  have e := ok_en (𝔐 := 𝔐)
  unfold top bg bh bf
  simp only [ok_cons, okb_nc, okb_node n21, okb_node n31, okb_node n01, okb_kb, e, true_and, true_or, LS.ok_zero, ok_nil]
/-- **Each term is in the name `top`.** -/
theorem mem_top (h : Nt t) : Q t top ≠ 0 := by
  have e : Q cc (pl top en : 𝔐.N) ≠ 0 := by rw [en, pl_succ, Q_cc]; exact mb_cons.mpr (.inl rfl)
  refine strong1 (R := fun t => Nt t → Q t top ≠ 0) (by rdd [sig_nt.ap1, fn_Q.app2]) (fun t ih h => ?_) t h
  rcases nt_cases h with rfl | ⟨x, y, rfl, k1, k2⟩ | ⟨x, b, rfl, k1, k2⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩ | ⟨x, rfl, k⟩
  · exact (Q_cc _).mpr (by simp [top, mb_cons])
  · refine (Q_node n01 _ _ _ _).mpr ⟨bh, by simp [top, mb_cons], ?_⟩
    simp only [bh, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 k1, ih _ (lt_node _ _ _ _).2.1 k2, e⟩
  · refine (Q_kk _ _ _).mpr ⟨kb 0 0, by simp [top, mb_cons], lb_kb _ _, ?_⟩
    simp only [kb, t1_node, t2_node, pl_zero]
    exact ⟨ih _ (lt_kk _ _) k1, LS.mem_zero _ k2⟩
  · refine (Q_node n21 _ _ _ _).mpr ⟨bf, by simp [top, mb_cons], ?_⟩
    simp only [bf, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 k1, ih _ (lt_node _ _ _ _).2.1 k2, ih _ (lt_node _ _ _ _).2.2 k3⟩
  · refine (Q_node n31 _ _ _ _).mpr ⟨bg, by simp [top, mb_cons], ?_⟩
    simp only [bg, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, e, e, ih _ (lt_node _ _ _ _).2.2 k⟩

end LogicUnity.CrossRepo.WeakBase.Gup.Box
