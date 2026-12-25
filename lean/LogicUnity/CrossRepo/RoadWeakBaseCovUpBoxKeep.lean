import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxTerm

/-!
# WEAK BASE, the well-order for the covering, upper side: the quotient W/t loses no term in which t is not embedded

After `cover-order/PROOF.md`, section 4, Lemma 5. In every model of RCA₀.
* `Ok S W`: each set of labels in W, at any depth, is one of `S.ok`.
* `in_N`: the name N contains each term of W in which `node 0 x (tb b) n` is not embedded.
* **`keep5`**: if t and s are in S(W) and t is not embedded in s, then s is in S(W/t).
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d p q r s t u w x y z j L R W W' X q1 q2 : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le)
open NxE.Clo (Kl fn_Kl lP fn_lP L0 lab_rec L0_lab lt_Kl lP_Kl t2_Kl tb_Kl fp fp_L0 fp_ne lb_cases sig_lb lb_L0 lb_Kl)
open NxE.Clo.Cut (Cp sig_cp cp_cases)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The sets of labels in a name -/

section
variable (S : LS 𝔐)
open Classical in
theorem ok_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ W, F W = if W = 0 ∨ (F (tl W) = 1 ∧ (t1 (hd W) = 0 ∨ F (pd (t1 (hd W))) = 1) ∧
    (lb (hd W) = 1 ∧ S.ok (t2 (hd W)) ∨ ¬ lb (hd W) = 1 ∧ (t2 (hd W) = 0 ∨ F (pd (t2 (hd W))) = 1) ∧ (t3 (hd W) = 0 ∨ F (pd (t3 (hd W))) = 1))) then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 ∨ (ent s (tl W) = 1 ∧ (t1 (hd W) = 0 ∨ ent s (pd (t1 (hd W))) = 1) ∧
    (lb (hd W) = 1 ∧ S.ok (t2 (hd W)) ∨ ¬ lb (hd W) = 1 ∧ (t2 (hd W) = 0 ∨ ent s (pd (t2 (hd W))) = 1) ∧ (t3 (hd W) = 0 ∨ ent s (pd (t3 (hd W))) = 1))) then 1 else 0) (by tdd [S.sig_ok.ap1])
  refine ⟨F, hF, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  by_cases W0 : W = 0
  · rw [if_pos (.inl W0), if_pos (.inl W0)]
  have l {a : 𝔐.N} (h : a ≤ hd W) : pd a < W := ((pd_le a).trans h).trans_lt (hd_lt W0)
  rw [val _ (tl_lt W0), val _ (l (t1_le _)), val _ (l (t2_le _)), val _ (l (t3_le _))]
/-- **Each set of labels in W is one of `S.ok`.** -/
def Ok (W : 𝔐.N) : Prop := (ok_ex S).choose W = 1
theorem sig_Ok : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ok S (v 0) := by unfold Ok; rdd [(ok_ex S).choose_spec.1.app1]
/-- The same for one box. -/
def OkB (b : 𝔐.N) : Prop := (t1 b = 0 ∨ Ok S (pd (t1 b))) ∧ (lb b = 1 ∧ S.ok (t2 b) ∨ ¬ lb b = 1 ∧ (t2 b = 0 ∨ Ok S (pd (t2 b))) ∧ (t3 b = 0 ∨ Ok S (pd (t3 b))))
theorem ok_def : Ok S W ↔ W = 0 ∨ (Ok S (tl W) ∧ OkB S (hd W)) := by
  conv_lhs => rw [Ok, (ok_ex S).choose_spec.2]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne.symm h
theorem ok_nil : Ok S 0 := (ok_def S).mpr (.inl rfl)
theorem ok_cons : Ok S (cons b R) ↔ OkB S b ∧ Ok S R := by rw [ok_def, or_iff_right (cons_ne _ _), tl_cons, hd_cons, and_comm]
theorem ok_mb (h : Ok S W) (m : Mb b W) : OkB S b := by
  revert h m
  refine strong1 (R := fun W => Ok S W → Mb b W → OkB S b) (((sig_Ok S).ap1 (.var 0)).imp ((sig_mb.ap2 (.const _) (.var 0)).imp (Wob.sig_out (OkB S b)))) (fun W ih h m => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact absurd m mb_nil
  obtain ⟨h, k⟩ := ((ok_def S).mp h).resolve_left W0
  rcases (mb_ne W0).mp m with rfl | m
  · exact k
  · exact ih _ (tl_lt W0) h m
theorem ok_pl (h : Ok S W) (k : a = 0 ∨ Ok S (pd a)) : Ok S (pl W a) := by
  by_cases a0 : a = 0
  · rwa [a0, pl_zero]
  · rw [pl_ne a0]; exact k.resolve_left a0

/-! ### The boxes of the quotient -/

theorem lb_kb (p L d : 𝔐.N) : lb (kb p L d) = 1 := by rw [kb, lb_node]
open Classical in
theorem mb_nx (t W b r u : 𝔐.N) : Mb u (nx S (Q S) t W b r) ↔ Mb u (nx S (Q S) t W b 0) ∨ Mb u r := by
  unfold nx; split_ifs <;> simp only [mb_cons, mb_nil, or_false] <;> tauto
section
variable {S} {F : 𝔐.N → 𝔐.N} (T : Tail S F t W)
include T
theorem Tail.of_mb (l : R ≤ W) (m : Mb b R) (h : ht S (Q S) t W b) : F R ≠ 0 := by
  revert l m
  refine strong1 (R := fun R => R ≤ W → Mb b R → F R ≠ 0) (by rdd [sig_mb.ap2, T.fn.app1]) (fun R ih l m => ?_) R
  by_cases R0 : R = 0
  · rw [R0] at m; exact absurd m mb_nil
  rcases (mb_ne R0).mp m with rfl | m
  · rw [T.hit R l R0 h]; exact succ_ne_zero _
  · exact T.go R l R0 (ih _ (tl_lt R0) ((tl_le R).trans l) m)
theorem sig_ht : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => ht S (Q S) (v 0) (v 1) (v 2) := by
  unfold ht Bl; tdd [(fn_Q S).app2, fn_pl.app2, S.sig_mem.ap2, fn_dp.app1, fn_lP.app1]
theorem Tail.box (l : R ≤ W) (h : F R ≠ 0) : ∃ b, b < R + 1 ∧ Mb b R ∧ ht S (Q S) t W b := by
  revert l h
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → ∃ b, b < R + 1 ∧ Mb b R ∧ ht S (Q S) t W b) (by have := sig_ht T; rdd [sig_mb.ap2, T.fn.app1, this.ap3]) (fun R ih l h => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  by_cases g : ht S (Q S) t W (hd R)
  · exact ⟨_, (hd_le R).trans_lt (lt_succ_self R), (mb_ne R0).mpr (.inl rfl), g⟩
  · obtain ⟨b, k, m, g⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) (T.miss R l R0 g h).1
    exact ⟨b, k.trans_le (add_le_add_left (tl_le R) 1), (mb_ne R0).mpr (.inr m), g⟩
theorem Tail.keep1 (h : F W ≠ 0) (m : Mb b W) (u : 𝔐.N) : Mb b (pd (F W)) ∨ (ht S (Q S) t W b ∧ (Mb u (nx S (Q S) t W b 0) → Mb u (pd (F W)))) := by
  have key : ∀ R, R ≤ W → F R ≠ 0 → Mb b R → Mb b (pd (F R)) ∨ (ht S (Q S) t W b ∧ (Mb u (nx S (Q S) t W b 0) → Mb u (pd (F R)))) := by
    refine strong1 ?_ fun R ih l h m => ?_
    · have o1 : Sig0 𝔐 fun _ : Fin 1 → 𝔐.N => ht S (Q S) t W b := Wob.sig_out _
      have o2 : Sig0 𝔐 fun _ : Fin 1 → 𝔐.N => Mb u (nx S (Q S) t W b 0) := Wob.sig_out _
      have o3 (c : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mb c (pd (F (v 0))) := by tdd [sig_mb.ap2, T.fn.app1]
      refine Sig0.imp (by rdd) (Sig0.imp (by rdd [T.fn.app1]) (Sig0.imp (by rdd [sig_mb.ap2]) ((o3 b).or (o1.and (o2.imp (o3 u))))))
    by_cases R0 : R = 0
    · rw [R0] at m; exact absurd m mb_nil
    by_cases g : ht S (Q S) t W (hd R)
    · rw [T.hit R l R0 g, pd_succ, mb_nx S t W (hd R) (tl R) b, mb_nx S t W (hd R) (tl R) u]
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
theorem Tail.keep (h : Q S t W ≠ 0) (m : Mb b W) : Mb b (qq S t W) ∨ (ht S (Q S) t W b ∧ ∀ u, Mb u (nx S (Q S) t W b 0) → Mb u (qq S t W)) := by
  rw [T.quo]
  by_cases k : Mb b (pd (F W))
  · exact .inl k
  · exact .inr ⟨((T.keep1 (T.mem.mp h) m 0).resolve_left k).1, fun u => ((T.keep1 (T.mem.mp h) m u).resolve_left k).2⟩
end
/-- **t is in S(W) iff some box contains it.** -/
theorem Q_mem (t0 : t ≠ 0) (tc : t ≠ cc) (tn : t ≠ atom 0) : Q S t W ≠ 0 ↔ ∃ b, Mb b W ∧ ht S (Q S) t W b := by
  obtain ⟨F, T⟩ := tail_ex S t0 tc tn W
  rw [T.mem]
  exact ⟨fun h => (T.box le_rfl h).imp fun _ h => h.2, fun ⟨_, m, h⟩ => T.of_mb le_rfl m h⟩
theorem Q_Kl (x b W : 𝔐.N) : Q S (Kl x b) W ≠ 0 ↔ ∃ c, Mb c W ∧ lb c = 1 ∧ Q S x (pl W (t1 c)) ≠ 0 ∧ S.mem b (t2 c) ∧ Bl (dp b) (t3 c) := by
  have e1 : lb (Kl x b) = 1 := by rw [Kl, lb_node]
  rw [Q_mem S (t := Kl x b) (node_ne _ _ _ _) (node_ne_atom _ _ _ _ _) (node_ne_atom _ _ _ _ _)]
  simp only [ht, lP_Kl, t2_Kl, e1, true_and, not_true_eq_false, false_and, or_false]
theorem Q_node (h : j ≠ 1) (x y z W : 𝔐.N) : Q S (node j x y z) W ≠ 0 ↔ ∃ c, Mb c W ∧ lb c = j ∧ Q S x (pl W (t1 c)) ≠ 0 ∧ Q S y (pl W (t2 c)) ≠ 0 ∧ Q S z (pl W (t3 c)) ≠ 0 := by
  rw [Q_mem S (node_ne _ _ _ _) (node_ne_atom _ _ _ _ _) (node_ne_atom _ _ _ _ _)]
  simp only [ht, lb_node, t1_node, t2_node, t3_node, h, not_false_eq_true, false_and, false_or, true_and]
/-- A term in a place stays if it stays in the whole name. -/
theorem pl_step (h : Q S x W ≠ 0 → Q S x W' ≠ 0) (g : Q S x (pl W a) ≠ 0) : Q S x (pl W' a) ≠ 0 := by
  by_cases a0 : a = 0
  · rw [a0, pl_zero] at g ⊢; exact h g
  · rwa [pl_ne a0] at g ⊢

/-! ### The tails, and the name N -/

/-- The tails are in a name of kind 2. -/
theorem tail_mem (h : K2 W) (k : NxE.Clo.Lb b) : Q S (NxE.Clo.tb b) W ≠ 0 := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → Q S (NxE.Clo.tb b) W ≠ 0) (by rdd [sig_lb.ap1, (fn_Q S).app2, NxE.Clo.fn_tb.app1]) (fun b ih k => ?_) b k
  have n := (Q_a0 S W).mpr h.2.2
  rcases lb_cases k with rfl | ⟨P, b, rfl, -, k⟩
  · rwa [tb_L0]
  rw [tb_Kl]; split_ifs with b0
  · exact n
  refine (Q_node S one_ne.symm _ _ _ _).mpr ⟨bh, h.2.1, ?_⟩
  simp only [bh, lb_node, t1_node, t2_node, t3_node, pl_zero, en, pl_succ]
  exact ⟨trivial, n, ih _ (lt_Kl _ _).2 k, (Q_a0 S _).mpr (mb_cons.mpr (.inl rfl))⟩
/-- The boxes of N. -/
theorem N_mb (c : 𝔐.N) (m : Mb b W) : Mb b (nN c W) ∨ (b = bh ∧ Mb (node 0 (fst c) 0 en) (nN c W) ∧ Mb (node 0 0 (fst (snd c)) en) (nN c W)) ∨
    ((lb b = 1 ∧ t1 b = 0) ∧ Mb (kb 0 (t2 b) (snd (snd c))) (nN c W) ∧ Mb (kb (fst c) 0 0) (nN c W)) := by
  revert m
  refine strong1 (R := fun W => Mb b W → Mb b (nN c W) ∨ (b = bh ∧ Mb (node 0 (fst c) 0 en) (nN c W) ∧ Mb (node 0 0 (fst (snd c)) en) (nN c W)) ∨
    ((lb b = 1 ∧ t1 b = 0) ∧ Mb (kb 0 (t2 b) (snd (snd c))) (nN c W) ∧ Mb (kb (fst c) 0 0) (nN c W))) ?_ (fun W ih m => ?_) W
  · have o3 (u : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mb u (nN c (v 0)) := by rdd [sig_mb.ap2, fn_nN.app2]
    exact (sig_mb.ap2 (.const _) (.var 0)).imp ((o3 _).or (((Wob.sig_out _).and ((o3 _).and (o3 _))).or ((Wob.sig_out _).and ((o3 _).and (o3 _)))))
  by_cases W0 : W = 0
  · rw [W0] at m; exact absurd m mb_nil
  have e : nN c W = nS1 c (hd W) (nN c (tl W)) := ((nN_ex.choose_spec.2 c W).resolve_left fun h => W0 h.1).2
  have up {u : 𝔐.N} (h : Mb u (nN c (tl W))) : Mb u (nN c W) := by
    rw [e, nS1]; split_ifs <;> simp only [mb_cons] <;> tauto
  rcases (mb_ne W0).mp m with rfl | m
  · rw [e, nS1]; split_ifs with h k
    · right; left; exact ⟨h, by simp [mb_cons], by simp [mb_cons]⟩
    · right; right; exact ⟨k, by simp [mb_cons], by simp [mb_cons]⟩
    · left; simp [mb_cons]
  · rcases ih _ (tl_lt W0) m with h | ⟨h, k, l⟩ | ⟨h, k, l⟩
    · exact .inl (up h)
    · exact .inr (.inl ⟨h, up k, up l⟩)
    · exact .inr (.inr ⟨h, up k, up l⟩)
theorem nc_lb : lb (nc : 𝔐.N) ≠ 1 ∧ lb (nn : 𝔐.N) ≠ 1 ∧ (nc : 𝔐.N) ≠ bh ∧ (nn : 𝔐.N) ≠ bh := by
  have k (n : ℕ) : (sc (n + 1 + 1) : 𝔐.N) ≠ 1 := fun h => succ_ne_zero _ (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have k0 (n : ℕ) : (sc (n + 1) : 𝔐.N) ≠ 0 := succ_ne_zero _
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [nc, lb_node]; exact k 2
  · rw [nn, lb_node]; exact k 3
  · exact k0 3 (node_inj.mp h).1
  · exact k0 4 (node_inj.mp h).1
/-- **N loses no term in which `node 0 x (tb b) n` is not embedded.** -/
theorem in_N (hb : NxE.Clo.Lb b) (b0 : b ≠ L0) (x : 𝔐.N) (h1 : ∀ Y, Cs Y → Q S Y W ≠ 0 → ¬ Emb x Y → Q S Y q1 ≠ 0) (h2 : ∀ Y, Cs Y → Q S Y W ≠ 0 → ¬ Emb (NxE.Clo.tb b) Y → Q S Y q2 ≠ 0) (hX : Cs X) (m : Q S X W ≠ 0)
    (e : ¬ Emb (node 0 x (NxE.Clo.tb b) (atom 0)) X) : Q S X (nN (pair (q1 + 1) (pair (q2 + 1) (dp b + 1))) W) ≠ 0 := by
  revert hX m e
  set N := nN (pair (q1 + 1) (pair (q2 + 1) (dp b + 1))) W with hN
  refine strong1 (R := fun X => Cs X → Q S X W ≠ 0 → ¬ Emb (node 0 x (NxE.Clo.tb b) (atom 0)) X → Q S X N ≠ 0) (by rdd [sig_cs.ap1, (fn_Q S).app2, sig_emb.ap2]) (fun X ih hX m e => ?_) X
  have K (u : 𝔐.N) (h : Mb u W) := N_mb (pair (q1 + 1) (pair (q2 + 1) (dp b + 1))) h
  simp only [fst_pair, snd_pair, ← hN] at K
  obtain ⟨c1, c2, c3, c4⟩ := nc_lb (𝔐 := 𝔐)
  rcases cs_cases hX with rfl | rfl | ⟨j, X, Y, Z, rfl, j1, -, -, j3, hx, hy, hz⟩ | ⟨X, a, rfl, ha, hx⟩
  · rw [Q_a0] at m ⊢
    exact ((K _ m).resolve_right (by rintro (h | h); exacts [c4 h.1, c2 h.1.1]))
  · rw [Q_cc] at m ⊢
    exact ((K _ m).resolve_right (by rintro (h | h); exacts [c3 h.1, c1 h.1.1]))
  · obtain ⟨l1, l2, l3⟩ := lt_node j X Y Z
    have E1 := ih X l1 hx; have E2 := ih Y l2 hy; have E3 := ih Z l3 hz
    have G1 := fun h => E1 h fun k => e (emb_in (.inl k)); have G2 := fun h => E2 h fun k => e (emb_in (.inr (.inl k))); have G3 := fun h => E3 h fun k => e (emb_in (.inr (.inr k)))
    obtain ⟨u, mu, g0, g1, g2, g3⟩ := (Q_node S j1 _ _ _ _).mp m
    rcases K u mu with k | ⟨rfl, k1, k2⟩ | ⟨k, -⟩
    · exact (Q_node S j1 _ _ _ _).mpr ⟨u, k, g0, pl_step S G1 g1, pl_step S G2 g2, pl_step S G3 g3⟩
    · simp only [bh, lb_node, t1_node, t2_node, t3_node, pl_zero, en, pl_succ] at g0 g1 g2 g3
      subst g0
      by_cases f : Emb x X
      · have f' : ¬ Emb (NxE.Clo.tb b) Y := fun f' => e (emb_nn.mpr (.inr ⟨rfl, f, f', by rw [j3 rfl]; exact emb_a0⟩))
        refine (Q_node S j1 _ _ _ _).mpr ⟨_, k2, ?_⟩
        simp only [lb_node, t1_node, t2_node, t3_node, pl_zero, en, pl_succ]
        exact ⟨trivial, G1 g1, h2 _ hy g2 f', g3⟩
      · refine (Q_node S j1 _ _ _ _).mpr ⟨_, k1, ?_⟩
        simp only [lb_node, t1_node, t2_node, t3_node, pl_zero, en, pl_succ]
        exact ⟨trivial, h1 _ hx g1 f, G2 g2, g3⟩
    · exact absurd (g0.symm.trans k.1) j1
  · have G1 := fun h => ih X (lt_Kl _ _).1 hx h fun k => e (Kl_part k _)
    obtain ⟨u, mu, g0, g1, g2, g3⟩ := (Q_Kl S _ _ _).mp m
    rcases K u mu with k | ⟨rfl, -⟩ | ⟨⟨-, k0⟩, k1, k2⟩
    · exact (Q_Kl S _ _ _).mpr ⟨u, k, g0, pl_step S G1 g1, g2, g3⟩
    · rw [bh, lb_node] at g0; exact absurd g0.symm one_ne
    · rw [k0, pl_zero] at g1
      by_cases f : Emb x X
      · have l : dp a < dp b := by
          by_contra l
          have := emb_fp hb ha (not_lt.mp l) f
          rw [fp_ne b0] at this
          exact e (emb_in (.inl this))
        refine (Q_Kl S _ _ _).mpr ⟨_, k1, ?_⟩
        simp only [kb, lb_node, t1_node, t2_node, t3_node, pl_zero]
        exact ⟨trivial, G1 g1, g2, .inr (add_lt_add_left l 1)⟩
      · refine (Q_Kl S _ _ _).mpr ⟨_, k2, ?_⟩
        simp only [kb, lb_node, t1_node, t2_node, t3_node, pl_succ]
        exact ⟨trivial, h1 _ hx g1 f, S.mem_zero _ ha, .inl rfl⟩

/-! ### The quotients by c and n -/

theorem mb_qN (m : Mb b W) (h : b = nc ∨ lb b = 1 + 1) : Mb b (qN W) := by
  revert m
  refine strong1 (R := fun W => Mb b W → Mb b (qN W)) (by rdd [sig_mb.ap2, fn_qN.app1]) (fun W ih m => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact absurd m mb_nil
  classical
  have e : qN W = _ := (qN_ex.choose_spec.2 W)
  rw [if_neg W0] at e
  rcases (mb_ne W0).mp m with rfl | m
  · rw [e, if_pos h, mb_cons]; exact .inl rfl
  · have := ih _ (tl_lt W0) m
    rw [e]; split_ifs
    · exact mb_cons.mpr (.inr this)
    · exact this
theorem keep_n (hs : Cs s) (m : Q S s W ≠ 0) (e : ¬ Emb (atom 0) s) : Q S s (qN W) ≠ 0 := by
  revert hs m e
  refine strong1 (R := fun s => Cs s → Q S s W ≠ 0 → ¬ Emb (atom 0) s → Q S s (qN W) ≠ 0) (by rdd [sig_cs.ap1, (fn_Q S).app2, sig_emb.ap2]) (fun s ih hs m e => ?_) s
  rcases cs_cases hs with rfl | rfl | ⟨j, X, Y, Z, rfl, j1, j2, -, -, hx, hy, hz⟩ | ⟨X, a, rfl, ha, hx⟩
  · exact absurd emb_a0 e
  · rw [Q_cc] at m ⊢; exact mb_qN m (.inl rfl)
  · obtain ⟨l1, l2, l3⟩ := lt_node j X Y Z
    obtain ⟨u, mu, g0, g1, g2, g3⟩ := (Q_node S j1 _ _ _ _).mp m
    exact (Q_node S j1 _ _ _ _).mpr ⟨u, mb_qN mu (.inr (g0.trans (j2.resolve_right e))), g0, pl_step S (fun h => ih X l1 hx h fun k => e (emb_in (.inl k))) g1,
      pl_step S (fun h => ih Y l2 hy h fun k => e (emb_in (.inr (.inl k)))) g2, pl_step S (fun h => ih Z l3 hz h fun k => e (emb_in (.inr (.inr k)))) g3⟩
  · exact absurd (emb_in (.inr (.inr emb_a0))) e

/-! ### Lemma 5 -/

theorem lb_t (h : Cq t) (tc : t ≠ cc) (tn : t ≠ atom 0) : lb t ≠ sc 4 ∧ lb t ≠ sc 5 := by
  have s1 : (1 : 𝔐.N) = sc 1 := (_root_.zero_add _).symm
  have s2 : (1 + 1 : 𝔐.N) = sc 2 := congrArg (· + 1) s1
  have s3 : (1 + 1 + 1 : 𝔐.N) = sc 3 := congrArg (· + 1) s2
  have k : ∃ i, i < 4 ∧ lb t = sc i := by
    rcases cq_cases h with h | h | ⟨j, x, y, z, rfl, -, jj, -⟩ | ⟨x, c, rfl, -⟩
    · exact absurd h tn
    · exact absurd h tc
    · rw [lb_node]; rcases jj with rfl | rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨2, by omega, s2⟩, ⟨3, by omega, s3⟩]
    · exact ⟨1, by omega, by rw [Kl, lb_node, s1]⟩
  obtain ⟨i, l, e⟩ := k
  rw [e]; exact ⟨sc_inj.not.mpr (by omega), sc_inj.not.mpr (by omega)⟩
theorem nx_1 (h : lb t ≠ 1) (k : lb t ≠ 1 + 1 + 1) (W b : 𝔐.N) : Mb (u1 (Q S) t W b) (nx S (Q S) t W b 0) := by
  rw [nx, if_neg h, if_neg k]; split_ifs <;> simp [mb_cons]
theorem nx_2 (h : lb t ≠ 1) (k : lb t ≠ 1 + 1 + 1) (W b : 𝔐.N) : Mb (u2 (Q S) t W b) (nx S (Q S) t W b 0) := by
  rw [nx, if_neg h, if_neg k]; split_ifs <;> simp [mb_cons]
theorem nx_3 (h : lb t ≠ 1) (k : lb t ≠ 0) (W b : 𝔐.N) : Mb (u3 (Q S) t W b) (nx S (Q S) t W b 0) := by
  rw [nx, if_neg h, if_neg k]; split_ifs <;> simp [mb_cons]
theorem lb_Kl' (x b : 𝔐.N) : lb (Kl x b) = 1 := by rw [Kl, lb_node]
/-- **The quotient W/t loses no term in which t is not embedded.** -/
theorem keep5 (ht' : Cq t) (hs : Cs s) (o : Ok S W) (m : Q S t W ≠ 0) (n : Q S s W ≠ 0) (e : ¬ Emb t s) : Q S s (qq S t W) ≠ 0 := by
  revert ht' hs o m n e
  refine strong3 (R := fun t W s => Cq t → Cs s → Ok S W → Q S t W ≠ 0 → Q S s W ≠ 0 → ¬ Emb t s → Q S s (qq S t W) ≠ 0)
    (by tdd [sig_cq.ap1, sig_cs.ap1, (sig_Ok S).ap1, (fn_Q S).app2, (fn_qq S).app2, sig_emb.ap2]) (fun t ih W s ht' hs o m n e => ?_) t W s
  have t0 := cq_ne ht'
  by_cases tc : t = cc
  · rw [tc] at m e ⊢
    rcases hs with rfl | hs
    · rw [qq_cc S ((Q_cc S W).mp m), qC, if_pos ((Q_a0 S W).mp n), Q_a0]; exact mb_cons.mpr (.inl rfl)
    · exact absurd (cc_emb hs) e
  by_cases tn : t = atom 0
  · rw [tn] at m e ⊢; rw [qq_a0 S ((Q_a0 S W).mp m)]; exact keep_n S hs n e
  obtain ⟨F, T⟩ := tail_ex S t0 tc tn W
  obtain ⟨l4, l5⟩ := lb_t ht' tc tn
  revert hs n e
  refine strong1 (R := fun s => Cs s → Q S s W ≠ 0 → ¬ Emb t s → Q S s (qq S t W) ≠ 0) (by rdd [sig_cs.ap1, (fn_Q S).app2, sig_emb.ap2]) (fun s is hs n e => ?_) s
  rcases cs_cases hs with rfl | rfl | ⟨j, X, Y, Z, rfl, j1, -, i3, i0, hx, hy, hz⟩ | ⟨X, a, rfl, ha, hx⟩
  · rw [Q_a0] at n ⊢; exact (T.keep m n).resolve_right fun g => l5 (g.1.1.symm.trans (by rw [nn, lb_node]))
  · rw [Q_cc] at n ⊢; exact (T.keep m n).resolve_right fun g => l4 (g.1.1.symm.trans (by rw [nc, lb_node]))
  · obtain ⟨l1, l2, l3⟩ := lt_node j X Y Z
    have G1 := fun h => is X l1 hx h fun k => e (emb_in (.inl k)); have G2 := fun h => is Y l2 hy h fun k => e (emb_in (.inr (.inl k))); have G3 := fun h => is Z l3 hz h fun k => e (emb_in (.inr (.inr k)))
    obtain ⟨u, mu, g0, g1, g2, g3⟩ := (Q_node S j1 _ _ _ _).mp n
    rcases T.keep m mu with k | ⟨g, k⟩
    · exact (Q_node S j1 _ _ _ _).mpr ⟨u, k, g0, pl_step S G1 g1, pl_step S G2 g2, pl_step S G3 g3⟩
    have lt : lb t = j := g.1.symm.trans g0
    rcases cq_cases ht' with h | h | ⟨j', x, y, z, rfl, -, -, k3, k0, hx', hy', hz'⟩ | ⟨x, c, rfl, -⟩
    · exact absurd h tn
    · exact absurd h tc
    · rw [lb_node] at lt; subst lt
      obtain ⟨m1, m2, m3⟩ := lt_node j' x y z
      obtain ⟨-, g⟩ := g
      simp only [lb_node, t1_node, t2_node, t3_node, j1, not_false_eq_true, false_and, false_or, true_and] at g
      obtain ⟨a1, a2, a3⟩ := g
      obtain ⟨o1, o2⟩ := ok_mb S o mu
      obtain ⟨-, o2, o3⟩ := o2.resolve_left fun h => j1 (g0.symm.trans h.1)
      have N1 : lb (node j' x y z) ≠ 1 := by rwa [lb_node]
      by_cases c1 : Emb x X
      · by_cases c2 : Emb y Y
        · have c3 : ¬ Emb z Z := fun h => e (emb_nn.mpr (.inr ⟨rfl, c1, c2, h⟩))
          have N0 : lb (node j' x y z) ≠ 0 := by rw [lb_node]; exact fun h => c3 (by rw [k0 h, i0 h]; exact emb_a0)
          refine (Q_node S j1 _ _ _ _).mpr ⟨_, k _ (nx_3 S N1 N0 W u), ?_⟩
          simp only [u3, lb_node, t1_node, t2_node, t3_node, pd_Q S (cq_ne hz') a3, pl_succ]
          exact ⟨g0, pl_step S G1 g1, pl_step S G2 g2, ih z m3 _ Z hz' hz (ok_pl S o o3) a3 g3 c3⟩
        · have N3 : lb (node j' x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact fun h => c2 (by rw [(k3 h).2, (i3 h).2]; exact emb_a0)
          refine (Q_node S j1 _ _ _ _).mpr ⟨_, k _ (nx_2 S N1 N3 W u), ?_⟩
          simp only [u2, lb_node, t1_node, t2_node, t3_node, pd_Q S (cq_ne hy') a2, pl_succ]
          exact ⟨g0, pl_step S G1 g1, ih y m2 _ Y hy' hy (ok_pl S o o2) a2 g2 c2, pl_step S G3 g3⟩
      · have N3 : lb (node j' x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact fun h => c1 (by rw [(k3 h).1, (i3 h).1]; exact emb_a0)
        refine (Q_node S j1 _ _ _ _).mpr ⟨_, k _ (nx_1 S N1 N3 W u), ?_⟩
        simp only [u1, lb_node, t1_node, t2_node, t3_node, pd_Q S (cq_ne hx') a1, pl_succ]
        exact ⟨g0, ih x m1 _ X hx' hx (ok_pl S o o1) a1 g1 c1, pl_step S G2 g2, pl_step S G3 g3⟩
    · rw [lb_Kl'] at lt; exact absurd lt.symm j1
  · have G1 := fun h => is X (lt_Kl _ _).1 hx h fun k => e (Kl_part k _)
    obtain ⟨u, mu, g0, g1, g2, g3⟩ := (Q_Kl S _ _ _).mp n
    rcases T.keep m mu with k | ⟨g, k⟩
    · exact (Q_Kl S _ _ _).mpr ⟨u, k, g0, pl_step S G1 g1, g2, g3⟩
    have lt : lb t = 1 := g.1.symm.trans g0
    rcases cq_cases ht' with h | h | ⟨j', x, y, z, rfl, j1, -⟩ | ⟨x, c, rfl, hc, hx'⟩
    · exact absurd h tn
    · exact absurd h tc
    · rw [lb_node] at lt; exact absurd lt j1
    obtain ⟨-, g⟩ := g
    simp only [lb_Kl', lP_Kl, t2_Kl, not_true_eq_false, false_and, or_false, true_and] at g
    obtain ⟨a1, a2, a3⟩ := g
    obtain ⟨o1, o2⟩ := ok_mb S o mu
    have oL := (o2.resolve_right fun h => h.1 g0).2
    have lx := (lt_Kl x c).1
    by_cases q : K2 W ∧ t1 u = 0
    · have e1 : nx S (Q S) (Kl x c) W u 0 = cons (kb 0 (S.quo c (t2 u)) (t3 u)) (cons (kb (pN (Q S) (Kl x c) W) 0 0) 0) := by rw [nx, if_pos (lb_Kl' _ _), if_pos q, t2_Kl]
      rw [e1] at k
      rw [q.2, pl_zero] at g1 a1
      by_cases f : Emb c a
      · refine (Q_Kl S _ _ _).mpr ⟨_, k _ (mb_cons.mpr (.inr (mb_cons.mpr (.inl rfl)))), lb_kb _ _ _, ?_⟩
        simp only [kb, t1_node, t2_node, t3_node]
        refine ⟨?_, S.mem_zero _ ha, .inl rfl⟩
        have e2 : ¬ Emb (fp x c) (fp X a) := fun h => e (emb_Kl' f h)
        have px := pd_Q S (cq_ne hx') a1
        by_cases c0 : c = L0
        · rw [pN, t2_Kl, if_pos c0, lP_Kl, px, pl_succ]
          rw [c0, fp_L0] at e2
          exact ih x lx W X hx' hx o a1 g1 fun h => e2 (fp_part h _)
        · have tl : t2 (t1 (Kl x c)) = NxE.Clo.tb c := by rw [Kl, t1_node, fp_ne c0, t2_node]
          have lt : NxE.Clo.tb c < Kl x c := by rw [← tl]; exact (t2_le _).trans_lt (t1_lt (cq_ne ht'))
          have a4 := tail_mem S q.1 hc
          have pt := pd_Q S (cq_ne (cq_tb hc)) a4
          rw [pN, t2_Kl, if_neg c0, lP_Kl, tl, px, pt, pl_succ]
          rw [fp_ne c0] at e2
          exact in_N S hc c0 x (fun Y hY i1 i2 => ih x lx W Y hx' hY o a1 i1 i2) (fun Y hY i1 i2 => ih _ lt W Y (cq_tb hc) hY o a4 i1 i2) hx g1 fun h => e2 (fp_part h _)
      · refine (Q_Kl S _ _ _).mpr ⟨_, k _ (mb_cons.mpr (.inl rfl)), lb_kb _ _ _, ?_⟩
        simp only [kb, t1_node, t2_node, t3_node, pl_zero]
        exact ⟨G1 g1, S.quo_mem c a _ hc ha oL a2 g2 f, g3⟩
    · have e1 : nx S (Q S) (Kl x c) W u 0 = cons (kb (t1 u) (S.quo c (t2 u)) (t3 u)) (cons (kb (t1 u) (t2 u) (dp c + 1)) (cons (kb (pd (Q S x (pl W (t1 u)))) (t2 u) (t3 u)) 0)) := by
        rw [nx, if_pos (lb_Kl' _ _), if_neg q, t2_Kl, lP_Kl]
      rw [e1] at k
      by_cases f : Emb c a
      · by_cases f' : Emb x X
        · have l : dp a < dp c := by
            by_contra l
            exact e (emb_Kl hc ha (not_lt.mp l) f f')
          refine (Q_Kl S _ _ _).mpr ⟨_, k _ (mb_cons.mpr (.inr (mb_cons.mpr (.inl rfl)))), lb_kb _ _ _, ?_⟩
          simp only [kb, t1_node, t2_node, t3_node]
          exact ⟨pl_step S G1 g1, g2, .inr (add_lt_add_left l 1)⟩
        · refine (Q_Kl S _ _ _).mpr ⟨_, k _ (mb_cons.mpr (.inr (mb_cons.mpr (.inr (mb_cons.mpr (.inl rfl)))))), lb_kb _ _ _, ?_⟩
          simp only [kb, t1_node, t2_node, t3_node, pd_Q S (cq_ne hx') a1, pl_succ]
          exact ⟨ih x lx _ X hx' hx (ok_pl S o o1) a1 g1 f', g2, g3⟩
      · refine (Q_Kl S _ _ _).mpr ⟨_, k _ (mb_cons.mpr (.inl rfl)), lb_kb _ _ _, ?_⟩
        simp only [kb, t1_node, t2_node, t3_node]
        exact ⟨pl_step S G1 g1, S.quo_mem c a _ hc ha oL a2 g2 f, g3⟩
end

end LogicUnity.CrossRepo.WeakBase.Cup.Box
