import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxDef
import LogicUnity.CrossRepo.RoadWeakBaseCovUpTmRead

/-!
# WEAK BASE, the well-order for the covering, upper side: the terms as trees, and Lemma 1

After `cover-order/PROOF.md`, section 2. In every model of RCA₀. The relation ⊑ is the embedding of the trees.
* `Cs s`: s is n or a term behind a canonical tape (`Cp`). `Cq t`: the same terms, with n allowed at each place, so that the tails belong to them.
* `emb_tb`: the tails are ordered by the depth. **`emb_Kl`**, `emb_Kl'`: Lemma 1 for k. `cc_emb`: c is embedded in each term of `Cp`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d p q r s t u w x y z j L R W X : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le)
open NxE.Clo (Kl fn_Kl lP fn_lP L0 lab_rec L0_lab lt_Kl lP_Kl t2_Kl tb_Kl fp fp_L0 fp_ne lb_cases sig_lb lb_L0 lb_Kl)
open NxE.Clo.Cut (Cp sig_cp cp_cases)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Two classes of terms -/

theorem emb_a0 : Emb (atom 0) (atom 0 : 𝔐.N) := emb_atom.mpr rfl
/-- **n, or a term behind a canonical tape.** -/
def Cs (s : 𝔐.N) : Prop := s = atom 0 ∨ Cp s
theorem sig_cs : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cs (v 0) := by unfold Cs; tdd [sig_cp.ap1]
theorem cs_cases (h : Cs s) : s = atom 0 ∨ s = cc ∨ (∃ j x y z, s = node j x y z ∧ j ≠ 1 ∧ (j = 1 + 1 ∨ Emb (atom 0) s) ∧ (j = 1 + 1 + 1 → x = atom 0 ∧ y = atom 0) ∧ (j = 0 → z = atom 0) ∧ Cs x ∧ Cs y ∧ Cs z) ∨
    ∃ x b, s = Kl x b ∧ NxE.Clo.Lb b ∧ Cs x := by
  have n01 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  have n21 : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have n31 : (1 + 1 + 1 : 𝔐.N) ≠ 1 := fun h => succ_ne_zero _ (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have n23 : (1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 := fun h => n21 (succ_inj _ _ h).symm
  rcases h with h | h
  · exact .inl h
  rcases cp_cases h with h | ⟨x, h, k⟩ | ⟨x, y, z, h, k1, k2, k3⟩ | ⟨x, y, h, k1, k2⟩ | ⟨x, b, h, k1, k2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨_, _, _, _, h, n31, .inr (by rw [h]; exact emb_in (.inl emb_a0)), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (succ_ne_zero _), .inl rfl, .inl rfl, .inr k⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, _, h, n21, .inl rfl, fun h => absurd h n23, fun h => absurd h (succ_ne_zero _), .inr k1, .inr k2, k3⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, _, h, n01, .inr (by rw [h]; exact emb_in (.inr (.inr emb_a0))), fun h => absurd h.symm (succ_ne_zero _), fun _ => rfl, .inr k1, .inr k2, .inl rfl⟩))
  · exact .inr (.inr (.inr ⟨_, _, h, k1, .inr k2⟩))

open Classical in
theorem cq_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = atom 0 ∨ t = cc ∨ (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ F (t3 t) = 1) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1 ∧ F (t3 t) = 1) ∨
    (t = node 0 (t1 t) (t2 t) (atom 0) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1) ∨ (t = Kl (lP t) (t2 t) ∧ NxE.Clo.Lb (t2 t) ∧ F (lP t) = 1) then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = atom 0 ∨ t = cc ∨ (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ ent s (t3 t) = 1) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 ∧ ent s (t3 t) = 1) ∨
    (t = node 0 (t1 t) (t2 t) (atom 0) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1) ∨ (t = Kl (lP t) (t2 t) ∧ NxE.Clo.Lb (t2 t) ∧ ent s (lP t) = 1) then 1 else 0) (by unfold cc; tdd [fn_Kl.app2, fn_lP.app1, sig_lb.ap1, NxE.Clo.fn_tb.app1, NxE.Clo.fn_fp.app2])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases t0 : t = 0
  · have h0 (j x y z : 𝔐.N) : t ≠ node j x y z := fun h => node_ne j x y z (h.symm.trans t0)
    have hk : t ≠ Kl (lP t) (t2 t) := h0 _ _ _ _
    simp only [h0, hk, false_and, or_false]
  · rw [val _ (t1_lt t0), val _ (t2_lt t0), val _ (t3_lt t0), val _ (lP_lt t0)]
/-- **A term, with n allowed at each place.** -/
def Cq (t : 𝔐.N) : Prop := cq_ex.choose t = 1
theorem sig_cq : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cq (v 0) := by unfold Cq; rdd [(cq_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem cq_def : Cq t ↔ t = atom 0 ∨ t = cc ∨ (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ Cq (t3 t)) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ Cq (t1 t) ∧ Cq (t2 t) ∧ Cq (t3 t)) ∨
    (t = node 0 (t1 t) (t2 t) (atom 0) ∧ Cq (t1 t) ∧ Cq (t2 t)) ∨ (t = Kl (lP t) (t2 t) ∧ NxE.Clo.Lb (t2 t) ∧ Cq (lP t)) := by
  conv_lhs => rw [Cq, cq_ex.choose_spec.2]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne.symm h
theorem cq_a0 : Cq (atom 0 : 𝔐.N) := cq_def.mpr (.inl rfl)
theorem cq_h (h : Cq x) (k : Cq y) : Cq (node 0 x y (atom 0)) := cq_def.mpr (.inr (.inr (.inr (.inr (.inl (by rw [t1_node, t2_node]; exact ⟨rfl, h, k⟩))))))
theorem cq_cs (h : Cs t) : Cq t := by
  refine strong1 (R := fun t => Cs t → Cq t) (by rdd [sig_cs.ap1, sig_cq.ap1]) (fun t ih h => ?_) t h
  rcases h with rfl | h
  · exact cq_a0
  rcases cp_cases h with h | ⟨x, rfl, k⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩ | ⟨x, y, rfl, k1, k2⟩ | ⟨x, b, rfl, k1, k2⟩
  · exact cq_def.mpr (.inr (.inl h))
  · exact cq_def.mpr (.inr (.inr (.inl (by rw [t3_node]; exact ⟨rfl, ih _ (lt_node _ _ _ _).2.2 (.inr k)⟩))))
  · exact cq_def.mpr (.inr (.inr (.inr (.inl (by rw [t1_node, t2_node, t3_node]; exact ⟨rfl, ih _ (lt_node _ _ _ _).1 (.inr k1), ih _ (lt_node _ _ _ _).2.1 (.inr k2), ih _ (lt_node _ _ _ _).2.2 k3⟩)))))
  · exact cq_h (ih _ (lt_node _ _ _ _).1 (.inr k1)) (ih _ (lt_node _ _ _ _).2.1 (.inr k2))
  · exact cq_def.mpr (.inr (.inr (.inr (.inr (.inr (by rw [lP_Kl, t2_Kl]; exact ⟨rfl, k1, ih _ (lt_Kl _ _).1 (.inr k2)⟩))))))
theorem cq_cases (h : Cq t) : t = atom 0 ∨ t = cc ∨ (∃ j x y z, t = node j x y z ∧ j ≠ 1 ∧ (j = 0 ∨ j = 1 + 1 ∨ j = 1 + 1 + 1) ∧ (j = 1 + 1 + 1 → x = atom 0 ∧ y = atom 0) ∧ (j = 0 → z = atom 0) ∧ Cq x ∧ Cq y ∧ Cq z) ∨
    ∃ x b, t = Kl x b ∧ NxE.Clo.Lb b ∧ Cq x := by
  have n01 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  have n21 : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have n31 : (1 + 1 + 1 : 𝔐.N) ≠ 1 := fun h => succ_ne_zero _ (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have n23 : (1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 := fun h => n21 (succ_inj _ _ h).symm
  rcases cq_def.mp h with h | h | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k1, k2⟩ | ⟨h, k⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨_, _, _, _, h, n31, .inr (.inr rfl), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (succ_ne_zero _), cq_a0, cq_a0, k⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, _, h, n21, .inr (.inl rfl), fun h => absurd h n23, fun h => absurd h (succ_ne_zero _), k⟩))
  · exact .inr (.inr (.inl ⟨_, _, _, _, h, n01, .inl rfl, fun h => absurd h.symm (succ_ne_zero _), fun _ => rfl, k1, k2, cq_a0⟩))
  · exact .inr (.inr (.inr ⟨_, _, h, k⟩))
theorem cq_ne (h : Cq t) : t ≠ 0 := by rcases cq_cases h with rfl | rfl | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> exact cons_ne _ _

/-! ### Lemma 1 for k -/

theorem dp_zero (h : NxE.Clo.Lb b) : dp b = 0 ↔ b = L0 := by
  rcases lb_cases h with rfl | ⟨P, b, rfl, -, -⟩
  · exact iff_of_true dp_L0 rfl
  · exact iff_of_false (by rw [dp_Kl]; exact succ_ne_zero _) NxE.Clo.Kl_ne
theorem tb_L0 : NxE.Clo.tb (L0 : 𝔐.N) = atom 0 := by
  rw [NxE.Clo.tb, NxE.Clo.tb_ex.choose_spec.2, if_neg fun h => node_ne_atom _ _ _ _ _ h.symm]
theorem a0_tb (h : NxE.Clo.Lb b) : Emb (atom 0) (NxE.Clo.tb b) := by
  rcases lb_cases h with rfl | ⟨P, b, rfl, -, -⟩
  · rw [tb_L0]; exact emb_a0
  · rw [tb_Kl]; split_ifs
    · exact emb_a0
    · exact emb_in (.inl emb_a0)
theorem cq_tb (h : NxE.Clo.Lb b) : Cq (NxE.Clo.tb b) := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → Cq (NxE.Clo.tb b)) (by rdd [sig_lb.ap1, sig_cq.ap1, NxE.Clo.fn_tb.app1]) (fun b ih h => ?_) b h
  rcases lb_cases h with rfl | ⟨P, b, rfl, -, h⟩
  · rw [tb_L0]; exact cq_a0
  · rw [tb_Kl]; split_ifs
    · exact cq_a0
    · exact cq_h cq_a0 (ih _ (lt_Kl _ _).2 h)
/-- **The tails are ordered by the depth.** -/
theorem emb_tb (h : NxE.Clo.Lb b) (k : NxE.Clo.Lb a) (l : dp b ≤ dp a) : Emb (NxE.Clo.tb b) (NxE.Clo.tb a) := by
  refine strong2 (R := fun b a => NxE.Clo.Lb b → NxE.Clo.Lb a → dp b ≤ dp a → Emb (NxE.Clo.tb b) (NxE.Clo.tb a)) (by rdd [sig_lb.ap1, sig_emb.ap2, NxE.Clo.fn_tb.app1, fn_dp.app1]) (fun b ih a h k l => ?_) b a h k l
  rcases lb_cases h with rfl | ⟨P, b, rfl, -, h⟩
  · rw [tb_L0]; exact a0_tb k
  by_cases b0 : b = L0
  · rw [tb_Kl, if_pos b0]; exact a0_tb k
  rcases lb_cases k with rfl | ⟨P', a, rfl, -, k'⟩
  · rw [dp_L0, dp_Kl] at l; exact absurd (le_antisymm l _root_.zero_le) (succ_ne_zero _)
  rw [dp_Kl, dp_Kl] at l
  have l' := le_of_add_le_add_right l
  have a0 : a ≠ L0 := fun e => b0 ((dp_zero h).mp (le_antisymm (l'.trans_eq ((dp_zero k').mpr e)) _root_.zero_le))
  rw [tb_Kl, tb_Kl, if_neg b0, if_neg a0]
  exact emb_nn.mpr (.inr ⟨rfl, emb_a0, ih _ (lt_Kl _ _).2 _ h k' l', emb_a0⟩)
theorem emb_fp (h : NxE.Clo.Lb b) (k : NxE.Clo.Lb a) (l : dp b ≤ dp a) (e : Emb x X) : Emb (fp x b) (fp X a) := by
  by_cases b0 : b = L0
  · rw [b0, fp_L0]; by_cases a0 : a = L0
    · rwa [a0, fp_L0]
    · rw [fp_ne a0]; exact emb_in (.inl e)
  · have a0 : a ≠ L0 := fun e => b0 ((dp_zero h).mp (le_antisymm (l.trans_eq ((dp_zero k).mpr e)) _root_.zero_le))
    rw [fp_ne b0, fp_ne a0]; exact emb_nn.mpr (.inr ⟨rfl, e, emb_tb h k l, emb_a0⟩)
theorem emb_Kl' (e : Emb b a) (k : Emb (fp x b) (fp X a)) : Emb (Kl x b) (Kl X a) := emb_nn.mpr (.inr ⟨rfl, k, e, emb_a0⟩)
/-- **Lemma 1 for k**, the first case. -/
theorem emb_Kl (h : NxE.Clo.Lb b) (k : NxE.Clo.Lb a) (l : dp b ≤ dp a) (e : Emb b a) (e' : Emb x X) : Emb (Kl x b) (Kl X a) := emb_Kl' e (emb_fp h k l e')
/-- A term embedded in X is embedded in k_a X. -/
theorem fp_part (e : Emb s X) (a : 𝔐.N) : Emb s (fp X a) := by
  by_cases a0 : a = L0
  · rwa [a0, fp_L0]
  · rw [fp_ne a0]; exact emb_in (.inl e)
theorem Kl_part (e : Emb s X) (a : 𝔐.N) : Emb s (Kl X a) := emb_in (.inl (fp_part e a))
theorem cc_emb (h : Cp s) : Emb cc s := by
  refine strong1 (R := fun s => Cp s → Emb cc s) (by unfold cc; tdd [sig_cp.ap1, sig_emb.ap2]) (fun s ih h => ?_) s h
  rcases cp_cases h with rfl | ⟨x, rfl, k⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩ | ⟨x, y, rfl, k1, k2⟩ | ⟨x, b, rfl, k1, k2⟩
  · exact emb_atom.mpr rfl
  · exact emb_in (.inr (.inr (ih _ (lt_node _ _ _ _).2.2 k)))
  · exact emb_in (.inl (ih _ (lt_node _ _ _ _).1 k1))
  · exact emb_in (.inl (ih _ (lt_node _ _ _ _).1 k1))
  · exact Kl_part (ih _ (lt_Kl _ _).1 k2) _

end LogicUnity.CrossRepo.WeakBase.Cup.Box
