import RoadWeakBaseCovUpEndDn

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: Lemma 6 for the terms c and n

After `cover-order/PROOF.md`, section 4, Lemma 6, for the names of `RoadWeakBaseCovUpBoxDef`, of each kind. In every model of RCA₀.
* **`down_c`**: V(W/c) < V(W), and W/c (which is {n} or empty) is good.
* **`down_n`**: V(W/n) < V(W), and W/n (the boxes c and f of W) is good: no sum gets larger, and the member of the box n is lost.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b b' c d l p q r s t u w x y z j L R W W' : 𝔐.N} (S : LS 𝔐)
open RCA0 Ktc Kcn Ksw WoK
open Wob (Mb sig_mb mb_nil mb_ne mb_cons mb_le at' cT_at cT_lt Bd bd_nil bd_ins sig_bd ins_ne ins_nil ins_cmp ins_lt lt_ins sig_exO sig_allO sig_out one_le_ins)
open Cue (mem_lt less)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The member of a box of W is below u, if the sum is. -/
theorem mb_bd {k : ℕ} (k4 : k < 4) (f : fb b = k) (W : 𝔐.N) : Bd (A k W) u → Mb b W → cE (mB V b) u = .lt := by
  refine strong1 (R := fun W => Bd (A k W) u → Mb b W → cE (mB V b) u = .lt) (.imp (sig_bd.ap2 (fn_A k) (.const _)) (.imp (sig_mb.ap2 (.const _) (.var 0)) (sig_out _))) (fun W ih h m => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact (mb_nil m).elim
  rw [A_ne W0 k4] at h
  rcases (mb_ne W0).mp m with e | m
  · rw [if_pos (by rw [← e]; exact f), ← e] at h; exact cT_lt.mp (bd_ins.mp h).1
  · refine ih _ (tl_lt W0) ?_ m
    split_ifs at h
    · exact (bd_ins.mp h).2
    · exact h

/-! ### The quotient by c -/

theorem lb_nc : lb (nc : 𝔐.N) ≠ 1 := by
  rw [nc, lb_node, show (1 : 𝔐.N) = sc 1 from (_root_.zero_add _).symm]; exact sc_inj.not.mpr (by omega)
theorem fb_nc : fb (nc : 𝔐.N) = 0 := by rw [fb, if_neg lb_nc]; simp [Wob.fr, nc, one_ne]
theorem nc_nn : (nc : 𝔐.N) ≠ nn := fun h => by have := congrArg lb h; rw [nc, nn, lb_node, lb_node] at this; exact absurd (sc_inj.mp this) (by omega)
/-- The boxes c and n have the same member. -/
theorem mB_nc : mB V (nc : 𝔐.N) = mB V nn := by rw [mB, mB, mS_ne lb_nc, mS_ne lb_nn]; simp only [nc, nn, t1_node, t2_node, t3_node]
theorem A0_low (W : 𝔐.N) : cC (cons (at' 0) 0) (A 0 W) ≠ .gt ∧ (Mb nc W ∨ Mb nn W → cC (Wob.ins (at' (mB V nn)) (cons (at' 0) 0)) (A 0 W) ≠ .gt) ∧
    (Mb nc W ∧ Mb nn W → cC (Wob.ins (at' (mB V nn)) (cons (at' 0) 0)) (A 0 W) = .lt) := by
  have o (s : 𝔐.N) (r : Ordering) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => cC s (A 0 (v 0)) = r := (ofn_cC.app2 (.const _) (fn_A 0)).sig r
  have m (c : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mb c (v 0) := sig_mb.ap2 (.const _) (.var 0)
  refine strong1 (R := fun W => cC (cons (at' 0) 0) (A 0 W) ≠ .gt ∧ (Mb nc W ∨ Mb nn W → cC (Wob.ins (at' (mB V nn)) (cons (at' 0) 0)) (A 0 W) ≠ .gt) ∧
    (Mb nc W ∧ Mb nn W → cC (Wob.ins (at' (mB V nn)) (cons (at' 0) 0)) (A 0 W) = .lt)) (.and (o _ _).not (.and (.imp (.or (m _) (m _)) (o _ _).not) (.imp (.and (m _) (m _)) (o _ _)))) (fun W ih => ?_) W
  by_cases W0 : W = 0
  · rw [W0, A_nil.1, cC_refl]
    exact ⟨by simp, fun h => (h.elim mb_nil mb_nil).elim, fun h => (mb_nil h.1).elim⟩
  obtain ⟨i1, i2, i3⟩ := ih _ (tl_lt W0)
  have up : cC (A 0 (tl W)) (A 0 W) ≠ .gt := by
    rw [A_ne W0 (by omega)]; split_ifs
    · rw [lt_ins]; simp
    · rw [cC_refl]; simp
  have hit (e : hd W = nc ∨ hd W = nn) : A 0 W = Wob.ins (at' (mB V nn)) (A 0 (tl W)) := by
    rw [A_ne W0 (by omega)]
    rcases e with e | e <;> rw [e]
    · rw [if_pos fb_nc, mB_nc]
    · rw [if_pos fb_nn]
  refine ⟨cC_trans i1 up, fun h => ?_, fun h => ?_⟩
  · by_cases e : hd W = nc ∨ hd W = nn
    · rw [hit e, ins_cmp]; exact i1
    · push Not at e
      exact cC_trans (i2 (h.imp (fun m => ((mb_ne W0).mp m).resolve_left fun q => e.1 q.symm) (fun m => ((mb_ne W0).mp m).resolve_left fun q => e.2 q.symm))) up
  · by_cases e : hd W = nc ∨ hd W = nn
    · have k : Mb nc (tl W) ∨ Mb nn (tl W) := by
        rcases e with e | e
        · exact .inr (((mb_ne W0).mp h.2).resolve_left fun q => nc_nn (e.symm.trans q.symm))
        · exact .inl (((mb_ne W0).mp h.1).resolve_left fun q => nc_nn (q.trans e))
      rw [hit e, ins_cmp]
      exact (cC_T3 _ (Wob.ins (at' (mB V nn)) (cons (at' 0) 0)) _).2.1 (lt_ins _ _) (i2 k)
    · push Not at e
      exact (cC_T3 _ (A 0 (tl W)) _).2.1 (i3 ⟨((mb_ne W0).mp h.1).resolve_left fun q => e.1 q.symm, ((mb_ne W0).mp h.2).resolve_left fun q => e.2 q.symm⟩) up
theorem hb_nn : Hb S (nn : 𝔐.N) := by
  have : Pn S (1 : 𝔐.N) := fun _ => by rw [pd_one]; exact nm_nil S
  exact ⟨by simpa [nn] using this, fun _ => by simpa [nn] using this, fun _ => by simpa [nn] using this, fun h => absurd h lb_nn⟩
theorem A_nn {i : ℕ} (l : i < 4) (i0 : i ≠ 0) : A i (cons (nn : 𝔐.N) 0) = 0 := by
  obtain ⟨-, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
  rw [A_cons l, if_neg (by rw [fb_nn]; omega)]
  have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl <;> assumption
/-- The name {n} is good. -/
theorem nm_nn : Nm S (cons (nn : 𝔐.N) 0) := ⟨(he_cons S).mpr ⟨hb_nn S, he_nil S⟩, fun h => absurd (A_nn (by omega) (by omega)) h⟩
/-- **Lemma 6 for the term c.** -/
theorem down_c (m : Mb nc W) : cE (V (qC W)) (V W) = .lt ∧ Nm S (qC W) := by
  classical
  obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
  have p := (V_parts W).2.2
  have z {s : 𝔐.N} (h : s ≠ 0) : cC 0 s = .lt := cC_zero h
  -- both cases at once
  have key (Z : 𝔐.N) (z1 : A 1 Z = 0) (z2 : A 2 Z = 0) (z3 : A 3 Z = 0) (hi : 0 < hd (V W) → cE (V Z) (V W) = .lt) (bd : Bd (A 0 Z) (V W)) (lt : cC (A 0 Z) (A 0 W) = .lt) : cE (V Z) (V W) = .lt := by
    by_cases b3 : A 3 W = 0
    · have e : V W = Cue.V0 (A 2 W) (A 1 W) (A 0 W) := VF0 b3
      rw [show V Z = Cue.V0 (A 2 Z) (A 1 Z) (A 0 Z) from VF0 z3, z1, z2]
      rw [e] at bd ⊢
      by_cases b2 : A 2 W = 0
      · by_cases b1 : A 1 W = 0
        · exact Cue.V0_lt (.inr ⟨by rw [b2, cC_refl], .inr ⟨by rw [b1, cC_refl], lt⟩⟩)
        · exact Cue.V0_lt (.inr ⟨by rw [b2, cC_refl], .inl ⟨z b1, bd⟩⟩)
      · exact Cue.V0_lt (.inl ⟨z b2, bd_nil _, bd⟩)
    · exact hi (V_pos b3)
  obtain ⟨-, i2, i3⟩ := A0_low W
  have s0 : Bd (cons (at' 0) 0) (V W) := by rw [← ins_nil]; exact bd_ins.mpr ⟨cT_lt.mpr (cE_seed (V_ne W)), bd_nil _⟩
  unfold qC; split_ifs with h
  · refine ⟨key _ (A_nn (by omega) (by omega)) (A_nn (by omega) (by omega)) (A_nn (by omega) (by omega)) (fun h => Vn_low h (V_ne W)) ?_ ?_, nm_nn S⟩
    · rw [A_cons (by omega), if_pos fb_nn, a0]; exact bd_ins.mpr ⟨cT_lt.mpr (mb_bd (by omega) fb_nn W p h), s0⟩
    · rw [A_cons (by omega), if_pos fb_nn, a0]; exact i3 ⟨m, h⟩
  · refine ⟨key _ a1 a2 a3 (fun h => V0_low h (V_ne W)) (by rwa [a0]) ?_, nm_nil S⟩
    rw [a0]; exact (cC_T3 _ (Wob.ins (at' (mB V nn)) (cons (at' 0) 0)) _).2.1 (lt_ins _ _) (i2 (.inl m))

/-! ### The quotient by n -/

theorem qN_ne (h : R ≠ 0) : (hd R = nc ∨ lb (hd R) = 1 + 1 → qN R = cons (hd R) (qN (tl R))) ∧ (¬ (hd R = nc ∨ lb (hd R) = 1 + 1) → qN R = qN (tl R)) := by
  classical
  have e : qN R = _ := qN_ex.choose_spec.2 R
  rw [if_neg h] at e
  exact ⟨fun k => by rw [e, if_pos k]; rfl, fun k => by rw [e, if_neg k]; rfl⟩
theorem ins_one {d s e : 𝔐.N} (h : Wob.ins d s = cons e 0) : s = 0 := by
  by_contra s0
  by_cases c : Wob.cT d (hd s) = .gt
  · rw [Wob.ins_gt s0 c] at h; exact s0 (by have := congrArg tl h; rwa [tl_cons, tl_cons] at this)
  · rw [Wob.ins_le s0 c] at h; exact ins_ne _ _ (by have := congrArg tl h; rwa [tl_cons, tl_cons] at this)
/-- No sum gets larger, and the atoms stay below u. -/
theorem qN_sum {k : ℕ} (k4 : k < 4) (u R : 𝔐.N) : cC (A k (qN R)) (A k R) ≠ .gt ∧ (Bd (A k R) u → Bd (A k (qN R)) u) ∧ (A k R = 0 → A k (qN R) = 0) ∧ (A k R = cons (at' (gE 0)) 0 → A k (qN R) = 0 ∨ A k (qN R) = cons (at' (gE 0)) 0) := by
  have q : Fn fun v : Fin 1 → 𝔐.N => A k (qN (v 0)) := (fn_A k).app1 fn_qN
  refine strong1 (R := fun R => cC (A k (qN R)) (A k R) ≠ .gt ∧ (Bd (A k R) u → Bd (A k (qN R)) u) ∧ (A k R = 0 → A k (qN R) = 0) ∧ (A k R = cons (at' (gE 0)) 0 → A k (qN R) = 0 ∨ A k (qN R) = cons (at' (gE 0)) 0))
    (.and ((ofn_cC.app2 q (fn_A k)).sig .gt).not (.and (.imp (sig_bd.ap2 (fn_A k) (.const _)) (sig_bd.ap2 q (.const _))) (.and (.imp (Fn.eqF (fn_A k) (.const _)) (Fn.eqF q (.const _))) (.imp (Fn.eqF (fn_A k) (.const _)) (.or (Fn.eqF q (.const _)) (Fn.eqF q (.const _))))))) (fun R ih => ?_) R
  by_cases R0 : R = 0
  · rw [R0, qN_nil, cC_refl]; exact ⟨by simp, id, id, .inr⟩
  obtain ⟨i1, i2, i3, i4⟩ := ih _ (tl_lt R0)
  by_cases g : hd R = nc ∨ lb (hd R) = 1 + 1
  · rw [(qN_ne R0).1 g, A_cons k4, A_ne R0 k4]; split_ifs with f
    · refine ⟨by rwa [ins_cmp], fun h => bd_ins.mpr ⟨(bd_ins.mp h).1, i2 (bd_ins.mp h).2⟩, fun h => absurd h (ins_ne _ _), fun h => .inr ?_⟩
      rw [i3 (ins_one h)]; rwa [ins_one h] at h
    · exact ⟨i1, i2, i3, i4⟩
  · rw [(qN_ne R0).2 g, A_ne R0 k4]; split_ifs with f
    · exact ⟨cC_trans i1 (by rw [lt_ins]; simp), fun h => i2 (bd_ins.mp h).2, fun h => absurd h (ins_ne _ _), fun h => .inl (i3 (ins_one h))⟩
    · exact ⟨i1, i2, i3, i4⟩
theorem qN_lost (R : 𝔐.N) : (Mb nn R → cC (A 0 (qN R)) (A 0 R) = .lt) ∧ (He S R → He S (qN R)) := by
  have q : Fn fun v : Fin 1 → 𝔐.N => A 0 (qN (v 0)) := (fn_A 0).app1 fn_qN
  refine strong1 (R := fun R => (Mb nn R → cC (A 0 (qN R)) (A 0 R) = .lt) ∧ (He S R → He S (qN R))) (.and (.imp (sig_mb.ap2 (.const _) (.var 0)) ((ofn_cC.app2 q (fn_A 0)).sig .lt)) (.imp (sig_he S) ((sig_he S).ap1 fn_qN))) (fun R ih => ?_) R
  by_cases R0 : R = 0
  · rw [R0, qN_nil]; exact ⟨fun h => (mb_nil h).elim, id⟩
  obtain ⟨i1, i2⟩ := ih _ (tl_lt R0)
  have nl : lb (nn : 𝔐.N) ≠ 1 + 1 := by
    rw [nn, lb_node, show (1 + 1 : 𝔐.N) = sc 2 by simp only [sc]; rw [_root_.zero_add]]; exact sc_inj.not.mpr (by omega)
  by_cases g : hd R = nc ∨ lb (hd R) = 1 + 1
  · rw [(qN_ne R0).1 g]
    refine ⟨fun m => ?_, fun h => (he_cons S).mpr ⟨((he_ne S R0).mp h).1, i2 ((he_ne S R0).mp h).2⟩⟩
    have := i1 (((mb_ne R0).mp m).resolve_left fun e => by rw [← e] at g; exact g.elim (fun e => nc_nn e.symm) nl)
    rw [A_cons (by omega), A_ne R0 (by omega)]; split_ifs
    · rwa [ins_cmp]
    · exact this
  · rw [(qN_ne R0).2 g]
    refine ⟨fun m => ?_, fun h => i2 ((he_ne S R0).mp h).2⟩
    rw [A_ne R0 (by omega)]
    rcases (mb_ne R0).mp m with e | m
    · rw [← e, if_pos fb_nn]; exact (cC_T3 _ (A 0 (tl R)) _).2.2.1 (qN_sum (by omega) 0 (tl R)).1 (lt_ins _ _)
    · split_ifs
      · exact (cC_T3 _ (A 0 (tl R)) _).2.1 (i1 m) (by rw [lt_ins]; simp)
      · exact i1 m
/-- If no box of W with k free places is kept, then A_k is empty. -/
theorem qN_none {k : ℕ} (k0 : k ≠ 0) (k4 : k < 4) (h : ∀ b, Mb b W → fb b = k → ¬ (b = nc ∨ lb b = 1 + 1)) : A k (qN W) = 0 := by
  have q : Fn fun v : Fin 1 → 𝔐.N => A k (qN (v 0)) := (fn_A k).app1 fn_qN
  revert h
  refine fun h => strong1 (R := fun R => (∀ b, b < R + 1 → Mb b R → fb b = k → ¬ (b = nc ∨ lb b = 1 + 1)) → A k (qN R) = 0)
    (.imp (Fn.allF (.add (.var 0) (.const _)) (R := fun v b => Mb b (v 0) → fb b = k → ¬ (b = nc ∨ lb b = 1 + 1)) (.imp (sig_mb.ap2 (.var 0) (.var 1)) (.imp (sig_fb' (.var 0)) (by tdd)))) (Fn.eqF q (.const _)))
    (fun R ih g => ?_) W fun b _ => h b
  by_cases R0 : R = 0
  · obtain ⟨-, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> rw [R0, qN_nil] <;> assumption
  have i := ih _ (tl_lt R0) fun b _ m => g b ((lt_succ_le _ _).mpr ((mb_le m).trans (tl_le R))) ((mb_ne R0).mpr (.inr m))
  by_cases c : hd R = nc ∨ lb (hd R) = 1 + 1
  · rw [(qN_ne R0).1 c, A_cons k4, if_neg fun f => g _ ((lt_succ_le _ _).mpr (hd_le R)) ((mb_ne R0).mpr (.inl rfl)) f c]; exact i
  · rw [(qN_ne R0).2 c]; exact i
/-- **Lemma 6 for the term n.** -/
theorem down_n (n : Nm S W) (m : Mb nn W) : cE (V (qN W)) (V W) = .lt ∧ Nm S (qN W) := by
  have s (k : ℕ) (k4 : k < 4) := qN_sum k4 (V W) W
  have b (k : ℕ) (k3 : k < 3) : Bd (A k (qN W)) (V W) := (s k (by omega)).2.1 (bd_A S n k3)
  have lt := (qN_lost S W).1 m
  have he := (qN_lost S W).2 n.1
  have or {x : Ordering} (h : x ≠ .gt) : x = .lt ∨ x = .eq := by cases x <;> simp at h ⊢
  by_cases a3 : A 3 W = 0
  · have a3' := (s 3 (by omega)).2.2.1 a3
    refine ⟨?_, he, fun h => absurd a3' h⟩
    have e : V W = Cue.V0 (A 2 W) (A 1 W) (A 0 W) := VF0 a3
    rw [show V (qN W) = Cue.V0 (A 2 (qN W)) (A 1 (qN W)) (A 0 (qN W)) from VF0 a3']
    rw [e] at b ⊢
    refine Cue.V0_lt ?_
    rcases or (s 2 (by omega)).1 with h | h
    · exact .inl ⟨h, b 1 (by omega), b 0 (by omega)⟩
    rcases or (s 1 (by omega)).1 with k | k
    · exact .inr ⟨h, .inl ⟨k, b 0 (by omega)⟩⟩
    · exact .inr ⟨h, .inr ⟨k, lt⟩⟩
  have pos := V_pos a3
  by_cases a3' : A 3 (qN W) = 0
  · refine ⟨?_, he, fun h => absurd a3' h⟩
    rw [VF0 a3']
    exact less (V_ne W) pos (bd_V.mpr (b 2 (by omega))) (bd_V.mpr (b 1 (by omega))) (b 0 (by omega))
  have a2' : A 2 (qN W) = 0 := by
    by_cases a2 : A 2 W = 0
    · exact (s 2 (by omega)).2.2.1 a2
    obtain ⟨⟨-, -, -, mh, -⟩, h2, -⟩ := (n.2 a3).2 a2
    refine qN_none (by omega) (by omega) fun x mx f => ?_
    rw [(cnt_one (P := fun b : 𝔐.N => fb b = 2) fn_nh nh_ne (a := x) (b := bh) f fb_bh W).2 h2 mx mh]
    rintro (e | e)
    · have := congrArg fb e; rw [fb_bh, fb_nc] at this; omega
    · rw [bh, lb_node] at e; exact succ_ne_zero _ e.symm
  refine ⟨?_, he, fun h => ⟨((s 3 (by omega)).2.2.2 (n.2 a3).1).resolve_left h, fun h => absurd a2' h⟩⟩
  have e' : V (qN W) = Cue.V1 (A 1 (qN W)) (A 0 (qN W)) := VF1 a3' a2'
  by_cases a2 : A 2 W = 0
  · have e : V W = Cue.V1 (A 1 W) (A 0 W) := VF1 a3 a2
    rw [e']
    rw [e] at b ⊢
    refine Cue.V1_lt ?_
    rcases or (s 1 (by omega)).1 with k | k
    · exact .inl ⟨k, b 0 (by omega)⟩
    · exact .inr ⟨k, lt⟩
  · rw [VF1 a3' a2']
    exact less (V_ne W) (by rw [VF2 a3 a2, hd_mv]; exact lt_succ_self _) (cE_seed (V_ne W)) (bd_V.mpr (b 1 (by omega))) (b 0 (by omega))

end LogicUnity.CrossRepo.WeakBase.Cup.Box
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.Box.down_c
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.Box.down_n
