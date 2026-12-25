import LogicUnity.CrossRepo.RoadWeakBaseFinGamHt
import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxDef

/-!
# WEAK BASE, the finite form for M_Γ: the values of the names have at most 2^(4h + 7) symbols

For `finite-tapes-exact`. In every model of RCA₀. `qs u`, `lz s`: the numbers of symbols of an expression and of a sum (`RoadWeakBaseFinTapDesc`).
* `lz_ins`: one more atom in a sum; `ins` may drop atoms, that only helps. `qs_H`, `qs_gE`: φ_q and G.
* **`qs_vl`**: the value of a set of labels L has at most 2^(ml L + 7) symbols.
* **`qs_V`**: if the value of each set of labels L has at most 2^(m L + 7) − 32 symbols, then the value of a name W has at most 2^(4 · hw W + 7) symbols.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap.Hts
open RCA0
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz lz_ne lz_hd lz_tm lz_zero sy_s0 qs_mv si_lz)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.Fnf (fn_pw pw_succ pw_one pw_add)
open LogicUnity.CrossRepo.WeakBase.Wob (at')
open LogicUnity.CrossRepo.WeakBase.Gup.Rk (Ty fn_Ty fn_Vl fn_vp Vl_eq vp_eq Vl_nil vp_nil vl_nil vl_ne)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d k n q s x y z L X W R : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sums and expressions -/

theorem lz_at (d r : 𝔐.N) : lz (cons (at' d) r) = lz r + qs d + 2 := by
  have := lz_tm d 0 r
  exact (show lz (cons (at' d) r) = _ from this).trans (by ring)
theorem lz_ins (d s : 𝔐.N) : lz (Wob.ins (at' d) s) ≤ lz s + qs d + 2 := by
  refine strong1 (R := fun s => lz (Wob.ins (at' d) s) ≤ lz s + qs d + 2) (by rdd [fn_lz.app1, Wob.fn_ins.app2]) (fun s ih => ?_) s
  by_cases s0 : s = 0
  · rw [s0, Wob.ins_nil, lz_at]
  by_cases c : Wob.cT (at' d) (hd s) = .gt
  · rw [Wob.ins_gt s0 c, lz_at]
  · rw [Wob.ins_le s0 c, lz_hd, lz_ne s0]
    exact (add_le_add_right (ih _ (tl_lt s0)) _).trans (le_of_eq (by ring))
theorem lz_I (x s : 𝔐.N) : lz (Cup.I x s) ≤ lz s + qs x + 2 := lz_ins x s
theorem qs_H (q s : 𝔐.N) : qs (Cup.H q s) ≤ lz s + qs q + 7 := by
  unfold Cup.H Cup.F
  rw [qs_mv, sy_s0]
  refine (add_le_add_right (lz_ins 0 s) _).trans (le_of_eq ?_)
  rw [sy_s0]; ring
theorem qs_Nj : qs (Cup.Nj (0 : 𝔐.N)) = 6 := by rw [Cup.Nj, Cup.rs_zero, Cup.F, qs_mv, sy_s0, lz_zero]; ring
theorem qs_gam : qs (Ntg.gam : 𝔐.N) = 10 := by rw [Ntg.gam, qs_mv, qs_mv, sy_s0, lz_zero]; ring
theorem qs_gE (x : 𝔐.N) : qs (gE x) = lz x + 5 := (si_lz x).trans (add_comm _ _)
theorem e2_one (x : 𝔐.N) : E2 (x + 1) = 2 * E2 x := by rw [E2, E2, pw_add, pw_one]; ring

/-! ### Sets of labels -/

/-- One step for a part. -/
theorem vp_step (h : X ≠ 0) : qs (Gup.Rk.vp X) ≤ lz (Gup.Rk.Vl (t1 X)) + lz (Gup.Rk.Vl (t2 X)) + 32 := by
  rw [vp_eq, Gup.Rk.sv, if_neg h]
  split_ifs
  · rw [qs_Nj]; exact le_wit (lz (Gup.Rk.Vl (t1 X)) + lz (Gup.Rk.Vl (t2 X)) + 26) (by ring)
  · refine (qs_H _ _).trans ?_
    rw [sy_s0]
    refine (add_le_add_left (add_le_add_left ((lz_I _ _).trans (add_le_add_left (add_le_add (lz_I _ _) (qs_H _ _)) _)) _) _).trans ?_
    rw [lz_zero, sy_s0]
    refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right (qs_H _ _) _) _) _) _) _) _).trans (le_of_eq ?_)
    rw [sy_s0]; ring
  · refine (qs_H _ _).trans ?_
    rw [qs_Nj]; exact le_wit (lz (Gup.Rk.Vl (t2 X)) + 19) (by ring)
  · refine (qs_H _ _).trans ((add_le_add_left (add_le_add_right (qs_H _ _) _) _).trans ?_)
    rw [sy_s0]; exact le_wit 16 (by ring)
  · rw [qs_gam]; exact le_wit (lz (Gup.Rk.Vl (t1 X)) + lz (Gup.Rk.Vl (t2 X)) + 22) (by ring)
theorem Vl_step (h : X ≠ 0) : lz (Gup.Rk.Vl X) ≤ lz (Gup.Rk.Vl (tl X)) + qs (Gup.Rk.vp (hd X)) + 2 := by
  rw [Vl_eq, Cup.sV, if_neg h]; exact lz_I _ _
theorem two_e2 (h : a ≤ E2 n) (k : b ≤ E2 n) (l : n + 1 ≤ z) : a + b ≤ E2 z :=
  (add_le_add h k).trans ((le_of_eq (by rw [e2_one]; ring)).trans (e2_le l))
/-- **The value of a set of labels, by its height.** -/
theorem lz_Vl (X : 𝔐.N) : qs (Gup.Rk.vp X) + 32 ≤ E2 (hc X + 6) ∧ lz (Gup.Rk.Vl X) + 32 ≤ E2 (hc X + 6) := by
  refine strong1 (R := fun X => qs (Gup.Rk.vp X) + 32 ≤ E2 (hc X + 6) ∧ lz (Gup.Rk.Vl X) + 32 ≤ E2 (hc X + 6)) (by rdd [fn_qs.app1, fn_vp.app1, fn_lz.app1, fn_Vl.app1, fn_hc.app1, fn_pw.app2]) (fun X ih => ?_) X
  by_cases X0 : X = 0
  · have e : E2 (0 + 6 : 𝔐.N) = 64 := by rw [show (0 + 6 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]; rw [E2, Fnf.pw_zero]; ring
    rw [X0, vp_nil, Vl_nil, hc_zero, sy_s0, lz_zero, e]
    exact ⟨le_wit 30 (by ring), le_wit 31 (by ring)⟩
  obtain ⟨n, e⟩ : ∃ n, hc X = n + 1 := ⟨_, hc_ne X0⟩
  have up {Y : 𝔐.N} (l : hc Y + 1 ≤ hc X) : E2 (hc Y + 6) ≤ E2 (n + 6) := e2_le (add_le_add_left (le_of_add_le_add_right (l.trans e.le)) 6)
  have a1 := (ih _ (t1_lt X0)).2.trans (up (hc_t1 X0)); have a2 := (ih _ (t2_lt X0)).2.trans (up (hc_t2 X0))
  have b1 := (ih _ (hd_lt X0)).1.trans (up (hc_hd X0)); have b2 := (ih _ (tl_lt X0)).2.trans (up (hc_tl X0))
  have l : n + 6 + 1 ≤ hc X + 6 := le_of_eq (by rw [e]; ring)
  exact ⟨((add_le_add_left (vp_step X0) 32).trans (le_of_eq (by ring))).trans (two_e2 a1 a2 l), ((add_le_add_left (Vl_step X0) 32).trans (le_wit 30 (by ring))).trans (two_e2 b2 b1 l)⟩
/-- **The value of a set of labels L has at most 2^(ml L + 7) symbols.** -/
theorem qs_vl (L : 𝔐.N) : qs (Gup.Rk.vl L) + 32 ≤ E2 (ml L + 7) := by
  have b := (lz_Vl (Ty L)).2
  have up : E2 (hc (Ty L) + 6) + E2 (hc (Ty L) + 6) ≤ E2 (ml L + 7) := two_e2 le_rfl le_rfl (by unfold ml; exact le_wit (er L) (by ring))
  have o := (le_add_self : (32 : 𝔐.N) ≤ lz (Gup.Rk.Vl (Ty L)) + 32).trans b
  by_cases L0 : L = 0
  · rw [L0, vl_nil, qs_gam]; rw [L0] at up o
    exact ((le_wit 22 (by ring) : (10 + 32 : 𝔐.N) ≤ 32 + 32).trans (add_le_add o o)).trans up
  · rw [vl_ne L0]
    refine (add_le_add_left (qs_H _ _) _).trans (le_trans ?_ ((add_le_add b o).trans up))
    rw [sy_s0]; exact le_wit 23 (by ring)

/-! ### Names -/

section
open Gup.Box
variable [LS 𝔐]
/-- The symbols of the four sums of a name. -/
noncomputable def Sz (W : 𝔐.N) : 𝔐.N := lz (A 0 W) + lz (A 1 W) + lz (A 2 W) + lz (A 3 W)
theorem fn_Sz : Fn fun v : Fin 1 → 𝔐.N => Sz (v 0) := by
  have h (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => lz (A i (v 0)) := fn_lz.app1 (fn_A i)
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)
theorem sz_nil : Sz (0 : 𝔐.N) = 8 := by
  obtain ⟨a, b, c, d⟩ := A_nil (𝔐 := 𝔐)
  rw [Sz, a, b, c, d, lz_at, lz_zero, sy_s0]; ring
theorem sz_ne (h : W ≠ 0) : Sz W ≤ Sz (tl W) + qs (mB V (hd W)) + 2 := by
  have l := fb_lt (hd W)
  have k := lz_ins (𝔐 := 𝔐) (mB V (hd W))
  unfold Sz
  rw [A_ne h (by omega : 0 < 4), A_ne h (by omega : 1 < 4), A_ne h (by omega : 2 < 4), A_ne h (by omega : 3 < 4)]
  rcases (by omega : fb (hd W) = 0 ∨ fb (hd W) = 1 ∨ fb (hd W) = 2 ∨ fb (hd W) = 3) with e | e | e | e <;> rw [e] <;> simp only [if_true, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, if_false, Nat.reduceEqDiff]
  · exact (add_le_add_left (add_le_add_left (add_le_add_left (k _) _) _) _).trans (le_of_eq (by ring))
  · exact (add_le_add_left (add_le_add_left (add_le_add_right (k _) _) _) _).trans (le_of_eq (by ring))
  · exact (add_le_add_left (add_le_add_right (k _) _) _).trans (le_of_eq (by ring))
  · exact (add_le_add_right (k _) _).trans (le_of_eq (by ring))
theorem lz_ad (a s : 𝔐.N) : lz (Wob.ad V a s) ≤ lz s + qs (V (pd a)) + 2 := by
  unfold Wob.ad; split_ifs
  · rw [_root_.add_assoc]; exact le_self_add
  · exact lz_ins _ _
/-- The member of a box, by the values in its places. -/
theorem qs_mB (h : qs (V (pd (t1 b))) + 5 ≤ x) (k : (lb b = 1 → qs (LS.v (t2 b)) + 5 ≤ x) ∧ (lb b ≠ 1 → qs (V (pd (t2 b))) + 5 ≤ x ∧ qs (V (pd (t3 b))) + 5 ≤ x)) : qs (mB V b) + 2 ≤ 3 * x := by
  rw [mB, qs_gE, mS]
  split_ifs with l
  · have a := (lz_ad (t1 b) (Wob.ins (at' (LS.v (t2 b))) 0)).trans (add_le_add_left (add_le_add_left (lz_ins _ _) _) _)
    rw [lz_zero] at a
    refine (add_le_add_left (add_le_add_left a 5) 2).trans (le_trans (le_wit 3 ?_) ((add_le_add (add_le_add h (k.1 l)) (le_trans le_add_self h)).trans (le_of_eq (by ring))))
    ring
  · obtain ⟨k1, k2⟩ := k.2 l
    unfold Wob.mu
    have a := (lz_ad (t1 b) (Wob.ad V (t2 b) (Wob.ad V (t3 b) 0))).trans (add_le_add_left (add_le_add_left ((lz_ad _ _).trans (add_le_add_left (add_le_add_left (lz_ad _ _) _) _)) _) _)
    rw [lz_zero] at a
    refine (add_le_add_left (add_le_add_left a 5) 2).trans (le_trans (le_wit 1 ?_) ((add_le_add (add_le_add h k1) k2).trans (le_of_eq (by ring))))
    ring
variable {m : 𝔐.N → 𝔐.N} (hm : Fn fun v : Fin 1 → 𝔐.N => m (v 0))
include hm
/-- The set of the first free box k is counted in the height. -/
theorem kL_hw (W : 𝔐.N) (h : kL W ≠ 0) : m (pd (kL W)) + 1 ≤ hw hm W := by
  classical
  refine strong1 (R := fun W => kL W ≠ 0 → m (pd (kL W)) + 1 ≤ hw hm W) (.imp (Fn.eqF fn_kL (.const _)).not (Fn.leF ((hm.app1 (by tdd [fn_kL.app1])).add (.const _)) (fn_hw hm))) (fun W ih h => ?_) W h
  by_cases W0 : W = 0
  · rw [W0, kL_nil] at h; exact absurd rfl h
  have e : kL W = if lb (hd W) = 1 ∧ t1 (hd W) = 0 then t2 (hd W) + 1 else kL (tl W) := by rw [kL, kL_ex.choose_spec.2, if_neg W0]; rfl
  rw [e] at h ⊢
  split_ifs at h ⊢ with c
  · rw [pd_succ]; exact hw_lab hm W0 c.1
  · exact (ih _ (tl_lt W0) h).trans (le_self_add.trans (hw_tl hm W0))
theorem qs_qv (v : ∀ L, qs (LS.v L) + 32 ≤ E2 (m L + 7)) (W : 𝔐.N) : qs (qv W) + 20 ≤ E2 (hw hm W + 6) := by
  have o : (32 : 𝔐.N) ≤ E2 (hw hm W + 6) := by
    refine le_trans (le_wit 32 ?_) (e2_le (le_add_self : (6 : 𝔐.N) ≤ hw hm W + 6))
    rw [show (6 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]; rw [E2, Fnf.pw_zero]; ring
  unfold qv
  by_cases k : kL W = 0
  · rw [if_pos k, sy_s0]; exact le_trans (le_wit 10 (by ring)) o
  have a := (v (pd (kL W))).trans (e2_le (by have := add_le_add_left (kL_hw hm W k) 6; exact le_trans (le_of_eq (by ring)) this))
  rw [if_neg k]
  split_ifs
  · rw [qs_gE]
    refine (add_le_add_left (add_le_add_left (lz_ins _ _) _) _).trans (le_trans (le_of_eq ?_) a)
    rw [lz_at, lz_zero, sy_s0]; ring
  · rw [qs_gam]; exact le_trans (le_wit 2 (by ring)) o
  · rw [qs_gE, lz_at, lz_zero]; exact le_trans (le_wit 4 (by ring)) a
theorem qs_V_le (W : 𝔐.N) : qs (V W) ≤ Sz W + qs (qv W) + 11 := by
  rw [V_def, Sz]
  split_ifs
  · rw [qs_mv, qs_gE, qs_gE]; exact le_wit (lz (A 3 W) + qs (qv W)) (by ring)
  · rw [qs_mv, qs_gE, sy_s0]; exact le_wit (lz (A 2 W) + lz (A 3 W) + qs (qv W) + 2) (by ring)
  · rw [qs_mv, sy_s0]; exact le_wit (lz (A 1 W) + lz (A 2 W) + lz (A 3 W) + 6) (by ring)
/-- **The value of a name W has at most 2^(4 · hw W + 7) symbols.** -/
theorem qs_V (v : ∀ L, qs (LS.v L) + 32 ≤ E2 (m L + 7)) (W : 𝔐.N) : qs (V W) + 5 ≤ E2 (4 * hw hm W + 7) := by
  suffices ∀ W : 𝔐.N, Sz W + 16 ≤ E2 (4 * hw hm W + 5) ∧ qs (V W) + 5 ≤ E2 (4 * hw hm W + 7) from (this W).2
  -- from the sums to the value
  have fin (W : 𝔐.N) (s : Sz W + 16 ≤ E2 (4 * hw hm W + 5)) : qs (V W) + 5 ≤ E2 (4 * hw hm W + 7) := by
    have q := (qs_qv hm v W).trans (e2_le (le_wit (3 * hw hm W) (by ring) : hw hm W + 6 ≤ 4 * hw hm W + 6))
    have s := s.trans (e2_le (le_wit 1 (by ring) : 4 * hw hm W + 5 ≤ 4 * hw hm W + 6))
    refine ((add_le_add_left (qs_V_le hm W) 5).trans (le_wit 20 (by ring))).trans (two_e2 s q (le_of_eq (by ring)))
  refine fun W => strong1 (R := fun W => Sz W + 16 ≤ E2 (4 * hw hm W + 5) ∧ qs (V W) + 5 ≤ E2 (4 * hw hm W + 7)) (by rdd [fn_Sz.app1, fn_qs.app1, fn_V.app1, (fn_hw hm).app1, fn_pw.app2]) (fun W ih => ?_) W
  by_cases W0 : W = 0
  · have : Sz W + 16 ≤ E2 (4 * hw hm W + 5) := by
      rw [W0, sz_nil, hw_zero, show (4 * 0 + 5 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]; rw [E2, Fnf.pw_zero]; exact le_wit 8 (by ring)
    exact ⟨this, fin W this⟩
  obtain ⟨n, e⟩ : ∃ n, hw hm W = n + 1 := by classical exact ⟨_, hw_ne hm W0⟩
  have dn {p : 𝔐.N} (l : p + 1 ≤ hw hm W) : p ≤ n := le_of_add_le_add_right (l.trans e.le)
  have up {p : 𝔐.N} (i : p < W) (l : hw hm p + 1 ≤ hw hm W) : qs (V p) + 5 ≤ E2 (4 * n + 7) := (ih p i).2.trans (e2_le (add_le_add_left (mul_le _ _ _ _ le_rfl (dn l)) _))
  have lp {c : 𝔐.N} (l : c ≤ hd W) : pd c < W := (pd_le _).trans_lt (l.trans_lt (hd_lt W0))
  have b := qs_mB (b := hd W) (up (lp (Wob.t1_le _)) (hw_p1 hm W0)) ⟨fun l => ((add_le_add_right (le_wit 27 (by ring) : (5 : 𝔐.N) ≤ 32) _).trans (v _)).trans (e2_le (add_le_add_left ((dn (hw_lab hm W0 l)).trans (le_wit (3 * n) (by ring))) _)),
    fun l => ⟨up (lp (Wob.t2_le _)) (hw_p2 hm W0 l), up (lp (Wob.t3_le _)) (hw_p3 hm W0 l)⟩⟩
  have t := (ih _ (tl_lt W0)).1.trans (e2_le (add_le_add_left (mul_le _ _ _ _ le_rfl (dn (hw_tl hm W0))) 5 : 4 * hw hm (tl W) + 5 ≤ 4 * n + 5))
  have : Sz W + 16 ≤ E2 (4 * hw hm W + 5) := by
    refine ((add_le_add_left (sz_ne W0) 16).trans (le_of_eq (by ring))).trans ((add_le_add t b).trans ?_)
    rw [e, show 4 * n + 7 = 4 * n + 5 + 1 + 1 by ring, show 4 * (n + 1) + 5 = 4 * n + 5 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]
    exact le_wit (3 * E2 (4 * n + 5)) (by ring)
  exact ⟨this, fin W this⟩
end

end LogicUnity.CrossRepo.WeakBase.FinTap.Hts
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.qs_vl
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.qs_V
