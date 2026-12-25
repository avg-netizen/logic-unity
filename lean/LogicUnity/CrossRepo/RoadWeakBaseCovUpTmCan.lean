import LogicUnity.CrossRepo.RoadWeakBaseCovUpTmRead
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSrc

/-!
# WEAK BASE, the well-order for the covering, upper side: the terms behind canonical tapes, part 2: the canonical sources

After `cover-order/PROOF.md`, section 2. In every model of RCA₀.
* `rd_digs`: the script of a sorted sum is that of its first term, then that of the others.
* `cp_sum`: over a list of trees in `Cp`, the tree of a sorted sum that is not empty is in `Cp`. The sum is nested to the left.
* **`cp_can`**: the tree of the canonical source of a legal source is in `Cp`.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b e f r s t u v w n m p q c d i j k P T X : 𝔐.N}
open RCA0 Ktc Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sums -/

/-- **The script of a sorted sum.** -/
theorem rd_digs (h : s ≠ 0) (g : Go s) (l : i + leng s ≤ d) (n : 𝔐.N) : ∃ m, rd (d + n) (wsh d n (digs d i s)) = sap (rdg (d + n) i (lE (xp s))) (rd (d + m) (wsh d m (digs d (i + 1) (tl s)))) := by
  obtain ⟨-, k, -, g'⟩ := (go_iff.mp g).resolve_left h
  have l' : i + 1 + leng (tl s) ≤ d := by rw [leng_ne h] at l; rw [show i + 1 + leng (tl s) = i + (leng (tl s) + 1) by ac_rfl]; exact l
  have li : i < d := ((lt_succ_self i).trans_le le_self_add).trans_le l'
  obtain ⟨z1, z2⟩ := digs_wl g' l'
  obtain ⟨w1, -⟩ := dig_spec (d := d) (k := i) k li
  have pw := ww_lE (xp s)
  have e1 : wsh d n (dig d i (xp s)) = dig (d + n) i (xp s) := by
    rw [dig, wsh_cons, dig, wsh_wtg (by rw [← pw.2]; exact (pu_ww pw.1).1)]; rw [if_pos li]
  have e2 : leng (dig (d + n) i (xp s)) = leng (dig d i (xp s)) := by rw [← e1, (wsh_spec d n w1).2.1]
  have e3 : rd (d + n) (dig (d + n) i (xp s)) = rdg (d + n) i (lE (xp s)) := by rw [dig, rd_cons, rdg, pw.2]
  refine ⟨n + leng (dig d i (xp s)), ?_⟩
  rw [digs_ne h, wjoin, wsh_app w1, wsh_wsh z1, e1, rd_app (by rw [dig]; exact cons_ne _ _), e3, e2, _root_.add_assoc]
  intro q o
  rw [e2, _root_.add_assoc] at o
  exact (oc_wsh z1 z2 _ o).trans_le le_self_add
theorem cp_sap (d T : 𝔐.N) (g : Go s) (l : i + leng s ≤ d) (h : ∀ k, k < leng s → i + k < leng T ∧ Cp (nth T (i + k))) (hx : Ws x) (c : Cp (sA T x)) (n : 𝔐.N) :
    Cp (sA T (sap x (rd (d + n) (wsh d n (digs d i s))))) := by
  refine strong4 (R := fun s i x n => Go s → i + leng s ≤ d → (∀ k, k < leng s → i + k < leng T ∧ Cp (nth T (i + k))) → Ws x → Cp (sA T x) → Cp (sA T (sap x (rd (d + n) (wsh d n (digs d i s))))))
    ?_ (fun s ih i x n g l h hx c => ?_) s i x n g l h hx c
  · have a : Fn fun v : Fin 4 → 𝔐.N => sA T (sap (v 2) (rd (d + v 3) (wsh d (v 3) (digs d (v 1) (v 0))))) := by
      have b : Fn fun v : Fin 4 → 𝔐.N => digs d (v 1) (v 0) := fn_digs.app3 (.const _) (.var 1) (.var 0)
      have b' : Fn fun v : Fin 4 → 𝔐.N => wsh d (v 3) (digs d (v 1) (v 0)) := fn_wsh.app3 (.const _) (.var 3) b
      exact fn_sA.app2 (.const _) (fn_sap.app2 (.var 2) (fn_rd.app2 (by rdd) b'))
    have b : Fn fun v : Fin 4 → 𝔐.N => sA T (v 2) := fn_sA.app2 (.const _) (.var 2)
    rdd [sig_go.ap1, sig_ws.ap1, sig_cp.ap1, fn_leng.app1, fn_nth.app2, a, b]
  by_cases s0 : s = 0
  · rw [s0, digs_nil, wsh_nil, rd_nil, sap_nil]; exact c
  obtain ⟨m, e⟩ := rd_digs s0 g l n
  obtain ⟨-, k, -, g'⟩ := (go_iff.mp g).resolve_left s0
  rw [leng_ne s0] at l h
  have l' : i + 1 + leng (tl s) ≤ d := by rw [show i + 1 + leng (tl s) = i + (leng (tl s) + 1) by ac_rfl]; exact l
  have li : i < d + n := ((lt_succ_self i).trans_le le_self_add).trans_le (l'.trans le_self_add)
  obtain ⟨h0, h1⟩ := h 0 (_root_.zero_le.trans_lt (lt_succ_self _))
  rw [RCA0.add_zero] at h0 h1
  have pw := (ww_lE (xp s)).1
  have wr := ws_rdg (d + n) i (lE (xp s))
  rw [e, sap_assoc wr (ws_rd _ _), sap_rdg pw li]
  refine ih _ (tl_lt s0) (i + 1) _ m g' l' (fun k hk => ?_) (ws_seq.mpr ⟨hx, wr⟩) ?_
  · rw [show i + 1 + k = i + (k + 1) by ac_rfl]; exact h _ (add_lt_add_left hk 1)
  · rw [sA_seq]; exact cp_h c (cp_rdg pw li h0 h1)
/-- **The tree of a sorted sum.** -/
theorem cp_sum (s0 : s ≠ 0) (g : Go s) (l : leng s ≤ d) (h : ∀ k, k < leng s → k < leng T ∧ Cp (nth T k)) : Cp (sA T (rd d (digs d 0 s))) := by
  have l0 : 0 + leng s ≤ d := by rwa [_root_.zero_add]
  obtain ⟨m, e⟩ := rd_digs s0 g l0 0
  rw [RCA0.add_zero, wsh_zero (digs_wl g l0).1] at e
  obtain ⟨-, -, -, g'⟩ := (go_iff.mp g).resolve_left s0
  rw [leng_ne s0] at l h
  obtain ⟨h0, h1⟩ := h 0 (_root_.zero_le.trans_lt (lt_succ_self _))
  have d0 : (0 : 𝔐.N) < d := (_root_.zero_le.trans_lt (lt_succ_self _)).trans_le l
  rw [e]
  refine cp_sap d T g' (by rw [show 0 + 1 + leng (tl s) = leng (tl s) + 1 by rw [_root_.zero_add]; ac_rfl]; exact l) (fun k hk => ?_) (ws_rdg _ _ _) (cp_rdg (ww_lE _).1 d0 h0 h1) m
  rw [show 0 + 1 + k = k + 1 by rw [_root_.zero_add]; ac_rfl]; exact h _ (add_lt_add_left hk 1)

/-! ### The canonical source -/

theorem cp_rais (h : Cp (Rco.ts p)) (k : 𝔐.N) : Cp (Rco.ts (rais p k)) := by
  refine strong1 (R := fun k => Cp (Rco.ts (rais p k))) (by rdd [sig_cp.ap1, Rco.fn_ts.app1, fn_rais.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨j, rfl⟩
  · rwa [rais_zero]
  · rw [rais_succ, Rco.ts_rai]; split_ifs
    · exact cp_cc
    · exact cp_g (ih _ (lt_succ_self j))
theorem cp_rea_real (u i : 𝔐.N) : (HP i u → Cp (Rco.ts (rea i u))) ∧ (HS i u → ∀ k, k < leng u → Cp (nth (Rco.tsl (real i u)) k)) := by
  refine strong2 (R := fun u i => (HP i u → Cp (Rco.ts (rea i u))) ∧ (HS i u → ∀ k, k < leng u → Cp (nth (Rco.tsl (real i u)) k)))
    (by rdd [sig_hp.ap2, sig_hs.ap2, sig_cp.ap1, Rco.fn_ts.app1, Rco.fn_tsl.app1, fn_rea.app2, fn_real.app2, fn_leng.app1, fn_nth.app2]) (fun u ih i => ⟨fun h => ?_, fun h => ?_⟩) u i
  · by_cases u0 : u = 0
    · rw [u0, rea_seed, Rco.ts_seed]; exact cp_cc
    obtain ⟨-, -, a, b, c, g⟩ := (hp_iff.mp h).resolve_left u0
    have l1 := ((rea_real (t3 u) (hd u) 0).2 c).1
    rw [rea_ne u0]
    refine cp_rais ?_ _
    rw [Rco.ts_mov]
    refine cp_f ((ih _ (t1_lt u0) _).1 a) ((ih _ (t2_lt u0) _).1 b) ?_
    by_cases s0 : t3 u = 0
    · left; rw [s0, digs_nil, rd_nil, sA_nil]
    · right; rw [l1]
      exact cp_sum s0 g le_rfl fun k hk => ⟨by rw [(Rco.tsl_nth _ 0).1, l1]; exact hk, (ih _ (t3_lt u0) _).2 c k hk⟩
  · by_cases u0 : u = 0
    · intro k hk; rw [u0, leng_nil] at hk; exact absurd hk (not_lt_zero _)
    obtain ⟨o, a, b⟩ := (hs_iff.mp h).resolve_left u0
    intro k hk
    rw [real_ne u0, if_neg o, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons]
    rcases zero_or_succ k with rfl | ⟨j, rfl⟩
    · rw [nth_zero]; exact (ih _ (ato_lt u0) i).1 a
    · rw [nth_succ]; rw [leng_ne u0] at hk; exact (ih _ (tl_lt u0) i).2 b j (lt_of_add_lt_add_right hk)
/-- **The tree of the canonical source of a legal source is a term of `Cp`.** -/
theorem cp_can (h : Leg p) : Cp (Rco.ts (can p)) := (cp_rea_real _ _).1 (hp_tid (hp_cp h 0))

end LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut
