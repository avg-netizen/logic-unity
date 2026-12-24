import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqName

/-!
# WEAK BASE, the finite forms for terms and for canonical codes, part 5: the equivalence in every model of RCA₀

* `Fnd`: for each k there is n such that no sequence of n canonical codes descends in which the code number i has at most k + i rows.
* **`fnd_of_ftm`**, **`ftm_of_fnd`**, `ftm_iff_fnd`: `Fnd` ⟺ `Fin3 Tgf`, the finite form of Kruskal's theorem for the terms over c, g, f with at most k + i symbols for the term number i.
* `fnd_fast`: `Fnd` implies the same with at most 2^(k^(i+1)) rows for the code number i.
* **`fnd_of_flm`**: the finite form of covering with at most k + i rows implies `Fnd`. The converse is not claimed.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase RCA0 Wob WoK Ftm Ktc Kcn
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_mul pw_le pw_base one_le_pw lt_pw pw_succ pw_zero pw_one lw fn_lw)
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false

/-- **The finite form for descents of canonical codes**, with at most k + i rows for the code number i. -/
def Fnd (𝔐 : Model.{u}) [RCA0 𝔐] : Prop := ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ ¬ cLt (ent s (i + 1)) (ent s i)

/-- A finite descent of expressions, between any two places. -/
theorem desc_lt {B : 𝔐.N → 𝔐.N} {n : 𝔐.N} (hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0)) (d : ∀ t, t + 1 < n → cE (B (t + 1)) (B t) = .lt) {i j : 𝔐.N} (l : i < j) (h : j < n) : cE (B j) (B i) = .lt := by
  revert l h
  refine strong1 (R := fun j => i < j → j < n → cE (B j) (B i) = .lt) (by odd [OFn.sig, ofn_cE.app2, hB.app1]) (fun j ih l h => ?_) j
  obtain ⟨r, rfl⟩ := (zero_or_succ j).resolve_left (_root_.zero_le.trans_lt l).ne'
  rcases ((lt_succ_le _ _).mp l).lt_or_eq with l' | rfl
  · exact cE_lt_trans (d r h) (ih r (lt_succ_self r) l' ((lt_succ_self r).trans h))
  · exact d _ h
/-- The expression of a canonical code. -/
noncomputable def xc (U : 𝔐.N) : 𝔐.N := tid (cp 0 (srcT U))
theorem fn_xc : Fn fun v : Fin 1 → 𝔐.N => xc (v 0) := by unfold xc; rdd [fn_tid.app1, fn_cp.app2, fn_srcT.app1]
theorem xc_lt {U V : 𝔐.N} : cE (xc U) (xc V) = .lt ↔ cLt U V := by rw [cLt, sLt, cp_can (srcT_leg U), cp_can (srcT_leg V)]; rfl

/-- **The finite form for terms implies the one for descents of canonical codes.** -/
theorem fnd_of_ftm (w : Fin3 (𝔐 := 𝔐) Tgf) : Fnd 𝔐 := by
  intro k
  by_contra bad
  push Not at bad
  obtain ⟨k', hk⟩ := G_hh k
  obtain ⟨K, sl⟩ := slow si_adds k'
  obtain ⟨n, hn⟩ := w K
  obtain ⟨s, hs, de⟩ := bad (K + n)
  obtain ⟨B, hB, sz, dB⟩ := sl n (fun i => xc (ent s i)) (by rdd [fn_xc.app1]) (fun i l => by
    obtain ⟨c, r⟩ := hs i l
    obtain ⟨a, b⟩ := leng_cod c
    refine ⟨a, ((sy_le a).trans (G_mono ?_)).trans (hk i)⟩
    exact le_trans (by rw [b]; exact le_add_self) r) fun i l => xc_lt.mpr (de i l)
  have hQ : Fn fun v : Fin 1 → 𝔐.N => QQ 0 (B (v 0)) := by rdd [fn_QQ.app2, hB.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => QQ 0 (B i)) hQ n
  obtain ⟨i, j, l, l', e⟩ := hn (mkS n fun i => QQ 0 (B i)) fun i hi => by rw [val i hi]; exact ⟨tgf_QQ _ _, (sz i hi).2⟩
  rw [val i (l.trans l'), val j l'] at e
  exact QQ_refl le_rfl (sz i (l.trans l')).1 (sz j l').1 e (by rw [cE_swap, desc_lt hB dB l l']; rfl)

/-- **The values of a bad sequence of terms**: they descend, and their size is bounded. -/
theorem vals {s k N : 𝔐.N} (hs : ∀ i, i < N → Tgf (ent s i) ∧ sy (ent s i) ≤ k + i) (bad : ∀ i j, i < j → j < N → ¬ Emb (ent s i) (ent s j)) :
    ∃ W : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => W (v 0)) ∧ (∀ i, i + 1 < N → si (V (W i)) ≤ G (nw top + k + 1 + i)) ∧ ∀ i, i + 1 + 1 < N → cE (V (W (i + 1))) (V (W i)) = .lt := by
  obtain ⟨S, hS, S0, Ss⟩ := Gtz.iter_ex (𝔐 := 𝔐) (G := fun x => pair (fst x + 1) (qq (ent s (fst x + 1)) (snd x))) (by rdd [fn_qq.app2]) (pair 0 (qq (ent s 0) top))
  have cnt : ∀ i, fst (S i) = i := by
    refine strong1 (R := fun i => fst (S i) = i) (by rdd [hS.app1]) fun i ih => ?_
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [S0, fst_pair]
    · rw [Ss, fst_pair, ih i (lt_succ_self i)]
  have hW : Fn fun v : Fin 1 → 𝔐.N => snd (S (v 0)) := by rdd [hS.app1]
  have W0 : snd (S 0) = qq (ent s 0) top := by rw [S0, snd_pair]
  have Ws i : snd (S (i + 1)) = qq (ent s (i + 1)) (snd (S i)) := by rw [Ss, snd_pair, cnt]
  generalize hWd : (fun i => snd (S i)) = W at hW
  have wd i : snd (S i) = W i := congrFun hWd i
  simp only [wd] at hW W0 Ws
  have gc (n : 𝔐.N) (l : n + 1 < N) : ent s n ≠ cc := fun e => bad _ _ (lt_succ_self n) l (by rw [e]; exact c_emb sig_gf sig_all (hs _ l).1)
  have dom (n : 𝔐.N) (l : n < N) : Tgf (ent s n) := (hs n l).1
  have dn {n : 𝔐.N} (l : n + 1 < N) : n < N := (lt_succ_self n).trans l
  -- the later terms stay in the sets
  have key : ∀ n m : 𝔐.N, n + 1 < N → Nm (W n) ∧ (n < m → m < N → Q (ent s m) (W n) ≠ 0) := by
    refine strong2 (R := fun n m => n + 1 < N → Nm (W n) ∧ (n < m → m < N → Q (ent s m) (W n) ≠ 0))
      (by simp only [ne_eq]; rdd [sig_nm.ap1, hW.app1, fn_Q.app2]) fun n ih m l => ?_
    rcases zero_or_succ n with rfl | ⟨j, rfl⟩
    · rw [W0]; exact ⟨nm_top (dom _ (dn l)) (gc _ l), fun a b => (quo_mem (dom _ (dn l)) (dom _ b) (mem_top (dom _ (dn l))) (mem_top (dom _ b)) (bad _ _ a b)).2⟩
    · have i m := ih j (lt_succ_self j) m (dn l)
      have q := (i (j + 1)).2 (lt_succ_self j) (dn l)
      rw [Ws]
      exact ⟨(V_quo (dom _ (dn l)) (gc _ l) q (i 0).1).2, fun a b => (quo_mem (dom _ (dn l)) (dom _ b) q ((i m).2 ((lt_succ_self j).trans a) b) (bad _ _ a b)).2⟩
  have ex {n : 𝔐.N} (l : n < N) : Ex (ent s n) ≤ pw (1 + 1) (4 * (k + n)) := pw_le two_le (mul_le _ _ _ _ le_rfl (hs n l).2)
  have wt : ∀ n : 𝔐.N, n + 1 < N → nw (W n) ≤ pw (1 + 1) (4 * ((k + n) * (n + 1))) * nw top := by
    refine strong1 (R := fun n => n + 1 < N → nw (W n) ≤ pw (1 + 1) (4 * ((k + n) * (n + 1))) * nw top) (by rdd [fn_nw.app1, hW.app1, fn_pw.app2, Fn.mul]) fun n ih l => ?_
    rcases zero_or_succ n with rfl | ⟨j, rfl⟩
    · rw [W0]
      refine (nw_quo (dom _ (dn l)) (gc _ l) (mem_top (dom _ (dn l)))).trans (mul_le _ _ _ _ ((ex (dn l)).trans (le_of_eq ?_)) le_rfl)
      congr 1; ring
    · rw [Ws]
      refine (nw_quo (dom _ (dn l)) (gc _ l) ((key j (j + 1) (dn l)).2 (lt_succ_self j) (dn l))).trans ((mul_le _ _ _ _ (ex (dn l)) (ih j (lt_succ_self j) (dn l))).trans ?_)
      rw [← mul_assoc, ← pw_add]
      exact mul_le _ _ _ _ (pw_le two_le (le_wit (4*j + 4) (by ring))) le_rfl
  refine ⟨W, hW, fun i l => ?_, fun i l => ?_⟩
  · refine (si_V _).trans ((wt i l).trans ?_)
    refine (mul_le _ _ _ _ le_rfl (le_self_add.trans (lt_pw le_rfl (nw top)))).trans ?_
    rw [← pw_add]
    generalize nw (top : 𝔐.N) = c
    exact pw_le two_le (le_wit (4*c*c + 8*c*i + 8*c*k + 7*c + 4*i*k + 4*i + 4*k*k + 4*k + 4) (by ring))
  · rw [Ws]
    exact (V_quo (dom _ (dn l)) (gc _ l) ((key i (i + 1) (dn l)).2 (lt_succ_self i) (dn l)) (key i 0 (dn l)).1).1

/-- **The finite form for descents of canonical codes implies the one for terms.** The values are slowed down twice, first for the symbols of their terms, then for their rows. -/
theorem ftm_of_fnd (w : Fnd 𝔐) : Fin3 (𝔐 := 𝔐) Tgf := by
  intro k
  by_contra bad
  push Not at bad
  obtain ⟨k1, h1⟩ := G_hh (nw (top : 𝔐.N) + k + 1)
  obtain ⟨K1, s1⟩ := slow si_adds k1
  obtain ⟨k2, h2⟩ := G_hh K1
  obtain ⟨K2, s2⟩ := slow ro_adds k2
  obtain ⟨n, hn⟩ := w (nu 3 + K2)
  obtain ⟨s, hs, b⟩ := bad (K1 + (K2 + n) + 1)
  obtain ⟨W, hW, sz, de⟩ := vals hs b
  obtain ⟨B, hB, sz, de⟩ := s1 (K2 + n) (fun i => V (W i)) (by rdd [fn_V.app1, hW.app1]) (fun i l => ⟨(hp_V _).2, (sz i (add_lt_add_left l 1)).trans (h1 i)⟩) fun i l => de i (add_lt_add_left l 1)
  obtain ⟨B, hB, sz, de⟩ := s2 n B hB (fun i l => ⟨(sz i l).1, ((ro_le (sz i l).1).trans (G_mono (by rw [_root_.zero_add]; exact (sz i l).2))).trans (h2 i)⟩) de
  have hC : Fn fun v : Fin 1 → 𝔐.N => prt (rea 0 (B (v 0))) := by rdd [fn_prt.app1, fn_rea.app2, hB.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => prt (rea 0 (B i))) hC n
  have lg {i : 𝔐.N} (l : i < n) : Leg (rea 0 (B i)) := (Urd.leg_rea_real _ _).1 (sz i l).1
  obtain ⟨i, l, e⟩ := hn (mkS n fun i => prt (rea 0 (B i))) fun i hi => by
    rw [val i hi]
    exact ⟨Urd.cod_print (lg hi), (leng_prt (sz i hi).1).trans (by rw [_root_.add_assoc]; exact add_le_add_right (sz i hi).2 _)⟩
  have l0 := (lt_succ_self i).trans l
  rw [val i l0, val _ l, Urd.cLt_print (lg l) (lg l0), sLt, rea_eq (sz _ l).1, rea_eq (sz _ l0).1] at e
  exact e (de i l)
/-- **The two finite forms are equivalent in every model of RCA₀.** -/
theorem ftm_iff_fnd : Fin3 (𝔐 := 𝔐) Tgf ↔ Fnd 𝔐 := ⟨fnd_of_ftm, ftm_of_fnd⟩

/-- **The same with the faster bound 2^(k^(i+1)) for the rows of the code number i**: it follows from the bound k + i. -/
theorem fnd_fast (w : Fnd 𝔐) (k : 𝔐.N) : ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ Fnl.hh k i) → ∃ i, i + 1 < n ∧ ¬ cLt (ent s (i + 1)) (ent s i) := by
  by_contra bad
  push Not at bad
  obtain ⟨K, sl⟩ := slow ro_adds k
  obtain ⟨n, hn⟩ := w (nu 3 + K)
  obtain ⟨s, hs, de⟩ := bad (K + n)
  obtain ⟨B, hB, sz, de⟩ := sl n (fun i => xc (ent s i)) (by rdd [fn_xc.app1]) (fun i l => by
    obtain ⟨c, r⟩ := hs i l
    obtain ⟨a, b⟩ := leng_cod c
    exact ⟨a, le_trans (by rw [b]; exact le_add_self) r⟩) fun i l => xc_lt.mpr (de i l)
  have hC : Fn fun v : Fin 1 → 𝔐.N => prt (rea 0 (B (v 0))) := by rdd [fn_prt.app1, fn_rea.app2, hB.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => prt (rea 0 (B i))) hC n
  have lg {i : 𝔐.N} (l : i < n) : Leg (rea 0 (B i)) := (Urd.leg_rea_real _ _).1 (sz i l).1
  obtain ⟨i, l, e⟩ := hn (mkS n fun i => prt (rea 0 (B i))) fun i hi => by
    rw [val i hi]
    exact ⟨Urd.cod_print (lg hi), (leng_prt (sz i hi).1).trans (by rw [_root_.add_assoc]; exact add_le_add_right (sz i hi).2 _)⟩
  have l0 := (lt_succ_self i).trans l
  rw [val i l0, val _ l, Urd.cLt_print (lg l) (lg l0), sLt, rea_eq (sz _ l).1, rea_eq (sz _ l0).1] at e
  exact e (de i l)

/-- **The finite form of covering implies the one for descents of canonical codes.** -/
theorem fnd_of_flm (w : Fnl.Flm 𝔐) : Fnd 𝔐 := by
  intro k
  obtain ⟨n, hn⟩ := w k
  refine ⟨n, fun s hs => ?_⟩
  by_contra bad
  push Not at bad
  obtain ⟨i, j, l, l', cv⟩ := hn s fun i hi => by
    obtain ⟨c, r⟩ := hs i hi
    exact ⟨by rw [← c.2, prt]; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can (srcT_leg _)) 0).1.1, rcg_of_cod c, r⟩
  refine cov_clash cv (xc_lt.mp ?_)
  exact desc_lt (B := fun i => xc (ent s i)) (by rdd [fn_xc.app1]) (fun t h => xc_lt.mpr (bad t h)) l l'
/-- So the finite form of covering implies the one for terms. -/
theorem ftm_of_flm (w : Fnl.Flm 𝔐) : Fin3 (𝔐 := 𝔐) Tgf := ftm_of_fnd (fnd_of_flm w)
end LogicUnity.CrossRepo.WeakBase.Feq
