import LogicUnity.CrossRepo.RoadWeakBaseFinCodQuo
import LogicUnity.CrossRepo.RoadWeakBaseFinCodSen
import LogicUnity.CrossRepo.RoadWeakBaseFinGamWide
import LogicUnity.CrossRepo.RoadWeakBaseFinGamRows
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndFin

/-!
# WEAK BASE: the finite form for descents in M_ℓ implies the finite form of covering for canonical codes

In every model of RCA₀.
* `wide`: the finite form for descents in M_ℓ with the bound 2^(k^((i+1)²)), from that with the bound k + i, as `Ftg.Tib.wide`.
* **`good_of_sml`**: `Sml` gives for each k a number n such that among any n terms behind canonical codes, the term number i with at most 2^(4(k+i)) nodes, an earlier one is embedded in a later one. The names are those of `Cup.Box.upSys`; their values have at most 2^(4 · hw W + 7) symbols.
* `wt_tmU`: the term behind a canonical code U has at most 2^(4 · leng U) nodes.
* **`flc_of_sml`**: `Sml` implies `Flc`. **`fou_of_sml`**: `Sml` implies the finite form of Kruskal's theorem for the terms over c, g, h, f.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_mul pw_le lt_pw)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh kk ff emb_nn not_atom D fn_D D_a0 D_a2 D_n0 D_n1 D_n2 D_n3 K fn_K K_a0 K_a1 K_n0 K_n1)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit X fn_X X_a X_p X_q)
open LogicUnity.CrossRepo.WeakBase.Cml (Ml)
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz slow si_adds ml_X Sml)
open LogicUnity.CrossRepo.WeakBase.Ftg.Tib (sqc ww fn_ww ww_mono ww_hh)
open LogicUnity.CrossRepo.WeakBase.FinTap (wt fn_wt wt_atom wt_node wt_cc wt_pos wt_gg wt_hh wt_kk wt_ff wt_ts E2 e2_le e2_pos e2_fac)
open LogicUnity.CrossRepo.WeakBase.NxE.Clo (Kl L0 lt_Kl fp lb_cases sig_lb)
open LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut (Cp sig_cp cp_cases cp_cc cp_g cp_f cp_h tmU fn_tmU cp_tmU cov_tmU)
open LogicUnity.CrossRepo.WeakBase.Cup.Box (LL qq Q top)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- **The finite form for descents in M_ℓ with the bound 2^(k^((i+1)²))** for the size of the member number i, from that with the bound k + i. -/
theorem wide (w : Sml 𝔐) (k : 𝔐.N) : ∃ n0 : 𝔐.N, ∀ U : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => U (v 0)) → (∀ i, i < n0 → Ml (U i) ∧ qs (U i) ≤ ww k i) →
    ¬ ∀ i, i + 1 < n0 → cE (U (i + 1)) (U i) = .lt := by
  obtain ⟨I, R, hI, hR, h⟩ := sqc (𝔐 := 𝔐)
  obtain ⟨K, sl⟩ := slow (𝔐 := 𝔐) si_adds (pw (k + 2) 68)
  obtain ⟨n, hn⟩ := w K
  refine ⟨K + n, fun U hU sz de => ?_⟩
  have sq (j : 𝔐.N) : I j * I j ≤ j := by
    refine le_of_add_le_add_right (a := R j) ?_
    rw [(h j).1]; exact add_le_add_right (h j).2.1 _
  have Ij (j : 𝔐.N) : I j ≤ j := by
    refine le_trans ?_ (sq j)
    rcases zero_or_succ (I j) with e | ⟨m, e⟩
    · rw [e]; exact _root_.zero_le
    · rw [e]; exact le_wit (m * m + m) (by ring)
  obtain ⟨B, hB, sB, dB⟩ := sl n (fun j => X (U (I j)) 0 (R j)) (by rdd [fn_X.app3, hU.app1, hI.app1, hR.app1])
    (fun j l => ⟨ml_X (sz _ ((Ij j).trans_lt l)).1 _ _, (si_adds.le _ _ _ (sz _ ((Ij j).trans_lt l)).1).trans ((add_le_add_left (sz _ ((Ij j).trans_lt l)).2 _).trans (ww_hh (sq j) (h j).2.1))⟩)
    fun j l => by
      rcases (h j).2.2 with e | ⟨e, l'⟩
      · have := (Ij (j + 1)).trans_lt l
        rw [e] at this ⊢; exact X_a (de _ this) _ _ _ _
      · rw [e]; exact X_q l' _ _
  obtain ⟨-, -, val⟩ := mkS_spec (g := B) hB n
  obtain ⟨i, l, e⟩ := hn (mkS n B) fun i hi => by rw [val i hi]; exact sB i hi
  rw [val i ((lt_succ_self i).trans l), val _ l] at e
  exact e (dB i l)
/-! ### The names -/

/-- The system of names of `RoadWeakBaseCovUpEndFin`. -/
noncomputable abbrev theSys (𝔐 : Model.{0}) [RCA0 𝔐] : Cue.UpSys 𝔐 := Cup.Box.upSys Cup.Box.dw
/-- The bound for the values: 2 to this power. -/
noncomputable def lgW (W : 𝔐.N) : 𝔐.N := 4 * hw W + 7
theorem fn_lgW : Fn fun v : Fin 1 → 𝔐.N => lgW (v 0) := by unfold lgW; rdd [(fn_hw (𝔐 := 𝔐)).app1]
/-- The constant. -/
noncomputable def lgC : 𝔐.N := 4 * 40 + 7 + lgW (top : 𝔐.N)
theorem lg_step {t W : 𝔐.N} (ht : Cp t) (hin : Q (LL 𝔐) t W ≠ 0) : lgW (qq (LL 𝔐) t W) ≤ lgC * (lgW W + 1) * ((wt t + 1) * (wt t + 1)) := by
  have a := hw_qq hq_LL (wk_cp ht) hin
  unfold lgC lgW
  generalize hw (qq (LL 𝔐) t W) = x at *
  generalize hw W = g at *
  generalize hw (top : 𝔐.N) = u at *
  generalize wt t = s at *
  refine (add_le_add_left (mul_le _ _ _ _ le_rfl a) 7).trans ?_
  exact le_wit (4 * 40 * (g + 1) * (2 * s + 1) + 4 * 40 * (3 * g + 7) * ((s + 1) * (s + 1)) + 7 * (4 * g + 7) * ((s + 1) * (s + 1)) + 7 * (s * s + 2 * s) + (4 * u + 7) * (4 * g + 8) * ((s + 1) * (s + 1))) (by ring)

/-- With a system of names with these sizes: among n terms, the term number i with at most 2^(4(k+i)) nodes, an earlier one is ≤ a later one. -/
theorem good_of_sys (S : Cue.UpSys 𝔐) {lg : 𝔐.N → 𝔐.N} (fn_lg : Fn fun v : Fin 1 → 𝔐.N => lg (v 0)) {C : 𝔐.N} (start : lg S.W0 ≤ C)
    (step : ∀ t W, S.T t → S.In t W → lg (S.quo t W) ≤ C * (lg W + 1) * ((wt t + 1) * (wt t + 1))) (size : ∀ W, qs (S.val W) ≤ E2 (lg W)) (w : Sml 𝔐) (k : 𝔐.N) :
    ∃ n : 𝔐.N, ∀ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) → (∀ i, i < n → S.T (T i) ∧ wt (T i) ≤ E2 (4 * (k + i))) → ∃ i j, i < j ∧ j < n ∧ S.le (T i) (T j) := by
  classical
  obtain ⟨n, hn⟩ := wide w (E2 (2 * C + 8 * k + 8))
  refine ⟨n + 1, fun T hT hs => ?_⟩
  by_contra bad
  push Not at bad
  have up {i : 𝔐.N} (l : i < n) : i < n + 1 := l.trans (lt_succ_self n)
  have nt i (l : i < n) : S.T (T i) := (hs i (up l)).1
  have nc i (l : i < n) : T i ≠ S.c := fun e => bad i (i + 1) (lt_succ_self i) (add_lt_add_left l 1) (by rw [e]; exact S.c_le _ (hs _ (add_lt_add_left l 1)).1)
  have ne {i j : 𝔐.N} (l : i < j) (l' : j < n) : ¬ S.le (T i) (T j) := bad i j l (up l')
  have tw i (l : i < n) : wt (T i) ≤ E2 (4 * (k + i)) := (hs i (up l)).2
  -- the names
  obtain ⟨H, hH, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then S.quo (T 0) S.W0 else S.quo (T x) (ent s (pd x))) (by tdd [S.fn_quo.app2, hT.app1])
  have H0 : H 0 = S.quo (T 0) S.W0 := by obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  have HS (i : 𝔐.N) : H (i + 1) = S.quo (T (i + 1)) (H i) := by obtain ⟨s, h, val⟩ := e (i + 1); rw [h, if_neg (succ_ne_zero _), pd_succ, val _ (lt_succ_self i)]
  have key : ∀ i j : 𝔐.N, i < n → S.Nm (H i) ∧ (i < j → j < n → S.In (T j) (H i)) := by
    refine strong2 (R := fun i j => i < n → S.Nm (H i) ∧ (i < j → j < n → S.In (T j) (H i))) (by rdd [S.sig_nm.ap1, S.sig_in.ap2, hH.app1, hT.app1]) fun i ih j hi => ?_
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [H0]; exact ⟨S.first _ (nt _ hi) (nc _ hi), fun l l' => S.mem_quo _ _ _ (.inl rfl) (nt _ l') (nt _ hi) (S.in_W0 _ (nt _ l')) (S.in_W0 _ (nt _ hi)) (ne l l')⟩
    · have i' := (lt_succ_self i).trans hi
      have a := fun j => ih i (lt_succ_self i) j i'
      have q := (a (i + 1)).2 (lt_succ_self i) hi
      rw [HS]
      exact ⟨(S.down _ _ (nt _ hi) (nc _ hi) (a 0).1 q).1, fun l l' => S.mem_quo _ _ _ (.inr (a 0).1) (nt _ l') (nt _ hi) ((a j).2 ((lt_succ_self i).trans l) l') q (ne l l')⟩
  -- the sizes
  have stp (i W : 𝔐.N) (hi : i < n) (hin : S.In (T i) W) : lg (S.quo (T i) W) + 1 ≤ (lg W + 1) * E2 (C + 8 * (k + i) + 2) := by
    have c := lt_pw (le_refl (1 + 1 : 𝔐.N)) C
    have o := e2_pos (4 * (k + i))
    have b : wt (T i) + 1 ≤ E2 (4 * (k + i) + 1) := (add_le_add (tw i hi) o).trans (le_of_eq (by rw [E2, E2, pw_add _ (4 * (k + i)), Fnf.pw_one]; ring))
    have x : 1 ≤ (lg W + 1) * ((wt (T i) + 1) * (wt (T i) + 1)) := le_wit (lg W + (lg W + 1) * (wt (T i) * wt (T i) + 2 * wt (T i))) (by ring)
    calc _ ≤ C * (lg W + 1) * ((wt (T i) + 1) * (wt (T i) + 1)) + (lg W + 1) * ((wt (T i) + 1) * (wt (T i) + 1)) := add_le_add (step _ _ (nt i hi) hin) x
      _ = (lg W + 1) * ((C + 1) * ((wt (T i) + 1) * (wt (T i) + 1))) := by ring
      _ ≤ (lg W + 1) * (E2 C * (E2 (4 * (k + i) + 1) * E2 (4 * (k + i) + 1))) := mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ c (mul_le _ _ _ _ b b))
      _ = _ := by rw [E2, E2, E2, ← pw_add, ← pw_add]; congr 2; ring
  have lgb : ∀ i : 𝔐.N, i < n → lg (H i) + 1 ≤ E2 ((2 * C + 8 * k + 8) * ((i + 1) * (i + 1))) := by
    refine strong1 (R := fun i => i < n → lg (H i) + 1 ≤ E2 ((2 * C + 8 * k + 8) * ((i + 1) * (i + 1)))) (by rdd [fn_lg.app1, hH.app1, fn_pw.app2]) fun i ih hi => ?_
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [H0]
      refine (stp 0 _ hi (S.in_W0 _ (nt _ hi))).trans ((mul_le _ _ _ _ ((add_le_add_left start 1).trans (lt_pw le_rfl C)) le_rfl).trans ?_)
      rw [← pw_add]; exact e2_le (le_wit 6 (by ring))
    · rw [HS]
      have i' := (lt_succ_self i).trans hi
      refine (stp _ _ hi ((key i (i + 1) i').2 (lt_succ_self i) hi)).trans ((mul_le _ _ _ _ (ih i (lt_succ_self i) i') le_rfl).trans ?_)
      rw [E2, E2, ← pw_add]; exact e2_le (le_wit (4 * C * i + 5 * C + 16 * k * i + 16 * k + 8 * i + 14) (by ring))
  refine hn (fun i => S.val (H i)) (by rdd [S.fn_val.app1, hH.app1]) (fun i hi => ⟨S.val_ml _ (key i 0 hi).1, ?_⟩) fun i hi => ?_
  · refine (size (H i)).trans ?_
    unfold ww; rw [pw_mul]; exact e2_le (le_self_add.trans (lgb i hi))
  · have i' := (lt_succ_self i).trans hi
    rw [HS]
    exact (S.down _ _ (nt _ hi) (nc _ hi) (key i 0 i').1 ((key i (i + 1) i').2 (lt_succ_self i) hi)).2

/-- **With the finite form for descents in M_ℓ**: among n terms behind canonical codes, the term number i with at most 2^(4(k+i)) nodes, an earlier one is embedded in a later one. -/
theorem good_of_sml (w : Sml 𝔐) (k : 𝔐.N) : ∃ n : 𝔐.N, ∀ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) → (∀ i, i < n → Cp (T i) ∧ wt (T i) ≤ E2 (4 * (k + i))) →
    ∃ i j, i < j ∧ j < n ∧ Emb (T i) (T j) :=
  good_of_sys (theSys 𝔐) fn_lgW (C := lgC) le_add_self (fun _ _ => lg_step) (fun W => le_self_add.trans (qs_V W)) w k

/-! ### The term behind a canonical code -/

theorem wt_tbK (b : 𝔐.N) : wt (NxE.Clo.tb b) ≤ wt (K (NxE.Clo.tb b)) ∧ wt (NxE.Clo.tb b) ≤ wt (D (NxE.Clo.tb b)) := by
  refine strong1 (R := fun b => wt (NxE.Clo.tb b) ≤ wt (K (NxE.Clo.tb b)) ∧ wt (NxE.Clo.tb b) ≤ wt (D (NxE.Clo.tb b))) (by rdd [fn_wt.app1, NxE.Clo.fn_tb.app1, fn_K.app1, fn_D.app1]) (fun b ih => ?_) b
  have a : wt (atom 0 : 𝔐.N) ≤ wt (K (atom 0 : 𝔐.N)) ∧ wt (atom 0 : 𝔐.N) ≤ wt (D (atom 0 : 𝔐.N)) := by rw [wt_atom]; exact ⟨wt_pos _, wt_pos _⟩
  rw [NxE.Clo.tb, NxE.Clo.tb_ex.choose_spec.2]
  split_ifs with h k
  · exact a
  · obtain ⟨i1, i2⟩ := ih _ (t2_lt (by rw [h]; exact node_ne _ _ _ _))
    change wt (node 0 (atom 0) (NxE.Clo.tb (t2 b)) (atom 0)) ≤ wt (K (node 0 (atom 0) (NxE.Clo.tb (t2 b)) (atom 0))) ∧ wt (node 0 (atom 0) (NxE.Clo.tb (t2 b)) (atom 0)) ≤ wt (D (node 0 (atom 0) (NxE.Clo.tb (t2 b)) (atom 0)))
    rw [K_n0, D_n0, wt_hh, wt_hh, wt_node]
    exact ⟨(add_le_add_left (add_le_add (add_le_add_right a.1 1) i1) _).trans (le_of_eq (by rw [wt_atom]; ring)), (add_le_add_left (add_le_add (add_le_add_right a.2 1) i2) _).trans (le_of_eq (by rw [wt_atom]; ring))⟩
  · exact a
theorem wt_fpK {P : 𝔐.N} (b : 𝔐.N) : (wt P ≤ wt (K P) → wt (fp P b) ≤ wt (K (fp P b))) ∧ (wt P ≤ wt (D P) → wt (fp P b) ≤ wt (D (fp P b))) := by
  unfold fp; split_ifs
  · exact ⟨id, id⟩
  · rw [K_n0, D_n0, wt_hh, wt_hh, wt_node, wt_atom]
    exact ⟨fun h => (add_le_add_left (add_le_add (add_le_add_right h 1) (wt_tbK b).1) _).trans (le_of_eq (by ring)), fun h => (add_le_add_left (add_le_add (add_le_add_right h 1) (wt_tbK b).2) _).trans (le_of_eq (by ring))⟩
theorem wt_lbK {b : 𝔐.N} (h : NxE.Clo.Lb b) : wt b ≤ wt (K b) := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → wt b ≤ wt (K b)) (by rdd [sig_lb.ap1, fn_wt.app1, fn_K.app1]) (fun b ih h => ?_) b h
  rcases lb_cases h with rfl | ⟨P, b, rfl, hP, hb⟩
  · rw [L0, wt_atom]; exact wt_pos _
  · have i1 := (wt_fpK b).1 (ih _ (lt_Kl _ _).1 hP)
    have i2 := ih _ (lt_Kl _ _).2 hb
    rw [Kl, K_n1, wt_kk, wt_node, wt_atom]
    exact (add_le_add_left (add_le_add (add_le_add_right i1 1) i2) _).trans (le_of_eq (by ring))
/-- The trees behind canonical codes have at most as many nodes as their terms. -/
theorem wt_cpD {t : 𝔐.N} (h : Cp t) : wt t ≤ wt (D t) := by
  refine strong1 (R := fun t => Cp t → wt t ≤ wt (D t)) (by rdd [sig_cp.ap1, fn_wt.app1, fn_D.app1]) (fun t ih h => ?_) t h
  rcases cp_cases h with rfl | ⟨x, rfl, k⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩ | ⟨x, y, rfl, k1, k2⟩ | ⟨x, b, rfl, k1, k2⟩
  · rw [wt_cc]; exact wt_pos _
  · have := ih _ (lt_node _ _ _ _).2.2 k
    rw [D_n3, wt_gg, wt_node, wt_atom]; exact (add_le_add_right this _).trans (le_of_eq (by ring))
  · have i1 := ih _ (lt_node _ _ _ _).1 k1; have i2 := ih _ (lt_node _ _ _ _).2.1 k2
    have i3 : wt z ≤ wt (D z) := by
      rcases k3 with rfl | k3
      · rw [wt_atom]; exact wt_pos _
      · exact ih _ (lt_node _ _ _ _).2.2 k3
    rw [D_n2, wt_ff, wt_node]; exact (add_le_add (add_le_add (add_le_add_right i1 1) i2) i3).trans (le_of_eq (by ring))
  · have i1 := ih _ (lt_node _ _ _ _).1 k1; have i2 := ih _ (lt_node _ _ _ _).2.1 k2
    rw [D_n0, wt_hh, wt_node, wt_atom]; exact (add_le_add_left (add_le_add (add_le_add_right i1 1) i2) _).trans (le_of_eq (by ring))
  · have i1 := (wt_fpK b).2 (ih _ (lt_Kl _ _).1 k2)
    rw [Kl, D_n1, wt_kk, wt_node, wt_atom]
    exact (add_le_add_left (add_le_add (add_le_add_right i1 1) (wt_lbK k1)) _).trans (le_of_eq (by ring))
/-- **The term behind a canonical code U has at most 2^(4 · leng U) nodes.** -/
theorem wt_tmU {U : 𝔐.N} (h : Cod U) : wt (tmU U) ≤ E2 (4 * leng U) := by
  refine (wt_cpD (cp_tmU U)).trans ((wt_ts _ 0 (Urd.leg_can (srcT_leg U))).trans (e2_le (mul_le _ _ _ _ le_rfl ?_)))
  conv_rhs => rw [← h.2, prt, Skl.leng_app]
  exact le_add_self
/-- **The finite form for descents in M_ℓ implies the finite form of covering for canonical codes**, in every model of RCA₀. -/
theorem flc_of_sml (w : Sml 𝔐) : Flc 𝔐 := fun k => by
  obtain ⟨n, hn⟩ := good_of_sml w k
  refine ⟨n, fun s hs => ?_⟩
  obtain ⟨i, j, l, l', e⟩ := hn (fun i => tmU (ent s i)) (by rdd [fn_tmU.app1]) fun i hi => ⟨cp_tmU _, (wt_tmU (hs i hi).1).trans (e2_le (mul_le _ _ _ _ le_rfl (hs i hi).2))⟩
  exact ⟨i, j, l, l', cov_tmU (hs i (l.trans l')).1 (hs j l').1 e⟩

/-! ### The terms over c, g, h, f -/

open Classical in
theorem pf_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node (lb t) (t1 t) (t2 t) (t3 t) then
    (if lb t = 0 then node 0 (F (t1 t)) (F (t2 t)) (atom 0) else if lb t = 1 + 1 then node (1 + 1) (F (t1 t)) (F (t2 t)) (F (t3 t)) else node (1 + 1 + 1) (atom 0) (atom 0) (F (t3 t))) else cc := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node (lb t) (t1 t) (t2 t) (t3 t) then
    (if lb t = 0 then node 0 (ent s (t1 t)) (ent s (t2 t)) (atom 0) else if lb t = 1 + 1 then node (1 + 1) (ent s (t1 t)) (ent s (t2 t)) (ent s (t3 t)) else node (1 + 1 + 1) (atom 0) (atom 0) (ent s (t3 t))) else cc) (by unfold cc; tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases k : t = node (lb t) (t1 t) (t2 t) (t3 t)
  · have t0 : t ≠ 0 := by rw [k]; exact node_ne _ _ _ _
    rw [val _ (t1_lt t0), val _ (t2_lt t0), val _ (t3_lt t0)]
  · rw [if_neg k, if_neg k]
/-- The tree of a term over c, g, h, f, with n at the places that are not used. -/
noncomputable def pf (t : 𝔐.N) : 𝔐.N := pf_ex.choose t
theorem fn_pf : Fn fun v : Fin 1 → 𝔐.N => pf (v 0) := pf_ex.choose_spec.1
theorem pf_cc : pf (cc : 𝔐.N) = cc := by rw [pf, pf_ex.choose_spec.2, if_neg (show ¬ (cc : 𝔐.N) = node _ _ _ _ from atom_ne_node _ _ _ _ _)]
theorem pf_hh (x y : 𝔐.N) : pf (hh x y) = node 0 (pf x) (pf y) (atom 0) := by
  rw [hh, pf, pf_ex.choose_spec.2, lb_node, t1_node, t2_node, t3_node, if_pos rfl, if_pos rfl]; rfl
theorem pf_ff (x y z : 𝔐.N) : pf (ff x y z) = node (1 + 1) (pf x) (pf y) (pf z) := by
  rw [ff, pf, pf_ex.choose_spec.2, lb_node, t1_node, t2_node, t3_node, if_pos rfl, if_neg two_ne.1, if_pos rfl]; rfl
theorem pf_gg (x : 𝔐.N) : pf (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (pf x) := by
  rw [gg, pf, pf_ex.choose_spec.2, lb_node, t1_node, t2_node, t3_node, if_pos rfl, if_neg three_ne.1, if_neg three_ne.2.2]; rfl
theorem cc_n0 : ¬ Emb (cc : 𝔐.N) (atom 0) := fun h => two_ne.1 (atom_inj.mp (emb_atom.mp h))
theorem sig_fou : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Uni.Fou (v 0) := Ktc.sig_cx Uni.sig_noK Ktc.sig_all
theorem pf_cp {t : 𝔐.N} (h : Uni.Fou t) : Cp (pf t) ∧ wt (pf t) ≤ 4 * Ftm.sy t := by
  refine strong1 (R := fun t => Uni.Fou t → Cp (pf t) ∧ wt (pf t) ≤ 4 * Ftm.sy t) (by rdd [sig_fou.ap1, sig_cp.ap1, fn_pf.app1, fn_wt.app1, Ftm.fn_sy.app1]) (fun t ih h => ?_) t h
  rcases Uni.fo_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · rw [pf_cc, wt_cc, Ftm.sy_cc]; exact ⟨cp_cc, le_wit 3 (by ring)⟩
  · obtain ⟨a, b⟩ := ih _ (lt_node _ _ _ _).2.2 hx
    rw [pf_gg, wt_node, wt_atom, Ftm.sy_gg]; exact ⟨cp_g a, (add_le_add_right b _).trans (le_wit 1 (by ring))⟩
  · obtain ⟨a, b⟩ := ih _ (lt_node _ _ _ _).1 hx; obtain ⟨a', b'⟩ := ih _ (lt_node _ _ _ _).2.1 hy
    rw [pf_hh, wt_node, wt_atom, Fsp.Tib.sy_hh]; exact ⟨cp_h a a', (add_le_add_left (add_le_add (add_le_add_right b _) b') _).trans (le_wit 6 (by ring))⟩
  · obtain ⟨a, b⟩ := ih _ (lt_node _ _ _ _).1 hx; obtain ⟨a', b'⟩ := ih _ (lt_node _ _ _ _).2.1 hy; obtain ⟨a'', b''⟩ := ih _ (lt_node _ _ _ _).2.2 hz
    rw [pf_ff, wt_node, Ftm.sy_ff]; exact ⟨cp_f a a' (.inr a''), (add_le_add (add_le_add (add_le_add_right b _) b') b'').trans (le_wit 3 (by ring))⟩
/-- The embedding of the trees gives the embedding of the terms. -/
theorem pf_refl {s t : 𝔐.N} (hs : Uni.Fou s) (ht : Uni.Fou t) (e : Emb (pf s) (pf t)) : Emb s t := by
  revert hs ht e
  refine strong2 (R := fun t s => Uni.Fou s → Uni.Fou t → Emb (pf s) (pf t) → Emb s t) (by rdd [sig_fou.ap1, sig_emb.ap2, fn_pf.app1]) (fun t ih s hs ht e => ?_) t s
  have c (t : 𝔐.N) (ht : Uni.Fou t) : Emb cc t := Ktc.c_emb Uni.sig_noK Ktc.sig_all ht
  have na {j x y z : 𝔐.N} : ¬ Emb (node j x y z) (atom 0) := not_atom
  rcases Uni.fo_iff.mp hs with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · exact c _ ht
  all_goals
    have e0 := e
    rcases Uni.fo_iff.mp ht with rfl | ⟨x', rfl, hx'⟩ | ⟨x', y', rfl, hx', hy'⟩ | ⟨x', y', z', rfl, hx', hy', hz'⟩
    · rw [pf_cc] at e; first | rw [pf_gg] at e | rw [pf_hh] at e | rw [pf_ff] at e
      exact absurd e not_atom
  · have l := (lt_node (1 + 1 + 1) cc cc x').2.2
    rw [pf_gg, pf_gg x', emb_nn] at e
    rcases e with (h | h | h) | ⟨-, -, -, h⟩
    exacts [absurd h na, absurd h na, emb_nn.mpr (.inl (.inr (.inr (ih _ l _ hs hx' (by rw [← pf_gg] at h; exact h))))), emb_nn.mpr (.inr ⟨rfl, emb_atom.mpr rfl, emb_atom.mpr rfl, ih _ l _ hx hx' h⟩)]
  · have l := lt_node 0 x' y' cc
    rw [pf_gg, pf_hh, emb_nn] at e
    rcases e with (h | h | h) | ⟨h, -⟩
    exacts [emb_nn.mpr (.inl (.inl (ih _ l.1 _ hs hx' (by rw [← pf_gg] at h; exact h)))), emb_nn.mpr (.inl (.inr (.inl (ih _ l.2.1 _ hs hy' (by rw [← pf_gg] at h; exact h))))), absurd h na, absurd h three_ne.1]
  · have l := lt_node (1 + 1) x' y' z'
    rw [pf_gg, pf_ff, emb_nn] at e
    rcases e with (h | h | h) | ⟨h, -⟩
    exacts [emb_nn.mpr (.inl (.inl (ih _ l.1 _ hs hx' (by rw [← pf_gg] at h; exact h)))), emb_nn.mpr (.inl (.inr (.inl (ih _ l.2.1 _ hs hy' (by rw [← pf_gg] at h; exact h))))), emb_nn.mpr (.inl (.inr (.inr (ih _ l.2.2 _ hs hz' (by rw [← pf_gg] at h; exact h))))), absurd h three_ne.2.2]
  · have l := (lt_node (1 + 1 + 1) cc cc x').2.2
    rw [pf_hh, pf_gg, emb_nn] at e
    rcases e with (h | h | h) | ⟨h, -⟩
    exacts [absurd h na, absurd h na, emb_nn.mpr (.inl (.inr (.inr (ih _ l _ hs hx' (by rw [← pf_hh] at h; exact h))))), absurd h.symm three_ne.1]
  · have l := lt_node 0 x' y' cc
    rw [pf_hh, pf_hh x', emb_nn] at e
    rcases e with (h | h | h) | ⟨-, h, h', -⟩
    exacts [emb_nn.mpr (.inl (.inl (ih _ l.1 _ hs hx' (by rw [← pf_hh] at h; exact h)))), emb_nn.mpr (.inl (.inr (.inl (ih _ l.2.1 _ hs hy' (by rw [← pf_hh] at h; exact h))))), absurd h na, emb_nn.mpr (.inr ⟨rfl, ih _ l.1 _ hx hx' h, ih _ l.2.1 _ hy hy' h', emb_atom.mpr rfl⟩)]
  · have l := lt_node (1 + 1) x' y' z'
    rw [pf_hh, pf_ff, emb_nn] at e
    rcases e with (h | h | h) | ⟨h, -⟩
    exacts [emb_nn.mpr (.inl (.inl (ih _ l.1 _ hs hx' (by rw [← pf_hh] at h; exact h)))), emb_nn.mpr (.inl (.inr (.inl (ih _ l.2.1 _ hs hy' (by rw [← pf_hh] at h; exact h))))), emb_nn.mpr (.inl (.inr (.inr (ih _ l.2.2 _ hs hz' (by rw [← pf_hh] at h; exact h))))), absurd h.symm two_ne.1]
  · have l := (lt_node (1 + 1 + 1) cc cc x').2.2
    rw [pf_ff, pf_gg, emb_nn] at e
    rcases e with (h | h | h) | ⟨h, -⟩
    exacts [absurd h na, absurd h na, emb_nn.mpr (.inl (.inr (.inr (ih _ l _ hs hx' (by rw [← pf_ff] at h; exact h))))), absurd h.symm three_ne.2.2]
  · have l := lt_node 0 x' y' cc
    rw [pf_ff, pf_hh, emb_nn] at e
    rcases e with (h | h | h) | ⟨h, -⟩
    exacts [emb_nn.mpr (.inl (.inl (ih _ l.1 _ hs hx' (by rw [← pf_ff] at h; exact h)))), emb_nn.mpr (.inl (.inr (.inl (ih _ l.2.1 _ hs hy' (by rw [← pf_ff] at h; exact h))))), absurd h na, absurd h two_ne.1]
  · have l := lt_node (1 + 1) x' y' z'
    rw [pf_ff, pf_ff x', emb_nn] at e
    rcases e with (h | h | h) | ⟨-, h, h', h''⟩
    exacts [emb_nn.mpr (.inl (.inl (ih _ l.1 _ hs hx' (by rw [← pf_ff] at h; exact h)))), emb_nn.mpr (.inl (.inr (.inl (ih _ l.2.1 _ hs hy' (by rw [← pf_ff] at h; exact h))))), emb_nn.mpr (.inl (.inr (.inr (ih _ l.2.2 _ hs hz' (by rw [← pf_ff] at h; exact h))))),
      emb_nn.mpr (.inr ⟨rfl, ih _ l.1 _ hx hx' h, ih _ l.2.1 _ hy hy' h', ih _ l.2.2 _ hz hz' h''⟩)]
/-- **The finite form for descents in M_ℓ implies the finite form of Kruskal's theorem for the terms over c, g, h, f**, in every model of RCA₀. -/
theorem fou_of_sml (w : Sml 𝔐) : Ftm.Fin3 (𝔐 := 𝔐) Uni.Fou := fun k => by
  obtain ⟨n, hn⟩ := good_of_sml w k
  refine ⟨n, fun s hs => ?_⟩
  obtain ⟨i, j, l, l', e⟩ := hn (fun i => pf (ent s i)) (by rdd [fn_pf.app1]) fun i hi => ⟨(pf_cp (hs i hi).1).1,
    ((pf_cp (hs i hi).1).2.trans (mul_le _ _ _ _ le_rfl (hs i hi).2)).trans (le_self_add.trans (lt_pw le_rfl _))⟩
  exact ⟨i, j, l, l', pf_refl (hs i (l.trans l')).1 (hs j l').1 e⟩
end

end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.good_of_sml
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flc_of_sml
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.fou_of_sml
